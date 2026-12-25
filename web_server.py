#!/usr/bin/env python3
"""本地零依赖 Web 控制服务（仅绑定 127.0.0.1，Python 3.10+ 标准库实现）。

功能：
1. 启动前自动探测 127.0.0.1:<port>/api/health，实现单实例防多开；若已在运行则直接拉起应用窗口并退出。
2. 托管同级 dashboard.html（若尚未创建则返回极简占位页，方便联调接口）。
3. 提供完整 REST API 与 SSE 实时事件流（带 15 秒心跳防断连）、增量日志读取（含严格防路径穿越校验）。
4. 仅使用自身所在目录相对定位，零个人硬编码路径、零第三方依赖。
"""

from __future__ import annotations

import argparse
from datetime import datetime
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
import os
from pathlib import Path
import queue
import re
import shutil
import signal
import struct
import subprocess
import sys
import threading
import time
from typing import Any
from urllib.parse import parse_qs, urlparse
import urllib.request
import webbrowser
import zlib

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import watch_tasks as wt  # noqa: E402

APP_ID = "watch_tasks_web"
APP_VERSION = wt.APP_VERSION
BIND_HOST = "127.0.0.1"
DASHBOARD_HTML = SCRIPT_DIR / "dashboard.html"
MAX_JSON_BODY_BYTES = 1 * 1024 * 1024  # 1 MiB
MAX_LOG_CHUNK_BYTES = 256 * 1024       # 256 KiB per incremental read
SSE_HEARTBEAT_SECONDS = 15.0
_NO_WINDOW_FLAGS = getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0

DEFAULT_FAVICON_SVG_BYTES: bytes = (
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64" width="64" height="64">'
    '<defs>'
    '<linearGradient id="bg" x1="0" y1="0" x2="1" y2="1">'
    '<stop offset="0%" stop-color="#4F46E5"/>'
    '<stop offset="100%" stop-color="#6366F1"/>'
    '</linearGradient>'
    '</defs>'
    '<rect x="2" y="2" width="60" height="60" rx="16" fill="url(#bg)"/>'
    '<g transform="translate(11.84,11.84) scale(1.68)" fill="none" stroke="#FFFFFF" '
    'stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round">'
    '<path d="M12 2L2 7l10 5 10-5-10-5z"/>'
    '<path d="M2 17l10 5 10-5"/>'
    '<path d="M2 12l10 5 10-5"/>'
    '</g>'
    '</svg>'
).encode("utf-8")

_FAVICON_CACHE_LOCK = threading.Lock()
_FAVICON_PNG_CACHE: bytes | None = None
_FAVICON_ICO_CACHE: bytes | None = None


def _build_default_favicon_png(size: int = 64) -> bytes:
    """用纯 Python 标准库（math + struct + zlib）生成抗锯齿 64x64 靛紫渐变叠层图标 PNG。"""
    cx = size / 2.0
    cy = size / 2.0
    half = size / 2.0 - 2.0
    radius = size * 0.25
    scale = (size / 64.0) * 1.68
    offset = cx - 12.0 * scale
    half_stroke = (size / 64.0) * 1.85

    # 左上角 Logo 对应的 8 条叠层线段（映射至画布像素坐标系）
    raw_segs = (
        ((12.0, 2.0), (2.0, 7.0)),
        ((2.0, 7.0), (12.0, 12.0)),
        ((12.0, 12.0), (22.0, 7.0)),
        ((22.0, 7.0), (12.0, 2.0)),
        ((2.0, 12.0), (12.0, 17.0)),
        ((12.0, 17.0), (22.0, 12.0)),
        ((2.0, 17.0), (12.0, 22.0)),
        ((12.0, 22.0), (22.0, 17.0)),
    )
    segs = [
        (
            offset + ax * scale,
            offset + ay * scale,
            offset + bx * scale,
            offset + by * scale,
        )
        for (ax, ay), (bx, by) in raw_segs
    ]
    seg_meta = []
    for ax, ay, bx, by in segs:
        dx = bx - ax
        dy = by - ay
        len_sq = dx * dx + dy * dy
        seg_meta.append((ax, ay, dx, dy, len_sq))

    rows = bytearray()
    bx_inner = half - radius
    by_inner = half - radius
    inv_span = 1.0 / (2.0 * size)

    for y in range(size):
        rows.append(0)  # PNG filter type 0 (None)
        py = y + 0.5
        dy_c = abs(py - cy) - by_inner
        qy = dy_c if dy_c > 0.0 else 0.0
        for x in range(size):
            px = x + 0.5
            dx_c = abs(px - cx) - bx_inner
            qx = dx_c if dx_c > 0.0 else 0.0
            out_d = math.hypot(qx, qy)
            in_d = max(dx_c, dy_c)
            if in_d > 0.0:
                in_d = 0.0
            sd_rect = out_d + in_d - radius
            bg_a = 0.5 - sd_rect
            if bg_a <= 0.0:
                rows.extend((0, 0, 0, 0))
                continue
            if bg_a > 1.0:
                bg_a = 1.0

            # 135° 靛紫渐变 #4F46E5 (79,70,229) -> #6366F1 (99,102,241)
            t = (px + py) * inv_span
            if t < 0.0:
                t = 0.0
            elif t > 1.0:
                t = 1.0
            r_col = 79.0 + 20.0 * t
            g_col = 70.0 + 32.0 * t
            b_col = 229.0 + 12.0 * t

            # 计算像素到 8 条叠层线段的最小欧氏距离（天然圆端帽+圆拐角抗锯齿）
            min_d = 1e9
            for ax, ay, dx, dy, len_sq in seg_meta:
                proj = ((px - ax) * dx + (py - ay) * dy) / len_sq
                if proj < 0.0:
                    proj = 0.0
                elif proj > 1.0:
                    proj = 1.0
                dist = math.hypot(px - (ax + proj * dx), py - (ay + proj * dy))
                if dist < min_d:
                    min_d = dist

            line_a = half_stroke + 0.5 - min_d
            if line_a > 0.0:
                if line_a > 1.0:
                    line_a = 1.0
                inv_la = 1.0 - line_a
                r_col = r_col * inv_la + 255.0 * line_a
                g_col = g_col * inv_la + 255.0 * line_a
                b_col = b_col * inv_la + 255.0 * line_a

            rows.append(int(r_col + 0.5))
            rows.append(int(g_col + 0.5))
            rows.append(int(b_col + 0.5))
            rows.append(int(bg_a * 255.0 + 0.5))

    def _png_chunk(tag: bytes, data: bytes) -> bytes:
        crc = zlib.crc32(tag + data) & 0xFFFFFFFF
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", crc)

    ihdr = struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0)
    idat = zlib.compress(bytes(rows), level=9)
    return (
        b"\x89PNG\r\n\x1a\n"
        + _png_chunk(b"IHDR", ihdr)
        + _png_chunk(b"IDAT", idat)
        + _png_chunk(b"IEND", b"")
    )


def get_favicon_asset(kind: str) -> tuple[str, bytes]:
    """返回图标 (content_type, bytes)：优先加载同级自定义文件，否则返回内存缓存的内置默认图标。"""
    global _FAVICON_PNG_CACHE, _FAVICON_ICO_CACHE
    mapping = {
        "svg": ("favicon.svg", "image/svg+xml; charset=utf-8"),
        "png": ("favicon.png", "image/png"),
        "ico": ("favicon.ico", "image/x-icon"),
    }
    filename, ctype = mapping[kind]
    custom_path = SCRIPT_DIR / filename
    if custom_path.is_file():
        try:
            data = custom_path.read_bytes()
            if data:
                return ctype, data
        except OSError:
            pass

    if kind == "svg":
        return ctype, DEFAULT_FAVICON_SVG_BYTES

    with _FAVICON_CACHE_LOCK:
        if _FAVICON_PNG_CACHE is None:
            _FAVICON_PNG_CACHE = _build_default_favicon_png(64)
        if kind == "png":
            return ctype, _FAVICON_PNG_CACHE
        if _FAVICON_ICO_CACHE is None:
            png_bytes = _FAVICON_PNG_CACHE
            # PNG-in-ICO: 6B ICONDIR + 16B ICONDIRENTRY (64x64, 32bpp, offset=22) + PNG payload
            header = struct.pack("<HHH", 0, 1, 1)
            entry = struct.pack("<BBBBHHII", 64, 64, 0, 0, 1, 32, len(png_bytes), 22)
            _FAVICON_ICO_CACHE = header + entry + png_bytes
        return ctype, _FAVICON_ICO_CACHE


def _hidden_subprocess_kwargs() -> dict[str, Any]:
    """非浏览器命令行子进程的无黑框参数（浏览器图形应用窗口不使用此函数）。"""
    if os.name != "nt":
        return {}
    si = subprocess.STARTUPINFO()
    si.dwFlags |= getattr(subprocess, "STARTF_USESHOWWINDOW", 0)
    si.wShowWindow = getattr(subprocess, "SW_HIDE", 0)
    return {"creationflags": _NO_WINDOW_FLAGS, "startupinfo": si}

_SLOT_TERMINATE_RE = re.compile(r"^/api/slots/(\d+)/terminate$")
_SAFE_LOG_NAME_RE = re.compile(r"^[A-Za-z0-9._-]+\.log$")


PLACEHOLDER_HTML = """<!doctype html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width,initial-scale=1" />
  <title>Goldbach Watch Console · v2.0 后端已就绪</title>
  <style>
    body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; margin: 2rem auto; max-width: 780px; padding: 0 1rem; color: #1f2937; background: #f8fafc; line-height: 1.6; }
    .card { background: #fff; border: 1px solid #e2e8f0; border-radius: 12px; padding: 1.5rem; box-shadow: 0 2px 8px rgba(15,23,42,.04); }
    code { background: #f1f5f9; padding: .15rem .4rem; border-radius: 5px; font-size: .92em; }
    a { color: #2563eb; text-decoration: none; }
    a:hover { text-decoration: underline; }
    ul { padding-left: 1.25rem; }
    .badge { display: inline-block; background: #dcfce7; color: #166534; font-weight: 600; padding: .2rem .6rem; border-radius: 999px; font-size: .85rem; }
  </style>
</head>
<body>
  <div class="card">
    <span class="badge">v2.0 后端服务运行中</span>
    <h2>多研究台监控控制台 · 极简占位页</h2>
    <p>未检测到同级 <code>dashboard.html</code>，当前显示第一阶段后端联调占位页。后续将正式前端文件 <code>dashboard.html</code> 放到脚本同级目录后刷新即可生效。</p>
    <ul>
      <li>健康检查：<a href="/api/health" target="_blank">/api/health</a></li>
      <li>实时全量状态快照：<a href="/api/state" target="_blank">/api/state</a></li>
      <li>单题日志列表：<a href="/api/logs/list" target="_blank">/api/logs/list</a></li>
      <li>SSE 实时事件流：<code>GET /api/events</code></li>
    </ul>
  </div>
</body>
</html>
"""


def probe_existing_instance(port: int, timeout: float = 1.5) -> dict[str, Any] | None:
    """探测 127.0.0.1:<port>/api/health（强制绕过系统代理），判断是否已有同端口实例存活。"""
    url = f"http://{BIND_HOST}:{port}/api/health"
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open(url, timeout=timeout) as resp:
            if resp.status != 200:
                return None
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
            if isinstance(data, dict) and data.get("ok") is True and data.get("app") == APP_ID:
                return data
    except Exception:
        return None
    return None


def _find_chromium_app_browser() -> str | None:
    """优先查找 Edge，其次查找 Chrome，用于以无地址栏独立应用窗口模式打开控制台。"""
    candidates: list[Path] = []
    if os.name == "nt":
        for env_key in ("PROGRAMFILES(X86)", "PROGRAMFILES", "LOCALAPPDATA"):
            if base := os.environ.get(env_key):
                candidates.append(Path(base) / "Microsoft" / "Edge" / "Application" / "msedge.exe")
        if found := shutil.which("msedge"):
            candidates.append(Path(found))
        for env_key in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA"):
            if base := os.environ.get(env_key):
                candidates.append(Path(base) / "Google" / "Chrome" / "Application" / "chrome.exe")
        if found := shutil.which("chrome"):
            candidates.append(Path(found))
    else:
        for name in ("microsoft-edge", "google-chrome", "chromium"):
            if found := shutil.which(name):
                candidates.append(Path(found))
    for p in candidates:
        if p.is_file():
            return str(p)
    return None


def open_console_window(url: str) -> None:
    """优先以 Edge/Chrome `--app=` 独立窗口打开控制台，失败时回退系统默认浏览器。"""
    browser = _find_chromium_app_browser()
    if browser:
        try:
            # 注意：图形浏览器应用窗口需保持正常可见显示，不能传入 _NO_WINDOW_FLAGS
            creationflags = getattr(subprocess, "DETACHED_PROCESS", 0) if os.name == "nt" else 0
            subprocess.Popen(
                [browser, f"--app={url}"],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                creationflags=creationflags,
            )
            return
        except Exception:
            pass
    try:
        webbrowser.open(url)
    except Exception:
        pass


def resolve_safe_log_file(filename: str) -> Path:
    """严格校验单题日志文件名与目录边界，彻底阻断路径穿越与任意文件读取。"""
    if not filename or not isinstance(filename, str):
        raise ValueError("缺少日志文件名参数 file")
    if "\x00" in filename or "/" in filename or "\\" in filename or ".." in filename or ":" in filename:
        raise PermissionError("非法日志文件名（检测到路径分隔符或目录穿越字符）")
    if Path(filename).name != filename or not _SAFE_LOG_NAME_RE.match(filename):
        raise PermissionError("非法日志文件名（仅允许 watch_tasks_logs 下的 .log 文件）")
    log_root = wt.LOG_DIR.resolve()
    target = (log_root / filename).resolve()
    if target.parent != log_root:
        raise PermissionError("禁止访问日志目录之外的路径")
    if not target.is_file():
        raise FileNotFoundError(f"日志文件不存在: {filename}")
    return target


def list_log_files(limit: int = 100) -> list[dict[str, Any]]:
    log_root = wt.LOG_DIR
    if not log_root.is_dir():
        return []
    entries: list[tuple[float, Path, int]] = []
    for p in log_root.iterdir():
        if not p.is_file() or p.suffix.lower() != ".log":
            continue
        try:
            st = p.stat()
            entries.append((st.st_mtime, p, st.st_size))
        except OSError:
            continue
    entries.sort(key=lambda x: x[0], reverse=True)
    return [
        {
            "name": p.name,
            "size": size,
            "mtime": round(mtime, 3),
            "updated_at": datetime.fromtimestamp(mtime).strftime("%Y-%m-%d %H:%M:%S"),
        }
        for mtime, p, size in entries[: max(1, min(limit, 500))]
    ]


def _trim_incomplete_utf8_tail(data: bytes) -> bytes:
    """裁剪字节块末尾可能被截断的多字节 UTF-8 残余，确保增量读取不会产生乱码。"""
    if not data:
        return data
    n = len(data)
    # 最多检查末尾 3 个字节即可定位任何未闭合的 UTF-8 起始字节
    for back in range(1, min(4, n) + 1):
        b = data[n - back]
        if b < 0x80:
            return data  # 末尾为 ASCII，必然完整
        if (b & 0xC0) == 0xC0:
            # 找到了起始字节，计算该字符期望长度
            if (b & 0xE0) == 0xC0:
                expected = 2
            elif (b & 0xF0) == 0xE0:
                expected = 3
            elif (b & 0xF8) == 0xF0:
                expected = 4
            else:
                return data
            if back < expected:
                return data[: n - back]
            return data
    return data


def read_log_chunk(filename: str, offset: int = 0, max_bytes: int = MAX_LOG_CHUNK_BYTES) -> dict[str, Any]:
    target = resolve_safe_log_file(filename)
    size = target.stat().st_size
    safe_offset = max(0, int(offset))
    truncated = False
    if safe_offset > size:
        safe_offset = size
        truncated = True
    read_len = max(1, min(int(max_bytes), MAX_LOG_CHUNK_BYTES))
    with target.open("rb") as fh:
        fh.seek(safe_offset)
        raw = fh.read(read_len)
    has_more = (safe_offset + len(raw)) < size
    if has_more:
        raw = _trim_incomplete_utf8_tail(raw)
    next_offset = safe_offset + len(raw)
    content = raw.decode("utf-8", errors="replace")
    return {
        "ok": True,
        "file": target.name,
        "offset": safe_offset,
        "next_offset": next_offset,
        "size": size,
        "has_more": next_offset < size,
        "truncated": truncated,
        "content": content,
    }


class ConsoleHTTPServer(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True

    def __init__(
        self,
        server_address: tuple[str, int],
        handler_cls: type[BaseHTTPRequestHandler],
        engine: wt.MonitorEngine,
        port: int,
    ) -> None:
        super().__init__(server_address, handler_cls)
        self.engine = engine
        self.port = port
        self.started_at = wt.now_str()
        self.shutdown_event = threading.Event()
        self._shutdown_lock = threading.Lock()
        self._shutdown_started = False

    def request_shutdown_async(self) -> None:
        with self._shutdown_lock:
            if self._shutdown_started:
                return
            self._shutdown_started = True
        self.shutdown_event.set()

        def _stopper() -> None:
            try:
                self.engine.shutdown()
            finally:
                try:
                    self.shutdown()
                except Exception:
                    pass

        threading.Thread(target=_stopper, daemon=True, name="web-server-shutdown").start()


class ConsoleRequestHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server: ConsoleHTTPServer  # type: ignore[assignment]

    def log_message(self, format: str, *args: Any) -> None:
        # 静音标准 HTTP 访问日志，避免 pythonw.exe 无 stderr 时抛错或刷屏
        return

    def _send_bytes(
        self,
        status: int,
        content_type: str,
        body: bytes,
        *,
        cache_control: str = "no-store",
    ) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", cache_control)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def _send_json(self, status: int, payload: dict[str, Any]) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self._send_bytes(status, "application/json; charset=utf-8", body)

    def _read_json_body(self) -> dict[str, Any]:
        raw_len = self.headers.get("Content-Length")
        if not raw_len:
            return {}
        try:
            length = int(raw_len)
        except ValueError as exc:
            raise ValueError("无效的 Content-Length 请求头") from exc
        if length < 0 or length > MAX_JSON_BODY_BYTES:
            raise ValueError("请求体体积超出限制")
        if length == 0:
            return {}
        raw = self.rfile.read(length)
        try:
            data = json.loads(raw.decode("utf-8"))
        except ValueError as exc:
            raise ValueError(f"JSON 解析失败: {exc}") from exc
        if not isinstance(data, dict):
            raise ValueError("请求体必须为 JSON 对象")
        return data

    def _handle_sse(self) -> None:
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", "text/event-stream; charset=utf-8")
        self.send_header("Cache-Control", "no-cache")
        self.send_header("Connection", "keep-alive")
        self.send_header("X-Accel-Buffering", "no")
        self.end_headers()

        sub_id, q = self.server.engine.events.subscribe(maxsize=250)
        try:
            init_payload = json.dumps(self.server.engine.get_state_snapshot(), ensure_ascii=False)
            self.wfile.write(f"event: state\ndata: {init_payload}\n\n".encode("utf-8"))
            self.wfile.flush()

            while not self.server.shutdown_event.is_set():
                try:
                    ev_type, ev_data = q.get(timeout=SSE_HEARTBEAT_SECONDS)
                    encoded = json.dumps(ev_data, ensure_ascii=False)
                    chunk = f"event: {ev_type}\ndata: {encoded}\n\n".encode("utf-8")
                except queue.Empty:
                    chunk = f": heartbeat {int(time.time())}\n\n".encode("utf-8")
                self.wfile.write(chunk)
                self.wfile.flush()
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            pass
        finally:
            self.server.engine.events.unsubscribe(sub_id)

    def do_GET(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        path = parsed.path
        qs = parse_qs(parsed.query)

        if path in ("/", "/index.html", "/dashboard.html"):
            if DASHBOARD_HTML.is_file():
                try:
                    self._send_bytes(HTTPStatus.OK, "text/html; charset=utf-8", DASHBOARD_HTML.read_bytes())
                    return
                except OSError as exc:
                    self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {"ok": False, "error": f"读取 dashboard.html 失败: {exc}"})
                    return
            self._send_bytes(HTTPStatus.OK, "text/html; charset=utf-8", PLACEHOLDER_HTML.encode("utf-8"))
            return

        if path in ("/favicon.svg", "/favicon.ico", "/favicon.png"):
            kind = path.rsplit(".", 1)[1]
            ctype, data = get_favicon_asset(kind)
            self._send_bytes(HTTPStatus.OK, ctype, data, cache_control="public, max-age=300")
            return

        if path == "/api/health":
            self._send_json(HTTPStatus.OK, {
                "ok": True,
                "app": APP_ID,
                "version": APP_VERSION,
                "pid": os.getpid(),
                "port": self.server.port,
                "status": self.server.engine.status,
                "started_at": self.server.started_at,
            })
            return

        if path == "/api/state":
            try:
                log_limit = int((qs.get("log_limit") or ["200"])[0])
            except ValueError:
                log_limit = 200
            self._send_json(HTTPStatus.OK, self.server.engine.get_state_snapshot(log_limit=log_limit))
            return

        if path == "/api/events":
            self._handle_sse()
            return

        if path == "/api/update/check":
            force = str((qs.get("force") or ["0"])[0]).strip().lower() in ("1", "true", "yes")
            res = self.server.engine.check_for_updates(force=force)
            self._send_json(HTTPStatus.OK, res)
            return

        if path == "/api/logs/list":
            try:
                limit = int((qs.get("limit") or ["100"])[0])
            except ValueError:
                limit = 100
            self._send_json(HTTPStatus.OK, {"ok": True, "files": list_log_files(limit=limit)})
            return

        if path == "/api/logs/content":
            fname = (qs.get("file") or [""])[0]
            try:
                offset = int((qs.get("offset") or ["0"])[0])
            except ValueError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "offset 必须为整数"})
                return
            try:
                res = read_log_chunk(fname, offset=offset)
                self._send_json(HTTPStatus.OK, res)
            except ValueError as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            except PermissionError as exc:
                self._send_json(HTTPStatus.FORBIDDEN, {"ok": False, "error": str(exc)})
            except FileNotFoundError as exc:
                self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": str(exc)})
            except OSError as exc:
                self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {"ok": False, "error": str(exc)})
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": f"未知接口: {path}"})

    def do_POST(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        path = parsed.path
        eng = self.server.engine

        try:
            if path == "/api/control/start":
                self._send_json(HTTPStatus.OK, eng.start())
                return
            if path == "/api/control/pause":
                self._send_json(HTTPStatus.OK, eng.pause())
                return
            if path == "/api/control/resume":
                self._send_json(HTTPStatus.OK, eng.resume())
                return
            if path == "/api/control/scan":
                self._send_json(HTTPStatus.OK, eng.scan_now())
                return
            if path in ("/api/control/shutdown", "/api/shutdown"):
                self._send_json(HTTPStatus.OK, {"ok": True, "message": "正在安全关闭监控引擎与 Web 服务..."})
                self.server.request_shutdown_async()
                return
            if path == "/api/prewarm/git":
                self._send_json(HTTPStatus.OK, eng.trigger_git_prewarm())
                return
            if path == "/api/prewarm/lean":
                self._send_json(HTTPStatus.OK, eng.trigger_lean_warmup())
                return
            if path == "/api/quota/refresh":
                quota = eng.refresh_quota()
                self._send_json(HTTPStatus.OK, {"ok": bool(quota.get("available")), "quota": quota})
                return
            if path == "/api/models/refresh":
                models = eng.refresh_models()
                self._send_json(HTTPStatus.OK, {"ok": models.get("source") == "live", "models": models})
                return
            if m := _SLOT_TERMINATE_RE.match(path):
                slot_idx = int(m.group(1))
                res = eng.terminate_slot(slot_idx)
                self._send_json(HTTPStatus.OK if res.get("ok") else HTTPStatus.BAD_REQUEST, res)
                return
            if path in ("/api/overflow/remove", "/api/overflow/prioritize"):
                body = self._read_json_body()
                prob = str(body.get("problem") or "").strip()
                tid = str(body.get("task_id") or "").strip()
                if not prob or not tid:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "缺少必填字段 problem 或 task_id"})
                    return
                res = eng.remove_overflow(prob, tid) if path.endswith("/remove") else eng.prioritize_overflow(prob, tid)
                self._send_json(HTTPStatus.OK if res.get("ok") else HTTPStatus.NOT_FOUND, res)
                return
            if path == "/api/queue/dispatch":
                body = self._read_json_body()
                tid = str(body.get("task_id") or "").strip()
                wb = str(body.get("workbench") or body.get("problem") or "").strip() or None
                raw_slot = body.get("slot_idx")
                slot_idx: int | None = None
                if raw_slot is not None and raw_slot != "":
                    if isinstance(raw_slot, bool) or not isinstance(raw_slot, int):
                        try:
                            slot_idx = int(raw_slot)
                        except (TypeError, ValueError):
                            self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "slot_idx 必须为正整数"})
                            return
                    else:
                        slot_idx = raw_slot
                if not tid:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "缺少必填字段 task_id"})
                    return
                res = eng.dispatch_queued_task(tid, slot_idx=slot_idx, workbench=wb)
                self._send_json(HTTPStatus.OK if res.get("ok") else HTTPStatus.BAD_REQUEST, res)
                return
            if path == "/api/queue/add_by_id":
                body = self._read_json_body()
                tid = str(body.get("task_id") or "").strip()
                wb = str(body.get("workbench") or body.get("problem") or "").strip() or None
                if not tid:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "缺少必填字段 task_id"})
                    return
                res = eng.add_manual_task_by_id(tid, workbench=wb)
                self._send_json(HTTPStatus.OK if res.get("ok") else HTTPStatus.BAD_REQUEST, res)
                return
            if path == "/api/tasks/scan_dispatch":
                res = eng.scan_and_dispatch_open_tasks()
                self._send_json(HTTPStatus.OK, res)
                return
            if path in ("/api/resubmit/trigger", "/api/resubmit/remove"):
                body = self._read_json_body()
                tid = str(body.get("task_id") or "").strip()
                if not tid:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "缺少必填字段 task_id"})
                    return
                res = eng.resubmit_now(tid) if path.endswith("/trigger") else eng.remove_resubmit_task(tid)
                self._send_json(HTTPStatus.OK if res.get("ok") else HTTPStatus.BAD_REQUEST, res)
                return
            if path == "/api/update/apply":
                body = self._read_json_body()
                zip_url = str(body.get("zip_url") or "").strip() or None
                ver = str(body.get("version") or body.get("target_version") or "").strip() or None
                res = eng.apply_update_and_restart(
                    port=self.server.port,
                    request_shutdown_fn=self.server.request_shutdown_async,
                    zip_url=zip_url,
                    target_version=ver,
                )
                code = HTTPStatus.OK if res.get("ok") else (HTTPStatus.CONFLICT if res.get("busy") else HTTPStatus.BAD_REQUEST)
                self._send_json(code, res)
                return
            if path == "/api/config":
                body = self._read_json_body()
                res = eng.update_config(body)
                self._send_json(HTTPStatus.OK, res)
                return
            self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": f"未知接口: {path}"})
        except ValueError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
        except Exception as exc:
            self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {"ok": False, "error": str(exc)})


def _merge_web_initial_config(
    config_path: Path,
    cli_args: argparse.Namespace | None = None,
) -> dict[str, Any]:
    """加载持久化 Web 配置；若通过 watch_tasks.py --web 显式传入 CLI 参数则叠加覆盖。"""
    cfg = wt.load_web_config(config_path)
    if cli_args is None:
        return cfg
    defaults = wt.default_engine_config()
    cli_cfg = wt.config_from_cli_args(cli_args)
    overrides = {k: v for k, v in cli_cfg.items() if v != defaults.get(k)}
    if overrides:
        cfg, _, _ = wt.validate_config_patch(cfg, overrides)
    return cfg


def run_web_server(
    *,
    port: int = wt.DEFAULT_WEB_PORT,
    open_browser: bool = True,
    auto_start: bool = False,
    cli_args: argparse.Namespace | None = None,
    config_path: Path = wt.WEB_CONFIG_FILE,
) -> int:
    """启动单实例本地 Web 控制服务（127.0.0.1:<port>）。"""
    if port < 1024 or port > 65535:
        wt.log(f"错误：端口 {port} 超出有效范围（1024~65535）。")
        return 1

    url = f"http://{BIND_HOST}:{port}"
    if existing := probe_existing_instance(port):
        wt.log(f"[Web控制台] 检测到已有运行实例（PID={existing.get('pid')}，{url}），直接唤醒窗口并退出。")
        if open_browser:
            open_console_window(url)
        return 0

    if not wt.CLI_SCRIPT.is_file():
        wt.log(f"错误：未找到官方 CLI 脚本 {wt.CLI_SCRIPT}")
        return 1

    try:
        initial_cfg = _merge_web_initial_config(config_path, cli_args=cli_args)
        engine = wt.MonitorEngine(initial_cfg, persist_config=True, config_path=config_path)
    except ValueError as exc:
        wt.log(f"错误：初始化监控引擎配置失败: {exc}")
        return 1

    try:
        httpd = ConsoleHTTPServer((BIND_HOST, port), ConsoleRequestHandler, engine=engine, port=port)
    except OSError as exc:
        wt.log(f"错误：无法监听 {BIND_HOST}:{port}（端口可能被其他程序占用）: {exc}")
        engine.shutdown()
        return 1

    if threading.current_thread() is threading.main_thread():
        def _sig_handler(_signum: int, _frame: Any) -> None:
            httpd.request_shutdown_async()

        for sig in (signal.SIGINT, signal.SIGTERM):
            try:
                signal.signal(sig, _sig_handler)
            except Exception:
                pass

    wt.log(f"[Web控制台] 本地服务已启动：{url}（PID={os.getpid()}，仅监听 {BIND_HOST}）")
    if auto_start:
        engine.start(fetch_initial_quota=True)
    else:
        engine.prepare_standby(fetch_initial_quota=True)

    if open_browser:
        threading.Timer(0.35, open_console_window, args=(url,)).start()

    try:
        httpd.serve_forever(poll_interval=0.5)
    except KeyboardInterrupt:
        wt.log("[Web控制台] 收到中断信号，正在安全关闭...")
    finally:
        engine.shutdown()
        httpd.server_close()
    return 0


def parse_web_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Goldbach 多研究台监控本地 Web 控制台服务（仅监听 127.0.0.1）。")
    parser.add_argument("--port", type=int, default=wt.DEFAULT_WEB_PORT, help=f"监听端口（默认 {wt.DEFAULT_WEB_PORT}）")
    parser.add_argument("--no-browser", action="store_true", help="启动后不自动打开浏览器应用窗口")
    parser.add_argument("--auto-start", action="store_true", help="启动 Web 服务后立即自动开始轮询（默认待命，等待在控制台手动点击开始轮询）")
    parser.add_argument("--no-autostart", action="store_true", help="（兼容旧参数）启动后保持待命不自动轮询（现为默认行为）")
    parser.add_argument("--config", default=str(wt.WEB_CONFIG_FILE), help="可选：指定 Web 配置文件路径")
    return parser.parse_args(argv)


def main() -> int:
    args = parse_web_args()
    return run_web_server(
        port=args.port,
        open_browser=not args.no_browser,
        auto_start=bool(args.auto_start and not args.no_autostart),
        config_path=Path(args.config).resolve(),
    )


if __name__ == "__main__":
    raise SystemExit(main())
