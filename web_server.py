#!/usr/bin/env python3
"""本地 Web 控制服务（仅绑定 127.0.0.1，Python 3.10+）。

功能：
1. 启动前自动探测 127.0.0.1:<port>/api/health，实现单实例防多开；若已在运行则优先唤醒现有窗口并退出。
2. Windows 下优先使用 pywebview（Edge WebView2 原生窗口）实现零关窗、0ms 无感深浅标题栏实时切换；未安装时优雅回退至 Edge/Chrome --app 窗口。
3. 托管同级 dashboard.html，提供完整 REST API、SSE 实时事件流（15 秒心跳）与安全增量日志读取。
4. 仅使用自身所在目录相对定位，零个人硬编码路径。
"""

from __future__ import annotations

import argparse
import ctypes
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
import tempfile
import threading
import time
import traceback
from typing import Any, Callable
from urllib.parse import parse_qs, urlparse
import urllib.request
import webbrowser
import zlib

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import watch_tasks as wt  # noqa: E402

APP_ID = "watch_tasks_web"
APP_USER_MODEL_ID = "GoldbachWatchConsole.Desktop"
APP_VERSION = wt.APP_VERSION
BIND_HOST = "127.0.0.1"
DASHBOARD_HTML = SCRIPT_DIR / "dashboard.html"
CONSOLE_ICON_FILE = SCRIPT_DIR / "console_icon.ico"
STARTUP_LOG_FILE = SCRIPT_DIR / "console_startup.log"
UI_THEME_FILE = SCRIPT_DIR / ".watch_tasks_ui_theme.json"
THEME_DARK_COLOR = "#0f1219"
THEME_LIGHT_COLOR = "#ffffff"
CONSOLE_TITLE_PREFIX = "Goldbach Watch Console"
AUTO_THEME_DAY_START_HOUR = 7
AUTO_THEME_NIGHT_START_HOUR = 19
_UI_THEME_LOCK = threading.Lock()
_WEBVIEW_LOCK = threading.Lock()
_ACTIVE_WEBVIEW_WINDOW: Any = None
_ACTIVE_WEBVIEW_HWND: int = 0
_ACTIVE_WEBVIEW_MODE: bool = False
_ACTIVE_WINDOW_HICONS: tuple[int, int] = (0, 0)
MAX_JSON_BODY_BYTES = 1 * 1024 * 1024  # 1 MiB
MAX_LOG_CHUNK_BYTES = 256 * 1024       # 256 KiB per incremental read
SSE_HEARTBEAT_SECONDS = 15.0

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
    """用纯 Python 标准库（math + struct + zlib）生成抗锯齿多尺寸靛紫渐变叠层图标 PNG。"""
    cx = size / 2.0
    cy = size / 2.0
    margin = max(0.5, size / 32.0)
    half = size / 2.0 - margin
    radius = size * 0.25
    scale = (size / 64.0) * 1.68
    offset = cx - 12.0 * scale
    half_stroke = max(0.55, (size / 64.0) * 1.85)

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


def _build_default_favicon_ico(sizes: tuple[int, ...] = (16, 32, 48, 256)) -> bytes:
    """用纯 Python 标准库打包含多尺寸 PNG 帧的标准 Windows .ico 字节流。"""
    frames = [(sz, _build_default_favicon_png(sz)) for sz in sizes]
    header = struct.pack("<HHH", 0, 1, len(frames))
    entries = bytearray()
    payload = bytearray()
    offset = 6 + 16 * len(frames)
    for sz, png_bytes in frames:
        w_byte = 0 if sz >= 256 else sz
        h_byte = 0 if sz >= 256 else sz
        entries.extend(struct.pack("<BBBBHHII", w_byte, h_byte, 0, 0, 1, 32, len(png_bytes), offset))
        payload.extend(png_bytes)
        offset += len(png_bytes)
    return header + bytes(entries) + bytes(payload)


def ensure_console_icon_file() -> Path | None:
    """确保专属多尺寸紫色控制台图标存在：优先复用同级 favicon.ico / console_icon.ico，缺失时自动生成。"""
    custom_ico = SCRIPT_DIR / "favicon.ico"
    if custom_ico.is_file() and custom_ico.stat().st_size > 0:
        return custom_ico
    if CONSOLE_ICON_FILE.is_file() and CONSOLE_ICON_FILE.stat().st_size > 0:
        return CONSOLE_ICON_FILE
    try:
        ico_bytes = _build_default_favicon_ico((16, 32, 48, 256))
        tmp_path = CONSOLE_ICON_FILE.with_suffix(f".{os.getpid()}.tmp")
        tmp_path.write_bytes(ico_bytes)
        os.replace(tmp_path, CONSOLE_ICON_FILE)
        return CONSOLE_ICON_FILE
    except OSError:
        return None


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
    if kind == "ico" and CONSOLE_ICON_FILE.is_file():
        try:
            data = CONSOLE_ICON_FILE.read_bytes()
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
            _FAVICON_ICO_CACHE = _build_default_favicon_ico((16, 32, 48, 256))
        return ctype, _FAVICON_ICO_CACHE


_SLOT_TERMINATE_RE = re.compile(r"^/api/slots/(\d+)/terminate$")
_SAFE_LOG_NAME_RE = re.compile(r"^[A-Za-z0-9._-]+\.log$")
_SAFE_GH_LOGIN_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$")
_GH_AVATAR_CACHE_LOCK = threading.Lock()
_GH_AVATAR_CACHE: dict[str, tuple[float, str, bytes]] = {}
_GH_AVATAR_CACHE_TTL = 1800.0
_GH_AVATAR_MAX_BYTES = 2 * 1024 * 1024


def fetch_github_avatar_cached(login: str, engine: wt.MonitorEngine) -> tuple[str, bytes] | None:
    """轻量同源 GitHub 头像代理与内存缓存（严格限定官方头像域名、零 Token 透传、防 SSRF）。"""
    clean = str(login or "").strip().lstrip("@")
    if not clean or not _SAFE_GH_LOGIN_RE.match(clean):
        return None
    cache_key = clean.lower()
    now = time.monotonic()
    with _GH_AVATAR_CACHE_LOCK:
        cached = _GH_AVATAR_CACHE.get(cache_key)
        if cached and (now - cached[0]) < _GH_AVATAR_CACHE_TTL:
            return cached[1], cached[2]

    candidates: list[str] = []
    try:
        snap = engine.get_github_snapshot()
        if str(snap.get("login") or "").lower() == cache_key:
            u = str(snap.get("avatar_url") or "").strip()
            if u.startswith(("https://avatars.githubusercontent.com/", "https://github.com/")):
                candidates.append(u)
        for acc in (snap.get("accounts") or []):
            if str(acc.get("login") or "").lower() == cache_key:
                u = str(acc.get("avatar_url") or "").strip()
                if u.startswith(("https://avatars.githubusercontent.com/", "https://github.com/")) and u not in candidates:
                    candidates.append(u)
    except Exception:
        pass
    fallback_url = f"https://github.com/{clean}.png?size=128"
    if fallback_url not in candidates:
        candidates.append(fallback_url)

    for url in candidates:
        try:
            req = urllib.request.Request(
                url,
                headers={"User-Agent": f"Goldbach-Watch-Console/{APP_VERSION}", "Accept": "image/*"},
            )
            with urllib.request.urlopen(req, timeout=8) as resp:
                if resp.status != 200:
                    continue
                ctype = str(resp.headers.get("Content-Type") or "image/png").split(";")[0].strip().lower()
                if not ctype.startswith("image/"):
                    continue
                data = resp.read(_GH_AVATAR_MAX_BYTES + 1)
                if not data or len(data) > _GH_AVATAR_MAX_BYTES:
                    continue
                with _GH_AVATAR_CACHE_LOCK:
                    if len(_GH_AVATAR_CACHE) >= 32:
                        oldest_key = min(_GH_AVATAR_CACHE.items(), key=lambda kv: kv[1][0])[0]
                        _GH_AVATAR_CACHE.pop(oldest_key, None)
                    _GH_AVATAR_CACHE[cache_key] = (now, ctype, data)
                return ctype, data
        except Exception:
            continue
    return None


PLACEHOLDER_HTML = f"""<!doctype html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width,initial-scale=1" />
  <title>Goldbach Watch Console · v{APP_VERSION}</title>
  <style>
    body {{ font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; margin: 2rem auto; max-width: 780px; padding: 0 1rem; color: #1f2937; background: #f8fafc; line-height: 1.6; }}
    .card {{ background: #fff; border: 1px solid #e2e8f0; border-radius: 12px; padding: 1.5rem; box-shadow: 0 2px 8px rgba(15,23,42,.04); }}
    code {{ background: #f1f5f9; padding: .15rem .4rem; border-radius: 5px; font-size: .92em; }}
    a {{ color: #2563eb; text-decoration: none; }}
    a:hover {{ text-decoration: underline; }}
    ul {{ padding-left: 1.25rem; }}
    .badge {{ display: inline-block; background: #dcfce7; color: #166534; font-weight: 600; padding: .2rem .6rem; border-radius: 999px; font-size: .85rem; }}
  </style>
</head>
<body>
  <div class="card">
    <span class="badge">v{APP_VERSION} 后端服务运行中</span>
    <h2>多研究台监控控制台 · 极简占位页</h2>
    <p>未检测到同级 <code>dashboard.html</code>，请将正式前端文件 <code>dashboard.html</code> 放到脚本同级目录后刷新。</p>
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


def normalize_theme_mode(raw: Any, default: str = "light") -> str:
    val = str(raw or "").strip().lower()
    if val in ("light", "dark", "auto"):
        return val
    return default


def resolve_effective_theme(mode: str, now: datetime | None = None) -> str:
    """将主题模式解析为实际生效的 light / dark（auto 模式下 07:00~19:00 浅色，其余深色）。"""
    norm_mode = normalize_theme_mode(mode)
    if norm_mode == "dark":
        return "dark"
    if norm_mode == "light":
        return "light"
    cur = now or datetime.now()
    return "light" if AUTO_THEME_DAY_START_HOUR <= cur.hour < AUTO_THEME_NIGHT_START_HOUR else "dark"


def normalize_caption_color(color_hex: Any, effective_theme: str) -> str:
    default_hex = THEME_DARK_COLOR if effective_theme == "dark" else THEME_LIGHT_COLOR
    raw = str(color_hex or "").strip()
    if raw.startswith("#"):
        raw = raw[1:]
    if len(raw) == 3 and all(ch in "0123456789abcdefABCDEF" for ch in raw):
        raw = "".join(ch * 2 for ch in raw)
    if len(raw) != 6 or not all(ch in "0123456789abcdefABCDEF" for ch in raw):
        return default_hex
    return f"#{raw.lower()}"


def _parse_hex_colorref(color_hex: str | None, default_hex: str = THEME_DARK_COLOR) -> tuple[int, str]:
    """将 #RRGGBB 或 #RGB 颜色字符串解析为 Windows DWM 所需 COLORREF (0x00BBGGRR)。"""
    raw = str(color_hex or "").strip()
    if raw.startswith("#"):
        raw = raw[1:]
    if len(raw) == 3 and all(ch in "0123456789abcdefABCDEF" for ch in raw):
        raw = "".join(ch * 2 for ch in raw)
    if len(raw) != 6 or not all(ch in "0123456789abcdefABCDEF" for ch in raw):
        raw = default_hex.lstrip("#")
    r = int(raw[0:2], 16)
    g = int(raw[2:4], 16)
    b = int(raw[4:6], 16)
    return ((b << 16) | (g << 8) | r), f"#{raw.lower()}"


def _set_active_webview_window(window: Any = None, hwnd: int = 0, *, active: bool = False) -> None:
    global _ACTIVE_WEBVIEW_WINDOW, _ACTIVE_WEBVIEW_HWND, _ACTIVE_WEBVIEW_MODE
    with _WEBVIEW_LOCK:
        _ACTIVE_WEBVIEW_WINDOW = window
        _ACTIVE_WEBVIEW_HWND = int(hwnd or 0)
        _ACTIVE_WEBVIEW_MODE = bool(active)


def _is_webview_active() -> bool:
    with _WEBVIEW_LOCK:
        return _ACTIVE_WEBVIEW_MODE


def _get_active_webview_hwnd() -> int:
    global _ACTIVE_WEBVIEW_HWND
    with _WEBVIEW_LOCK:
        if _ACTIVE_WEBVIEW_HWND:
            return _ACTIVE_WEBVIEW_HWND
        win = _ACTIVE_WEBVIEW_WINDOW
    if win is None:
        return 0
    try:
        native = getattr(win, "native", None)
        handle = getattr(native, "Handle", None) if native is not None else None
        hwnd = int(handle.ToInt64()) if handle is not None else 0
    except Exception:
        hwnd = 0
    if hwnd:
        with _WEBVIEW_LOCK:
            if _ACTIVE_WEBVIEW_WINDOW is win:
                _ACTIVE_WEBVIEW_HWND = hwnd
    return hwnd


def _find_window_hwnds_by_title_prefix(title_prefix: str = CONSOLE_TITLE_PREFIX) -> list[int]:
    if os.name != "nt" or not title_prefix:
        return []
    try:
        from ctypes import wintypes

        user32 = ctypes.WinDLL("user32", use_last_error=True)
        wnd_enum_proc = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
        user32.EnumWindows.argtypes = [wnd_enum_proc, wintypes.LPARAM]
        user32.EnumWindows.restype = wintypes.BOOL
        user32.IsWindowVisible.argtypes = [wintypes.HWND]
        user32.IsWindowVisible.restype = wintypes.BOOL
        user32.GetWindowTextLengthW.argtypes = [wintypes.HWND]
        user32.GetWindowTextLengthW.restype = ctypes.c_int
        user32.GetWindowTextW.argtypes = [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int]
        user32.GetWindowTextW.restype = ctypes.c_int

        matched: list[int] = []

        @wnd_enum_proc
        def _cb(hwnd: int, _lparam: int) -> bool:
            try:
                if not user32.IsWindowVisible(hwnd):
                    return True
                length = user32.GetWindowTextLengthW(hwnd)
                if length <= 0:
                    return True
                buf = ctypes.create_unicode_buffer(length + 1)
                user32.GetWindowTextW(hwnd, buf, length + 1)
                if buf.value.startswith(title_prefix):
                    matched.append(int(hwnd))
            except Exception:
                pass
            return True

        user32.EnumWindows(_cb, 0)
        return matched
    except Exception:
        return []


def _log_startup_error(message: str) -> None:
    """仅在启动失败或未捕获异常时落盘至同级 console_startup.log，避免 pythonw.exe 静默无反应。"""
    try:
        ts = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        with STARTUP_LOG_FILE.open("a", encoding="utf-8") as fh:
            fh.write(f"[{ts}] [PID={os.getpid()}] {message.rstrip()}\n")
    except OSError:
        pass


def focus_existing_console_window(title_prefix: str = CONSOLE_TITLE_PREFIX) -> bool:
    """单实例重复启动时尝试恢复并置前已有的控制台窗口，避免多开重复窗口。"""
    if os.name != "nt":
        return False
    hwnds = _find_window_hwnds_by_title_prefix(title_prefix)
    if not hwnds:
        return False
    try:
        from ctypes import wintypes

        user32 = ctypes.WinDLL("user32", use_last_error=True)
        user32.IsIconic.argtypes = [wintypes.HWND]
        user32.IsIconic.restype = wintypes.BOOL
        user32.ShowWindow.argtypes = [wintypes.HWND, ctypes.c_int]
        user32.ShowWindow.restype = wintypes.BOOL
        user32.SetForegroundWindow.argtypes = [wintypes.HWND]
        user32.SetForegroundWindow.restype = wintypes.BOOL

        SW_RESTORE = 9
        SW_SHOW = 5
        hwnd = hwnds[0]
        user32.ShowWindow(hwnd, SW_RESTORE if user32.IsIconic(hwnd) else SW_SHOW)
        user32.SetForegroundWindow(hwnd)
        return True
    except Exception:
        return False


def apply_windows_titlebar_theme(
    theme: str,
    caption_color: str | None = None,
    *,
    hwnd: int = 0,
    title_prefix: str = CONSOLE_TITLE_PREFIX,
    allow_title_fallback: bool = True,
) -> dict[str, Any]:
    """在 Windows 上通过 dwmapi 对原生 WebView2 窗口实时无感同步深浅模式与标题栏颜色（不关窗、无闪烁）。"""
    norm_theme = "dark" if str(theme or "").strip().lower() == "dark" else "light"
    is_dark = norm_theme == "dark"
    colorref, norm_hex = _parse_hex_colorref(
        caption_color if is_dark else THEME_LIGHT_COLOR,
        default_hex=THEME_DARK_COLOR if is_dark else THEME_LIGHT_COLOR,
    )
    if os.name != "nt":
        return {
            "ok": True,
            "supported": False,
            "theme": norm_theme,
            "caption_color": norm_hex,
            "updated_windows": 0,
        }

    try:
        from ctypes import wintypes

        user32 = ctypes.WinDLL("user32", use_last_error=True)
        dwmapi = ctypes.WinDLL("dwmapi", use_last_error=True)

        user32.IsWindow.argtypes = [wintypes.HWND]
        user32.IsWindow.restype = wintypes.BOOL
        user32.SetWindowPos.argtypes = [
            wintypes.HWND,
            wintypes.HWND,
            ctypes.c_int,
            ctypes.c_int,
            ctypes.c_int,
            ctypes.c_int,
            wintypes.UINT,
        ]
        user32.SetWindowPos.restype = wintypes.BOOL
        user32.RedrawWindow.argtypes = [
            wintypes.HWND,
            ctypes.c_void_p,
            ctypes.c_void_p,
            wintypes.UINT,
        ]
        user32.RedrawWindow.restype = wintypes.BOOL
        dwmapi.DwmSetWindowAttribute.argtypes = [
            wintypes.HWND,
            wintypes.DWORD,
            ctypes.c_void_p,
            wintypes.DWORD,
        ]
        dwmapi.DwmSetWindowAttribute.restype = ctypes.c_long

        target_hwnds: list[int] = []
        if hwnd and user32.IsWindow(hwnd):
            target_hwnds.append(int(hwnd))
        elif allow_title_fallback:
            target_hwnds = _find_window_hwnds_by_title_prefix(title_prefix)

        DWMWA_USE_IMMERSIVE_DARK_MODE_BEFORE_20H1 = 19
        DWMWA_USE_IMMERSIVE_DARK_MODE = 20
        DWMWA_CAPTION_COLOR = 35
        DWMWA_COLOR_DEFAULT = 0xFFFFFFFF

        SWP_NOSIZE = 0x0001
        SWP_NOMOVE = 0x0002
        SWP_NOZORDER = 0x0004
        SWP_NOACTIVATE = 0x0010
        SWP_FRAMECHANGED = 0x0020
        RDW_INVALIDATE = 0x0001
        RDW_UPDATENOW = 0x0100
        RDW_FRAME = 0x0400

        dark_flag = wintypes.BOOL(1 if is_dark else 0)
        caption_val = wintypes.DWORD(colorref if is_dark else DWMWA_COLOR_DEFAULT)
        updated = 0
        last_hr_dark: int | None = None
        last_hr_caption: int | None = None

        for target_hwnd in target_hwnds:
            hr_dark = dwmapi.DwmSetWindowAttribute(
                target_hwnd,
                DWMWA_USE_IMMERSIVE_DARK_MODE,
                ctypes.byref(dark_flag),
                ctypes.sizeof(dark_flag),
            )
            if hr_dark != 0:
                hr_dark = dwmapi.DwmSetWindowAttribute(
                    target_hwnd,
                    DWMWA_USE_IMMERSIVE_DARK_MODE_BEFORE_20H1,
                    ctypes.byref(dark_flag),
                    ctypes.sizeof(dark_flag),
                )
            # Win11 标题栏精确着色（Win10 不支持属性 35 时会返回非零 HRESULT）
            hr_caption = dwmapi.DwmSetWindowAttribute(
                target_hwnd,
                DWMWA_CAPTION_COLOR,
                ctypes.byref(caption_val),
                ctypes.sizeof(caption_val),
            )
            last_hr_dark = int(hr_dark)
            last_hr_caption = int(hr_caption)
            if hr_dark != 0:
                _log_startup_error(
                    f"DwmSetWindowAttribute(DARK_MODE) hwnd={target_hwnd} 返回非零 HRESULT={hr_dark:#x}"
                )
            user32.SetWindowPos(
                target_hwnd,
                0,
                0,
                0,
                0,
                0,
                SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_FRAMECHANGED,
            )
            user32.RedrawWindow(
                target_hwnd,
                None,
                None,
                RDW_FRAME | RDW_INVALIDATE | RDW_UPDATENOW,
            )
            updated += 1

        return {
            "ok": True,
            "supported": True,
            "theme": norm_theme,
            "caption_color": norm_hex,
            "updated_windows": updated,
            "hwnds": target_hwnds,
            "hr_dark": last_hr_dark,
            "hr_caption": last_hr_caption,
        }
    except Exception as exc:
        _log_startup_error(f"apply_windows_titlebar_theme 异常: {exc!r}")
        return {
            "ok": True,
            "supported": True,
            "theme": norm_theme,
            "caption_color": norm_hex,
            "updated_windows": 0,
            "error": str(exc),
        }


def load_ui_theme_state(
    now: datetime | None = None,
    theme_file: Path | None = None,
) -> dict[str, Any]:
    """读取持久化主题模式，并在 auto 模式下按当前本地时间实时计算实际生效主题。"""
    target_file = theme_file or UI_THEME_FILE
    mode = "light"
    saved_caption: str | None = None
    persisted = False
    with _UI_THEME_LOCK:
        if target_file.is_file():
            try:
                raw = json.loads(target_file.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    mode = normalize_theme_mode(raw.get("mode") or raw.get("theme"), default="light")
                    persisted = True
                    if mode != "auto" and isinstance(raw.get("caption_color"), str):
                        saved_caption = raw.get("caption_color")
            except (OSError, ValueError):
                mode = "light"
    effective_theme = resolve_effective_theme(mode, now=now)
    caption_color = normalize_caption_color(saved_caption, effective_theme)
    return {
        "ok": True,
        "mode": mode,
        "theme": effective_theme,
        "caption_color": caption_color,
        "persisted": persisted,
    }


def save_ui_theme_state(
    mode: Any = None,
    theme: Any = None,
    caption_color: Any = None,
    *,
    now: datetime | None = None,
    theme_file: Path | None = None,
) -> dict[str, Any]:
    """持久化主题模式（light / dark / auto）并返回当前生效主题与标题栏颜色。"""
    target_file = theme_file or UI_THEME_FILE
    norm_mode = normalize_theme_mode(mode if mode is not None else theme, default="light")
    effective_theme = resolve_effective_theme(norm_mode, now=now)
    norm_caption = normalize_caption_color(caption_color, effective_theme)
    payload = {
        "mode": norm_mode,
        "theme": effective_theme,
        "caption_color": norm_caption,
        "updated_at": round(time.time(), 3),
    }
    with _UI_THEME_LOCK:
        try:
            tmp_path = target_file.with_suffix(f".{os.getpid()}.{threading.get_ident()}.tmp")
            tmp_path.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
            os.replace(tmp_path, target_file)
        except OSError:
            pass
    return {
        "ok": True,
        "mode": norm_mode,
        "theme": effective_theme,
        "caption_color": norm_caption,
    }


def build_web_manifest(
    now: datetime | None = None,
    theme_file: Path | None = None,
) -> dict[str, Any]:
    """按当前实际生效主题动态构造标准 Web App Manifest。"""
    state = load_ui_theme_state(now=now, theme_file=theme_file)
    color = state["caption_color"]
    return {
        "name": CONSOLE_TITLE_PREFIX,
        "short_name": "Watch Console",
        "start_url": "/",
        "scope": "/",
        "display": "standalone",
        "theme_color": color,
        "background_color": color,
        "icons": [
            {"src": "/favicon.svg?v=2", "sizes": "any", "type": "image/svg+xml"},
            {"src": "/favicon.png?v=2", "sizes": "64x64", "type": "image/png"},
        ],
    }


def _try_import_pywebview() -> Any | None:
    """Windows 下按需导入 pywebview（使用系统内置 WebView2）；未安装时安静返回 None 以便回退 Edge --app。"""
    if os.name != "nt":
        return None
    try:
        import webview  # type: ignore[import-not-found]
        return webview
    except Exception:
        return None


def set_windows_app_user_model_id(app_id: str = APP_USER_MODEL_ID) -> bool:
    """在创建原生窗口前声明独立 AppUserModelID，避免任务栏归类回默认 pythonw.exe 图标。"""
    if os.name != "nt" or not app_id:
        return False
    try:
        from ctypes import wintypes

        shell32 = ctypes.WinDLL("shell32", use_last_error=True)
        shell32.SetCurrentProcessExplicitAppUserModelID.argtypes = [wintypes.LPCWSTR]
        shell32.SetCurrentProcessExplicitAppUserModelID.restype = ctypes.c_long
        hr = int(shell32.SetCurrentProcessExplicitAppUserModelID(app_id))
        return hr == 0
    except Exception:
        return False


def _release_active_window_hicons() -> None:
    """窗口关闭后释放持有的 Win32 HICON 句柄，避免句柄泄漏。"""
    global _ACTIVE_WINDOW_HICONS
    with _WEBVIEW_LOCK:
        small_h, big_h = _ACTIVE_WINDOW_HICONS
        _ACTIVE_WINDOW_HICONS = (0, 0)
    if os.name != "nt":
        return
    try:
        from ctypes import wintypes

        user32 = ctypes.WinDLL("user32", use_last_error=True)
        user32.DestroyIcon.argtypes = [wintypes.HICON]
        user32.DestroyIcon.restype = wintypes.BOOL
        for h in {small_h, big_h}:
            if h:
                user32.DestroyIcon(h)
    except Exception:
        pass


def apply_windows_window_icon(
    hwnd: int,
    icon_path: str | Path | None,
) -> dict[str, Any]:
    """通过 LoadImageW + WM_SETICON(ICON_SMALL / ICON_BIG) 同步窗口左上角、任务栏与 Alt+Tab 专属图标（零跨线程死锁）。"""
    global _ACTIVE_WINDOW_HICONS
    if os.name != "nt" or not hwnd or not icon_path:
        return {"ok": False, "small_hicon": 0, "big_hicon": 0}
    icon_file = Path(icon_path)
    if not icon_file.is_file():
        return {"ok": False, "small_hicon": 0, "big_hicon": 0}
    try:
        from ctypes import wintypes

        user32 = ctypes.WinDLL("user32", use_last_error=True)
        user32.IsWindow.argtypes = [wintypes.HWND]
        user32.IsWindow.restype = wintypes.BOOL
        user32.GetSystemMetrics.argtypes = [ctypes.c_int]
        user32.GetSystemMetrics.restype = ctypes.c_int
        user32.LoadImageW.argtypes = [
            wintypes.HINSTANCE,
            wintypes.LPCWSTR,
            wintypes.UINT,
            ctypes.c_int,
            ctypes.c_int,
            wintypes.UINT,
        ]
        user32.LoadImageW.restype = wintypes.HANDLE
        user32.SendMessageTimeoutW.argtypes = [
            wintypes.HWND,
            wintypes.UINT,
            wintypes.WPARAM,
            wintypes.LPARAM,
            wintypes.UINT,
            wintypes.UINT,
            ctypes.POINTER(ctypes.c_size_t),
        ]
        user32.SendMessageTimeoutW.restype = ctypes.c_ssize_t
        user32.PostMessageW.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
        user32.PostMessageW.restype = wintypes.BOOL

        if not user32.IsWindow(hwnd):
            return {"ok": False, "small_hicon": 0, "big_hicon": 0}

        with _WEBVIEW_LOCK:
            small_h, big_h = _ACTIVE_WINDOW_HICONS

        IMAGE_ICON = 1
        LR_LOADFROMFILE = 0x0010
        LR_DEFAULTSIZE = 0x0040
        WM_SETICON = 0x0080
        ICON_SMALL = 0
        ICON_BIG = 1
        SM_CXICON = 11
        SM_CYICON = 12
        SM_CXSMICON = 49
        SM_CYSMICON = 50
        SMTO_ABORTIFHUNG = 0x0002

        icon_str = str(icon_file.resolve())
        if not small_h:
            sm_w = max(16, int(user32.GetSystemMetrics(SM_CXSMICON) or 16))
            sm_h = max(16, int(user32.GetSystemMetrics(SM_CYSMICON) or 16))
            small_h = int(user32.LoadImageW(None, icon_str, IMAGE_ICON, sm_w, sm_h, LR_LOADFROMFILE) or 0)
            if not small_h:
                small_h = int(user32.LoadImageW(None, icon_str, IMAGE_ICON, 0, 0, LR_LOADFROMFILE | LR_DEFAULTSIZE) or 0)
        if not big_h:
            big_w = max(32, int(user32.GetSystemMetrics(SM_CXICON) or 32))
            big_h = max(32, int(user32.GetSystemMetrics(SM_CYICON) or 32))
            big_h = int(user32.LoadImageW(None, icon_str, IMAGE_ICON, big_w, big_h, LR_LOADFROMFILE) or 0)
            if not big_h:
                big_h = int(user32.LoadImageW(None, icon_str, IMAGE_ICON, 0, 0, LR_LOADFROMFILE | LR_DEFAULTSIZE) or 0)

        with _WEBVIEW_LOCK:
            _ACTIVE_WINDOW_HICONS = (small_h, big_h)

        out_res = ctypes.c_size_t(0)
        if small_h:
            ok_sm = user32.SendMessageTimeoutW(
                hwnd, WM_SETICON, ICON_SMALL, small_h, SMTO_ABORTIFHUNG, 300, ctypes.byref(out_res)
            )
            if not ok_sm:
                user32.PostMessageW(hwnd, WM_SETICON, ICON_SMALL, small_h)
        if big_h:
            ok_bg = user32.SendMessageTimeoutW(
                hwnd, WM_SETICON, ICON_BIG, big_h, SMTO_ABORTIFHUNG, 300, ctypes.byref(out_res)
            )
            if not ok_bg:
                user32.PostMessageW(hwnd, WM_SETICON, ICON_BIG, big_h)

        return {"ok": bool(small_h or big_h), "small_hicon": small_h, "big_hicon": big_h}
    except Exception as exc:
        _log_startup_error(f"apply_windows_window_icon 异常: {exc!r}")
        return {"ok": False, "small_hicon": 0, "big_hicon": 0, "error": str(exc)}


def _prepare_console_icon_path() -> tuple[str | None, bool]:
    """优先使用同级自定义 favicon.ico 或 console_icon.ico（自动生成多尺寸紫色图标），绝不回退默认 pythonw 图标。"""
    ensured = ensure_console_icon_file()
    if ensured is not None and ensured.is_file():
        return str(ensured), False
    try:
        _ctype, data = get_favicon_asset("ico")
        tmp_path = Path(tempfile.gettempdir()) / f"goldbach_watch_console_{os.getpid()}.ico"
        tmp_path.write_bytes(data)
        return str(tmp_path), True
    except Exception:
        return None, False


def open_console_window(url: str) -> None:
    """优雅回退：未安装 pywebview 时以原生 Edge/Chrome `--app=` 独立窗口打开控制台（切换主题绝不关窗重启）。"""
    browser = _find_chromium_app_browser()
    if browser:
        try:
            # 注意：图形浏览器应用窗口需保持正常可见显示，不能传入 _NO_WINDOW_FLAGS；严禁使用 --force-dark-mode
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
        *,
        window_mode: str = "browser",
        on_shutdown_callback: Callable[[], None] | None = None,
    ) -> None:
        super().__init__(server_address, handler_cls)
        self.engine = engine
        self.port = port
        self.window_mode = window_mode
        self.on_shutdown_callback = on_shutdown_callback
        self.started_at = wt.now_str()
        self.shutdown_event = threading.Event()
        self._shutdown_lock = threading.Lock()
        self._shutdown_started = False
        self._shutdown_done_event = threading.Event()
        self._engine_shutdown_lock = threading.Lock()
        self._engine_shutdown_done = False

    def shutdown_engine_once(self) -> None:
        with self._engine_shutdown_lock:
            if self._engine_shutdown_done:
                return
            self._engine_shutdown_done = True
        self.engine.shutdown()

    def wait_shutdown_done(self, timeout: float = 10.0) -> bool:
        return self._shutdown_done_event.wait(timeout=timeout)

    def request_shutdown_async(self, *, close_window: bool = True) -> None:
        with self._shutdown_lock:
            if self._shutdown_started:
                return
            self._shutdown_started = True
        self.shutdown_event.set()
        cb = self.on_shutdown_callback if close_window else None

        def _stopper() -> None:
            try:
                # 先极短让 HTTP 200 响应发出，随后立即销毁窗口并释放监听端口，避免退出后立即重启撞端口占用
                if close_window:
                    time.sleep(0.08)
                if cb is not None:
                    try:
                        cb()
                    except Exception:
                        pass
                try:
                    self.shutdown()
                except Exception:
                    pass
                try:
                    self.server_close()
                except Exception:
                    pass
                self.shutdown_engine_once()
            finally:
                self._shutdown_done_event.set()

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
                    raw_html = DASHBOARD_HTML.read_text(encoding="utf-8")
                    theme_state = load_ui_theme_state()
                    raw_html = raw_html.replace(
                        '<html lang="zh-CN" data-theme="light">',
                        f'<html lang="zh-CN" data-theme="{theme_state["theme"]}" data-theme-mode="{theme_state["mode"]}" data-server-theme-synced="{"1" if theme_state.get("persisted") else "0"}">',
                        1,
                    )
                    raw_html = raw_html.replace(
                        '<meta name="theme-color" id="metaThemeColor" content="#ffffff" />',
                        f'<meta name="theme-color" id="metaThemeColor" content="{theme_state["caption_color"]}" />',
                        1,
                    )
                    raw_html = raw_html.replace(
                        "<title>Goldbach Watch Console</title>",
                        f"<title>Goldbach Watch Console · v{APP_VERSION}</title>",
                        1,
                    )
                    self._send_bytes(HTTPStatus.OK, "text/html; charset=utf-8", raw_html.encode("utf-8"))
                    return
                except OSError as exc:
                    self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {"ok": False, "error": f"读取 dashboard.html 失败: {exc}"})
                    return
            self._send_bytes(HTTPStatus.OK, "text/html; charset=utf-8", PLACEHOLDER_HTML.encode("utf-8"))
            return

        if path == "/manifest.webmanifest":
            manifest = build_web_manifest()
            data = json.dumps(manifest, ensure_ascii=False).encode("utf-8")
            self._send_bytes(HTTPStatus.OK, "application/manifest+json; charset=utf-8", data, cache_control="no-store")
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
                "window_mode": self.server.window_mode,
                "window_ready": bool(_get_active_webview_hwnd()),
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

        if path == "/api/github/status":
            refresh = str((qs.get("refresh") or ["0"])[0]).strip().lower() in ("1", "true", "yes")
            snap = self.server.engine.refresh_github_status() if refresh else self.server.engine.get_github_snapshot()
            if not refresh and not snap.get("updated_at"):
                snap = self.server.engine.refresh_github_status()
            self._send_json(HTTPStatus.OK, {"ok": True, "github": snap})
            return

        if path == "/api/github/avatar":
            login = str((qs.get("login") or [""])[0]).strip().lstrip("@")
            if not login:
                login = str(self.server.engine.get_github_snapshot().get("login") or "").strip()
            asset = fetch_github_avatar_cached(login, self.server.engine)
            if asset is None:
                self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": "头像暂不可用"})
                return
            ctype, data = asset
            self._send_bytes(HTTPStatus.OK, ctype, data, cache_control="public, max-age=1800")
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
            if path == "/api/github/switch":
                body = self._read_json_body()
                login = str(body.get("login") or "").strip()
                if not login:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "缺少必填字段 login"})
                    return
                res = eng.switch_github_account(login)
                code = HTTPStatus.OK if res.get("ok") else (HTTPStatus.CONFLICT if res.get("busy") else HTTPStatus.BAD_REQUEST)
                self._send_json(code, res)
                return
            if path == "/api/github/logout":
                body = self._read_json_body()
                login = str(body.get("login") or "").strip() or None
                res = eng.logout_github_account(login)
                code = HTTPStatus.OK if res.get("ok") else (HTTPStatus.CONFLICT if res.get("busy") else HTTPStatus.BAD_REQUEST)
                self._send_json(code, res)
                return
            if path == "/api/github/login/start":
                body = self._read_json_body()
                mode = str(body.get("mode") or "gh").strip().lower()
                res = eng.start_github_login(mode=mode)
                code = HTTPStatus.OK if res.get("ok") else (HTTPStatus.CONFLICT if res.get("busy") else HTTPStatus.BAD_REQUEST)
                self._send_json(code, res)
                return
            if path == "/api/github/login/cancel":
                res = eng.cancel_github_login()
                self._send_json(HTTPStatus.OK, res)
                return
            if path == "/api/github/sync":
                res = eng.sync_github_account()
                self._send_json(HTTPStatus.OK if res.get("ok") else HTTPStatus.BAD_REQUEST, res)
                return
            if path == "/api/ui/theme":
                body = self._read_json_body()
                mode = body.get("mode")
                theme = body.get("theme")
                caption_color = body.get("caption_color")
                res = save_ui_theme_state(
                    mode=mode,
                    theme=theme,
                    caption_color=caption_color,
                )
                dwm_res = apply_windows_titlebar_theme(
                    res["theme"],
                    caption_color=res["caption_color"],
                    hwnd=_get_active_webview_hwnd(),
                    allow_title_fallback=_is_webview_active(),
                )
                res["native_titlebar_updated"] = int(dwm_res.get("updated_windows") or 0)
                res["supported"] = bool(dwm_res.get("supported"))
                if "hr_dark" in dwm_res:
                    res["hr_dark"] = dwm_res.get("hr_dark")
                if "hr_caption" in dwm_res:
                    res["hr_caption"] = dwm_res.get("hr_caption")
                self._send_json(HTTPStatus.OK, res)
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
            if existing.get("window_mode") == "webview":
                # 若已有 pywebview 实例正在初始化窗口，轮询等待其出现并置前，绝不误弹 Edge 白色顶栏窗口
                deadline = time.monotonic() + 5.0
                focused = False
                while time.monotonic() < deadline:
                    if focus_existing_console_window():
                        focused = True
                        break
                    time.sleep(0.2)
                if not focused:
                    open_console_window(url)
            elif not focus_existing_console_window():
                open_console_window(url)
        return 0

    if not wt.CLI_SCRIPT.is_file():
        msg = f"错误：未找到官方 CLI 脚本 {wt.CLI_SCRIPT}"
        wt.log(msg)
        _log_startup_error(msg)
        return 1

    try:
        initial_cfg = _merge_web_initial_config(config_path, cli_args=cli_args)
        engine = wt.MonitorEngine(initial_cfg, persist_config=True, config_path=config_path)
    except ValueError as exc:
        msg = f"错误：初始化监控引擎配置失败: {exc}"
        wt.log(msg)
        _log_startup_error(msg)
        return 1

    webview_mod = _try_import_pywebview() if open_browser else None
    window_mode = "webview" if webview_mod is not None else "browser"
    destroy_window_ref: list[Callable[[], None]] = []

    def _close_webview_on_shutdown() -> None:
        if destroy_window_ref:
            destroy_window_ref[0]()

    httpd: ConsoleHTTPServer | None = None
    last_bind_err: OSError | None = None
    bind_deadline = time.monotonic() + 5.0
    while True:
        try:
            httpd = ConsoleHTTPServer(
                (BIND_HOST, port),
                ConsoleRequestHandler,
                engine=engine,
                port=port,
                window_mode=window_mode,
                on_shutdown_callback=_close_webview_on_shutdown if webview_mod is not None else None,
            )
            break
        except OSError as exc:
            last_bind_err = exc
            # 若刚好撞上并发启动已就绪的实例，直接唤醒并退出；否则短暂等待旧进程释放端口再重试
            if existing_retry := probe_existing_instance(port, timeout=0.4):
                wt.log(f"[Web控制台] 检测到并发实例已就绪（PID={existing_retry.get('pid')}），切换为唤醒窗口。")
                engine.shutdown()
                if open_browser and not focus_existing_console_window() and existing_retry.get("window_mode") != "webview":
                    open_console_window(url)
                return 0
            if time.monotonic() >= bind_deadline:
                break
            time.sleep(0.25)

    if httpd is None:
        msg = f"错误：无法监听 {BIND_HOST}:{port}（端口可能被其他程序占用）: {last_bind_err}"
        wt.log(msg)
        _log_startup_error(msg)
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

    wt.log(f"[Web控制台] 本地服务已启动：{url}（PID={os.getpid()}，仅监听 {BIND_HOST}，窗口模式={window_mode}）")
    if auto_start:
        engine.start(fetch_initial_quota=True)
    else:
        engine.prepare_standby(fetch_initial_quota=True)

    if webview_mod is not None:
        server_thread = threading.Thread(
            target=httpd.serve_forever,
            kwargs={"poll_interval": 0.25},
            name="web-http-server",
            daemon=True,
        )
        server_thread.start()

        set_windows_app_user_model_id(APP_USER_MODEL_ID)
        icon_path, icon_is_temp = _prepare_console_icon_path()
        window_title = f"{CONSOLE_TITLE_PREFIX} · v{APP_VERSION}"
        initial_theme = load_ui_theme_state()
        win: Any = None

        try:
            win = webview_mod.create_window(
                window_title,
                url,
                width=1440,
                height=900,
                min_size=(920, 600),
                maximized=True,
                background_color=initial_theme["caption_color"],
                text_select=True,
                zoomable=True,
            )

            def _apply_initial_titlebar() -> None:
                try:
                    native = getattr(win, "native", None)
                    handle = getattr(native, "Handle", None) if native is not None else None
                    hwnd = int(handle.ToInt64()) if handle is not None else 0
                except Exception:
                    hwnd = 0
                _set_active_webview_window(win, hwnd, active=True)
                if hwnd and icon_path:
                    apply_windows_window_icon(hwnd, icon_path)
                latest = load_ui_theme_state()
                apply_windows_titlebar_theme(
                    latest["theme"],
                    caption_color=latest["caption_color"],
                    hwnd=hwnd,
                    allow_title_fallback=True,
                )

            did_maximize = False

            def _on_window_shown() -> None:
                nonlocal did_maximize
                _apply_initial_titlebar()
                if not did_maximize:
                    did_maximize = True
                    try:
                        win.maximize()
                    except Exception:
                        pass

            win.events.before_show += _apply_initial_titlebar
            win.events.shown += _on_window_shown
            win.events.loaded += _apply_initial_titlebar

            def _destroy_win() -> None:
                try:
                    win.destroy()
                except Exception:
                    pass

            destroy_window_ref.append(_destroy_win)
            _set_active_webview_window(win, 0, active=True)
            webview_mod.start(gui="edgechromium", debug=False, icon=icon_path)
        except Exception as exc:
            msg = f"[Web控制台] pywebview 原生窗口启动失败，已回退至浏览器应用窗口：{exc}\n{traceback.format_exc()}"
            wt.log(f"[Web控制台] pywebview 原生窗口启动失败，已回退至浏览器应用窗口：{exc}")
            _log_startup_error(msg)
            _set_active_webview_window(None, 0, active=False)
            if not httpd.shutdown_event.is_set():
                open_console_window(url)
                try:
                    while server_thread.is_alive():
                        server_thread.join(timeout=0.5)
                except KeyboardInterrupt:
                    wt.log("[Web控制台] 收到中断信号，正在安全关闭...")
        finally:
            _set_active_webview_window(None, 0, active=False)
            httpd.request_shutdown_async(close_window=False)
            server_thread.join(timeout=4.0)
            try:
                httpd.server_close()
            except Exception:
                pass
            httpd.wait_shutdown_done(timeout=10.0)
            httpd.shutdown_engine_once()
            _release_active_window_hicons()
            if icon_is_temp and icon_path:
                try:
                    Path(icon_path).unlink(missing_ok=True)
                except OSError:
                    pass
        return 0

    if open_browser:
        threading.Timer(0.35, open_console_window, args=(url,)).start()

    try:
        httpd.serve_forever(poll_interval=0.25)
    except KeyboardInterrupt:
        wt.log("[Web控制台] 收到中断信号，正在安全关闭...")
    finally:
        try:
            httpd.server_close()
        except Exception:
            pass
        httpd.shutdown_engine_once()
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
    try:
        args = parse_web_args()
        return run_web_server(
            port=args.port,
            open_browser=not args.no_browser,
            auto_start=bool(args.auto_start and not args.no_autostart),
            config_path=Path(args.config).resolve(),
        )
    except Exception:
        _log_startup_error(f"未捕获启动异常:\n{traceback.format_exc()}")
        raise


if __name__ == "__main__":
    raise SystemExit(main())
