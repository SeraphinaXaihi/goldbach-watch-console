#!/usr/bin/env python3
"""本地 Web 控制服务（仅绑定 127.0.0.1，Python 3.10+）。

功能：
1. 启动前自动探测 127.0.0.1:<port>/api/health，实现单实例防多开；若已在运行则优先唤醒现有窗口并退出。
2. Windows 下优先使用 pywebview（Edge WebView2 原生窗口）实现零关窗、0ms 无感深浅标题栏实时切换；未安装时优雅回退至 Edge/Chrome --app 窗口。
3. 托管同级 dashboard.html，提供完整 REST API、SSE 实时事件流（25 秒保活心跳）与安全增量日志读取。
4. 仅使用自身所在目录相对定位，零个人硬编码路径。
"""

from __future__ import annotations

import argparse
import ctypes
from datetime import datetime
import hashlib
import hmac
from http import HTTPStatus
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
import os
from pathlib import Path
import queue
import re
import secrets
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
REMOTE_CONFIG_FILE = SCRIPT_DIR / "remote_config.json"
LOCAL_CLOUDFLARED_PATH = SCRIPT_DIR / "tools" / ("cloudflared.exe" if os.name == "nt" else "cloudflared")
REMOTE_COOKIE_NAME = "gwc_remote_session"
REMOTE_SESSION_TTL_SECONDS = 7 * 24 * 3600
REMOTE_LOGIN_MAX_FAILURES = 5
REMOTE_LOGIN_LOCK_SECONDS = 60.0
REMOTE_LOGIN_MAX_TRACKED_IPS = 1024
REMOTE_LOGIN_FAILURE_TTL = 600.0
REMOTE_GLOBAL_FAILURE_THRESHOLD = 20
REMOTE_GLOBAL_LOCK_SECONDS = 60.0
REMOTE_MAX_PASSWORD_LEN = 256
REMOTE_PBKDF2_ITERATIONS = 120_000
REMOTE_PROXY_HEADERS = (
    "CF-Connecting-IP",
    "Cf-Ray",
    "CF-Visitor",
    "True-Client-IP",
    "X-Forwarded-For",
    "X-Real-IP",
    "Forwarded",
    "X-Forwarded-Host",
    "X-Forwarded-Proto",
    "X-Forwarded-Port",
    "Via",
)
REMOTE_FORBIDDEN_POST_PATHS = frozenset({
    "/api/control/shutdown",
    "/api/shutdown",
    "/api/remote/config",
    "/api/update/apply",
    "/api/github/logout",
    "/api/github/switch",
    "/api/github/login/start",
    "/api/github/login/cancel",
    "/api/github/sync",
})
MAX_CONCURRENT_SSE = 32
HTTP_SOCKET_TIMEOUT_SECONDS = 30.0
_TRYCLOUDFLARE_URL_RE = re.compile(r"https://[A-Za-z0-9-]+\.trycloudflare\.com\b")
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
SSE_HEARTBEAT_SECONDS = 25.0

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
_APPLE_TOUCH_ICON_CACHE: bytes | None = None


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
    global _FAVICON_PNG_CACHE, _FAVICON_ICO_CACHE, _APPLE_TOUCH_ICON_CACHE
    mapping = {
        "svg": ("favicon.svg", "image/svg+xml; charset=utf-8"),
        "png": ("favicon.png", "image/png"),
        "ico": ("favicon.ico", "image/x-icon"),
        "apple-touch": ("apple-touch-icon.png", "image/png"),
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
        if kind == "apple-touch":
            if _APPLE_TOUCH_ICON_CACHE is None:
                _APPLE_TOUCH_ICON_CACHE = _build_default_favicon_png(180)
            return ctype, _APPLE_TOUCH_ICON_CACHE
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
_GH_AVATAR_CACHE: dict[str, tuple[float, str, bytes] | tuple[float, None, None]] = {}
_GH_AVATAR_CACHE_TTL = 1800.0
_GH_AVATAR_NEG_CACHE_TTL = 60.0
_GH_AVATAR_MAX_BYTES = 2 * 1024 * 1024


def fetch_github_avatar_cached(login: str, engine: wt.MonitorEngine) -> tuple[str, bytes] | None:
    """轻量同源 GitHub 头像代理与有界内存缓存（严格限定官方头像域名、零 Token 透传、含 60s 负缓存）。"""
    clean = str(login or "").strip().lstrip("@")
    if not clean or not _SAFE_GH_LOGIN_RE.match(clean):
        return None
    cache_key = clean.lower()
    now = time.monotonic()
    with _GH_AVATAR_CACHE_LOCK:
        cached = _GH_AVATAR_CACHE.get(cache_key)
        if cached is not None:
            ts, ctype_c, data_c = cached
            if ctype_c is None:
                if (now - ts) < _GH_AVATAR_NEG_CACHE_TTL:
                    return None
            elif (now - ts) < _GH_AVATAR_CACHE_TTL and data_c is not None:
                return ctype_c, data_c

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
                now_done = time.monotonic()
                with _GH_AVATAR_CACHE_LOCK:
                    if cache_key not in _GH_AVATAR_CACHE and len(_GH_AVATAR_CACHE) >= 32:
                        oldest_key = min(_GH_AVATAR_CACHE.items(), key=lambda kv: kv[1][0])[0]
                        _GH_AVATAR_CACHE.pop(oldest_key, None)
                    _GH_AVATAR_CACHE[cache_key] = (now_done, ctype, data)
                return ctype, data
        except Exception:
            continue
    now_fail = time.monotonic()
    with _GH_AVATAR_CACHE_LOCK:
        if cache_key not in _GH_AVATAR_CACHE and len(_GH_AVATAR_CACHE) >= 32:
            oldest_key = min(_GH_AVATAR_CACHE.items(), key=lambda kv: kv[1][0])[0]
            _GH_AVATAR_CACHE.pop(oldest_key, None)
        _GH_AVATAR_CACHE[cache_key] = (now_fail, None, None)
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
            {"src": "/apple-touch-icon.png?v=2", "sizes": "180x180", "type": "image/png"},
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
        loaded_small = 0
        loaded_big = 0
        if not small_h:
            sm_w = max(16, int(user32.GetSystemMetrics(SM_CXSMICON) or 16))
            sm_h = max(16, int(user32.GetSystemMetrics(SM_CYSMICON) or 16))
            loaded_small = int(user32.LoadImageW(None, icon_str, IMAGE_ICON, sm_w, sm_h, LR_LOADFROMFILE) or 0)
            if not loaded_small:
                loaded_small = int(user32.LoadImageW(None, icon_str, IMAGE_ICON, 0, 0, LR_LOADFROMFILE | LR_DEFAULTSIZE) or 0)
        if not big_h:
            big_w = max(32, int(user32.GetSystemMetrics(SM_CXICON) or 32))
            big_h = max(32, int(user32.GetSystemMetrics(SM_CYICON) or 32))
            loaded_big = int(user32.LoadImageW(None, icon_str, IMAGE_ICON, big_w, big_h, LR_LOADFROMFILE) or 0)
            if not loaded_big:
                loaded_big = int(user32.LoadImageW(None, icon_str, IMAGE_ICON, 0, 0, LR_LOADFROMFILE | LR_DEFAULTSIZE) or 0)

        dup_handles: list[int] = []
        with _WEBVIEW_LOCK:
            cur_sm, cur_bg = _ACTIVE_WINDOW_HICONS
            if cur_sm:
                small_h = cur_sm
                if loaded_small:
                    dup_handles.append(loaded_small)
            elif loaded_small:
                small_h = loaded_small
            if cur_bg:
                big_h = cur_bg
                if loaded_big:
                    dup_handles.append(loaded_big)
            elif loaded_big:
                big_h = loaded_big
            _ACTIVE_WINDOW_HICONS = (small_h, big_h)

        if dup_handles:
            try:
                user32.DestroyIcon.argtypes = [wintypes.HICON]
                user32.DestroyIcon.restype = wintypes.BOOL
                for dh in dup_handles:
                    user32.DestroyIcon(dh)
            except Exception:
                pass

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
                stdin=subprocess.DEVNULL,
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


def _get_header_ci(headers: Any, name: str) -> str:
    """大小写不敏感读取 HTTP 请求头（兼容 dict 与 http.client.HTTPMessage）。"""
    if headers is None:
        return ""
    if hasattr(headers, "get"):
        val = headers.get(name)
        if val is not None:
            return str(val).strip()
    target = name.lower()
    items = headers.items() if hasattr(headers, "items") else []
    for k, v in items:
        if str(k).lower() == target and v is not None:
            return str(v).strip()
    return ""


def _get_headers_all_ci(headers: Any, name: str) -> list[str]:
    """返回同名请求头的全部值列表（用于防御重复 Host 走私与空代理头绕过）。"""
    if headers is None:
        return []
    if hasattr(headers, "get_all"):
        vals = headers.get_all(name)
        if vals is not None:
            return [str(v).strip() for v in vals]
    target = name.lower()
    items = headers.items() if hasattr(headers, "items") else []
    return [str(v).strip() for k, v in items if str(k).lower() == target]


def _has_header_ci(headers: Any, name: str) -> bool:
    """按头键是否存在判定代理头（即使空值头也绝不放行直连）。"""
    return bool(_get_headers_all_ci(headers, name))


def _normalize_host_port(raw_host: str, *, default_port: int | None = None) -> str:
    """规范化 Host/Origin netloc：小写化并剥离默认端口（:443 / :80），兼容 IPv6。"""
    text = str(raw_host or "").strip().strip('"').strip("'").lower()
    if not text:
        return ""
    # 防御误传带协议的值
    if "://" in text:
        try:
            text = (urlparse(text).netloc or "").strip().lower()
        except Exception:
            return ""
    if not text:
        return ""
    # IPv6 字面量：[::1]:443 或 [::1]
    if text.startswith("["):
        end_idx = text.find("]")
        if end_idx == -1:
            return text
        host_part = text[: end_idx + 1]
        rest = text[end_idx + 1 :]
        if rest.startswith(":"):
            port_str = rest[1:]
            if default_port is not None and port_str == str(default_port):
                return host_part
            if default_port is None and port_str in ("80", "443"):
                return host_part
            return f"{host_part}:{port_str}"
        return host_part
    if ":" in text:
        host_part, port_str = text.rsplit(":", 1)
        if port_str.isdigit():
            if default_port is not None and port_str == str(default_port):
                return host_part
            if default_port is None and port_str in ("80", "443"):
                return host_part
    return text


def _extract_forwarded_hosts(headers: Any) -> list[str]:
    """解析反向代理透传的外网主机名（X-Forwarded-Host 与 RFC 7239 Forwarded）。"""
    hosts: list[str] = []
    seen: set[str] = set()

    def _add(val: str) -> None:
        norm = _normalize_host_port(val)
        if norm and norm not in seen:
            seen.add(norm)
            hosts.append(norm)

    for raw in _get_headers_all_ci(headers, "X-Forwarded-Host"):
        for part in raw.split(","):
            _add(part)

    for raw in _get_headers_all_ci(headers, "Forwarded"):
        for entry in raw.split(","):
            for param in entry.split(";"):
                k, sep, v = param.partition("=")
                if sep and k.strip().lower() == "host":
                    _add(v)
    return hosts


def classify_request_access(
    client_ip: str,
    headers: Any,
    server_port: int,
    *,
    tunnel_mode: str = "quick",
) -> dict[str, Any]:
    """严格区分本机直连与远程访问，防止反代/Tunnel 流量以 127.0.0.1 绕过鉴权。

    仅当：
    1) TCP 来源 IP 为 127.0.0.1 / ::1；
    2) 不存在任何反代转发头（CF-Connecting-IP / Cf-Ray / Forwarded / X-Forwarded-* / X-Real-IP / Via 等）；
    3) 恰好携带 1 个 Host 头，且严格为 127.0.0.1:<port> / localhost:<port> / [::1]:<port>；
    三者同时满足才视为本机直连，其余一律判定为远程访问。
    """
    ip_norm = str(client_ip or "").strip().lower()
    is_loopback = ip_norm in ("127.0.0.1", "::1", "::ffff:127.0.0.1")

    has_proxy_header = any(_has_header_ci(headers, h) for h in REMOTE_PROXY_HEADERS)

    host_vals = _get_headers_all_ci(headers, "Host")
    host_raw = host_vals[0].lower() if len(host_vals) == 1 else ""
    allowed_local_hosts = {f"127.0.0.1:{server_port}", f"localhost:{server_port}", f"[::1]:{server_port}"}
    host_is_local = (len(host_vals) == 1) and (host_raw in allowed_local_hosts)

    is_remote = not (is_loopback and not has_proxy_header and host_is_local)

    # 提取远程客户端 IP（用于防爆破限流键；仅在 Cloudflare 模式下信任 CF-Connecting-IP，否则取 XFF 最右端反代追加 IP）
    cf_ray = _get_header_ci(headers, "Cf-Ray")
    cf_ip = _get_header_ci(headers, "CF-Connecting-IP")
    real_ip = _get_header_ci(headers, "X-Real-IP")
    xff = _get_header_ci(headers, "X-Forwarded-For")
    xff_parts = [p.strip() for p in xff.split(",") if p.strip()] if xff else []
    xff_trusted = xff_parts[-1] if xff_parts else ""
    if tunnel_mode in ("quick", "token") and cf_ip and (cf_ray or not real_ip):
        remote_ip = cf_ip
    elif real_ip:
        remote_ip = real_ip
    elif xff_trusted:
        remote_ip = xff_trusted
    elif cf_ip:
        remote_ip = cf_ip
    else:
        remote_ip = ip_norm or "unknown"
    remote_ip = remote_ip[:64]

    xfp = _get_header_ci(headers, "X-Forwarded-Proto").lower()
    cf_visitor = _get_header_ci(headers, "CF-Visitor").lower()
    is_https = (
        xfp == "https"
        or '"https"' in cf_visitor
        or (tunnel_mode in ("quick", "token") and bool(cf_ray))
    )
    return {
        "is_remote": is_remote,
        "remote_ip": remote_ip,
        "is_https": is_https,
        "has_proxy_header": has_proxy_header,
        "host": host_raw,
        "forwarded_hosts": _extract_forwarded_hosts(headers),
    }


def extract_trycloudflare_url(text: str) -> str | None:
    """从 cloudflared 输出文本中提取 https://*.trycloudflare.com 公网地址。"""
    if not text:
        return None
    m = _TRYCLOUDFLARE_URL_RE.search(text)
    return m.group(0) if m else None


_NGROK_DOMAIN_HOST_RE = re.compile(
    r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)+$"
)
_NGROK_LOG_URL_RE = re.compile(r"\burl=(https://[A-Za-z0-9.-]+)\b")


def normalize_ngrok_domain(raw: str) -> tuple[str, str]:
    """校验并规范化 ngrok 固定域名，返回 (纯主机名, https://完整地址)；严禁空格/路径/参数注入字符。"""
    text = str(raw or "").strip()
    if not text:
        return "", ""
    if any(ch.isspace() for ch in text):
        raise ValueError("ngrok 固定域名不能包含空白字符")
    if "://" in text:
        parsed = urlparse(text)
        if parsed.scheme.lower() not in ("https", "http"):
            raise ValueError("ngrok 固定域名仅支持 https:// 或纯域名格式")
        if parsed.username or parsed.password or parsed.port or parsed.query or parsed.fragment or (parsed.path not in ("", "/")):
            raise ValueError("ngrok 固定域名请仅填写域名本身（如 https://your-name.ngrok-free.dev）")
        host = (parsed.hostname or "").strip().lower().rstrip(".")
    else:
        host = text.strip().rstrip("/").lower().rstrip(".")
    if not host or len(host) > 253 or host.startswith("-") or not _NGROK_DOMAIN_HOST_RE.match(host):
        raise ValueError("ngrok 固定域名格式无效（示例：https://your-name.ngrok-free.dev）")
    return host, f"https://{host}"


def find_cloudflared_executable(script_dir: Path = SCRIPT_DIR) -> str | None:
    """自动探测本机 cloudflared：优先检查项目 tools 目录，再检索系统 PATH。"""
    local_bin = script_dir / "tools" / ("cloudflared.exe" if os.name == "nt" else "cloudflared")
    if local_bin.is_file():
        return str(local_bin)
    found = shutil.which("cloudflared")
    if found:
        return str(found)
    return None


def find_ngrok_executable(script_dir: Path = SCRIPT_DIR) -> str | None:
    """自动探测本机 ngrok：优先项目 tools 目录、系统 PATH，再兜底 Windows 常见安装路径。"""
    local_bin = script_dir / "tools" / ("ngrok.exe" if os.name == "nt" else "ngrok")
    if local_bin.is_file():
        return str(local_bin)
    found = shutil.which("ngrok")
    if found:
        return str(found)
    if os.name == "nt":
        extra_cands = [
            Path(os.environ.get("LOCALAPPDATA") or "") / "Microsoft" / "WinGet" / "Links" / "ngrok.exe",
            Path(os.environ.get("LOCALAPPDATA") or "") / "ngrok" / "ngrok.exe",
            Path(os.environ.get("ProgramFiles") or r"C:\Program Files") / "ngrok" / "ngrok.exe",
            Path(os.environ.get("USERPROFILE") or "") / "scoop" / "shims" / "ngrok.exe",
            Path(r"C:\ProgramData\chocolatey\bin\ngrok.exe"),
        ]
        for cand in extra_cands:
            try:
                if cand.is_file():
                    return str(cand)
            except OSError:
                pass
    return None


def hash_remote_password(password: str, salt_hex: str | None = None) -> tuple[str, str]:
    """使用 PBKDF2-HMAC-SHA256 计算密码哈希，返回 (hash_hex, salt_hex)。"""
    salt_hex_clean = salt_hex.strip().lower() if isinstance(salt_hex, str) and salt_hex.strip() else secrets.token_hex(16)
    salt_bytes = bytes.fromhex(salt_hex_clean)
    digest = hashlib.pbkdf2_hmac(
        "sha256",
        password.encode("utf-8"),
        salt_bytes,
        REMOTE_PBKDF2_ITERATIONS,
    ).hex()
    return digest, salt_hex_clean


def verify_remote_password(password: str, salt_hex: str, expected_hash_hex: str) -> bool:
    """常量时间校验远程访问密码。"""
    if not password or not salt_hex or not expected_hash_hex:
        return False
    try:
        actual_hash, _ = hash_remote_password(password, salt_hex=salt_hex)
    except ValueError:
        return False
    return hmac.compare_digest(actual_hash, expected_hash_hex.strip().lower())


def generate_remote_password(length: int = 12) -> str:
    """生成高强度、易手机输入且避开易混淆字符的随机口令。"""
    alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz23456789"
    return "".join(secrets.choice(alphabet) for _ in range(max(8, length)))


def _kill_process_tree_silent(proc: subprocess.Popen[Any] | None) -> None:
    """彻底静默回收子进程及其子进程树，并显式关闭 stdout 管道防止句柄泄漏。"""
    if proc is None:
        return
    pid = getattr(proc, "pid", None)
    try:
        if proc.poll() is None:
            if os.name == "nt" and pid:
                try:
                    subprocess.run(
                        ["taskkill", "/F", "/T", "/PID", str(pid)],
                        stdin=subprocess.DEVNULL,
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        timeout=5,
                        **wt._hidden_subprocess_kwargs(),
                    )
                except Exception:
                    pass
            elif os.name != "nt" and pid:
                try:
                    os.killpg(pid, signal.SIGKILL)
                except Exception:
                    pass
            if proc.poll() is None:
                try:
                    proc.terminate()
                    proc.wait(timeout=2.5)
                except Exception:
                    try:
                        proc.kill()
                    except Exception:
                        pass
    except Exception:
        pass
    try:
        if proc.stdout is not None:
            proc.stdout.close()
    except Exception:
        pass
    try:
        proc.wait(timeout=1.5)
    except Exception:
        pass


class RemoteAccessManager:
    """远程访问密码锁、签名 Cookie、有界防爆破限流、服务端登出吊销与 ngrok / Cloudflare Tunnel 托管管理器。"""

    VALID_MODES = ("ngrok", "quick", "token", "external")

    def __init__(
        self,
        *,
        port: int,
        config_path: Path = REMOTE_CONFIG_FILE,
        script_dir: Path = SCRIPT_DIR,
        on_change: Callable[[dict[str, Any]], None] | None = None,
    ) -> None:
        self.port = int(port)
        self.config_path = Path(config_path)
        self.script_dir = Path(script_dir)
        self._on_change = on_change
        self._lock = threading.RLock()
        self._pbkdf2_sem = threading.BoundedSemaphore(4)
        self._config: dict[str, Any] = self._load_config()

        # 有界防爆破记录：{client_ip: {"count": int, "locked_until": float, "last_seen": float}}
        self._login_failures: dict[str, dict[str, float | int]] = {}
        self._global_fail_count: int = 0
        self._global_locked_until: float = 0.0

        # 服务端显式登出吊销集：{nonce: expires_ts}（自动惰性清理过期项，有界上限 2048）
        self._revoked_nonces: dict[str, int] = {}

        # Tunnel 运行态
        self._tunnel_proc: subprocess.Popen[str] | None = None
        self._tunnel_kind: str = ""  # ngrok / cloudflared
        self._tunnel_gen: int = 0
        self._tunnel_phase: str = "stopped"  # stopped / starting / running / external / error
        self._tunnel_public_url: str = ""
        self._tunnel_error: str = ""
        self._tunnel_started_at: str = ""
        self._updated_at: str = wt.now_str()

    def get_tunnel_mode(self) -> str:
        with self._lock:
            return str(self._config.get("tunnel_mode") or "quick")

    def _default_config(self) -> dict[str, Any]:
        return {
            "enabled": False,
            "password_hash": "",
            "password_salt": "",
            "cookie_secret": secrets.token_hex(32),
            "tunnel_mode": "quick",
            "ngrok_domain": "",
            "named_tunnel_token": "",
            "custom_public_url": "",
        }

    def _load_config(self) -> dict[str, Any]:
        cfg = self._default_config()
        if not self.config_path.is_file():
            return cfg
        try:
            raw = json.loads(self.config_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return cfg
        if not isinstance(raw, dict):
            return cfg
        cfg["enabled"] = bool(raw.get("enabled", False))
        cfg["password_hash"] = str(raw.get("password_hash") or "").strip().lower()
        cfg["password_salt"] = str(raw.get("password_salt") or "").strip().lower()
        secret = str(raw.get("cookie_secret") or "").strip().lower()
        if len(secret) >= 32:
            cfg["cookie_secret"] = secret
        mode = str(raw.get("tunnel_mode") or "quick").strip().lower()
        cfg["tunnel_mode"] = mode if mode in self.VALID_MODES else "quick"
        raw_ngrok = str(raw.get("ngrok_domain") or "").strip()
        try:
            _, norm_ngrok_url = normalize_ngrok_domain(raw_ngrok)
            cfg["ngrok_domain"] = norm_ngrok_url
        except ValueError:
            cfg["ngrok_domain"] = ""
        cfg["named_tunnel_token"] = str(raw.get("named_tunnel_token") or "").strip()
        cfg["custom_public_url"] = str(raw.get("custom_public_url") or "").strip()
        return cfg

    def _save_config_locked(self) -> None:
        self.config_path.parent.mkdir(parents=True, exist_ok=True)
        payload = json.dumps(self._config, ensure_ascii=False, indent=2) + "\n"
        tmp = self.config_path.with_suffix(f".{os.getpid()}.{threading.get_ident()}.tmp")
        try:
            tmp.write_text(payload, encoding="utf-8")
            os.replace(tmp, self.config_path)
            if os.name != "nt":
                try:
                    os.chmod(self.config_path, 0o600)
                except OSError:
                    pass
        finally:
            try:
                if tmp.exists():
                    tmp.unlink(missing_ok=True)
            except OSError:
                pass

    def _prune_login_failures_locked(self, now_ts: float) -> None:
        if not self._login_failures:
            return
        stale = [
            k for k, v in self._login_failures.items()
            if float(v.get("locked_until", 0.0)) <= now_ts
            and (now_ts - float(v.get("last_seen", 0.0))) > REMOTE_LOGIN_FAILURE_TTL
        ]
        for k in stale:
            self._login_failures.pop(k, None)
        while len(self._login_failures) >= REMOTE_LOGIN_MAX_TRACKED_IPS:
            oldest = min(self._login_failures.items(), key=lambda kv: float(kv[1].get("last_seen", 0.0)))[0]
            self._login_failures.pop(oldest, None)

    def _prune_revoked_nonces_locked(self, ts_now: int) -> None:
        if not self._revoked_nonces:
            return
        expired = [n for n, exp in self._revoked_nonces.items() if exp < ts_now]
        for n in expired:
            self._revoked_nonces.pop(n, None)
        while len(self._revoked_nonces) > 2048:
            oldest = min(self._revoked_nonces.items(), key=lambda kv: kv[1])[0]
            self._revoked_nonces.pop(oldest, None)

    def revoke_session_cookie(self, token: str) -> None:
        """显式登出时在服务端吊销当前 Cookie nonce，防止被复制的旧 Cookie 在 7 天内继续使用。"""
        if not token or not isinstance(token, str):
            return
        parts = token.strip().split(".")
        if len(parts) != 4:
            return
        _issued_s, expires_s, nonce, _sig = parts
        try:
            exp_ts = int(expires_s)
        except ValueError:
            exp_ts = int(time.time()) + REMOTE_SESSION_TTL_SECONDS
        if not nonce:
            return
        ts_now = int(time.time())
        with self._lock:
            self._prune_revoked_nonces_locked(ts_now)
            self._revoked_nonces[nonce] = max(exp_ts, ts_now + 60)

    def _notify_change(self) -> None:
        cb = self._on_change
        if cb is None:
            return
        try:
            cb(self.get_status_snapshot(is_remote=False))
        except Exception:
            pass

    def is_enabled(self) -> bool:
        with self._lock:
            return bool(self._config.get("enabled"))

    def has_password(self) -> bool:
        with self._lock:
            return bool(self._config.get("password_hash") and self._config.get("password_salt"))

    def sign_session_cookie(self, now: float | None = None) -> str:
        ts_now = int(time.time() if now is None else now)
        expires = ts_now + REMOTE_SESSION_TTL_SECONDS
        nonce = secrets.token_hex(8)
        payload = f"{ts_now}.{expires}.{nonce}"
        with self._lock:
            secret = str(self._config.get("cookie_secret") or "")
        sig = hmac.new(secret.encode("utf-8"), payload.encode("utf-8"), hashlib.sha256).hexdigest()
        return f"{payload}.{sig}"

    def verify_session_cookie(self, token: str, now: float | None = None) -> bool:
        if not token or not isinstance(token, str):
            return False
        parts = token.strip().split(".")
        if len(parts) != 4:
            return False
        issued_s, expires_s, nonce, sig = parts
        if not nonce or len(sig) != 64:
            return False
        try:
            issued_ts = int(issued_s)
            expires_ts = int(expires_s)
        except ValueError:
            return False
        ts_now = int(time.time() if now is None else now)
        if ts_now > expires_ts or issued_ts > ts_now + 300:
            return False
        payload = f"{issued_s}.{expires_s}.{nonce}"
        with self._lock:
            if not self._config.get("enabled"):
                return False
            if nonce in self._revoked_nonces:
                return False
            secret = str(self._config.get("cookie_secret") or "")
        expected_sig = hmac.new(secret.encode("utf-8"), payload.encode("utf-8"), hashlib.sha256).hexdigest()
        return hmac.compare_digest(sig.lower(), expected_sig.lower())

    def extract_cookie_token(self, cookie_header: str) -> str:
        if not cookie_header:
            return ""
        jar = SimpleCookie()
        try:
            jar.load(cookie_header)
        except Exception:
            return ""
        morsel = jar.get(REMOTE_COOKIE_NAME)
        return str(morsel.value).strip() if morsel is not None else ""

    def format_set_cookie(self, token: str, *, is_https: bool, max_age: int = REMOTE_SESSION_TTL_SECONDS) -> str:
        parts = [
            f"{REMOTE_COOKIE_NAME}={token}",
            "Path=/",
            f"Max-Age={max(0, int(max_age))}",
            "HttpOnly",
            "SameSite=Lax",
        ]
        if is_https:
            parts.append("Secure")
        return "; ".join(parts)

    def authenticate_login(
        self,
        password: str,
        client_key: str,
        *,
        now: float | None = None,
    ) -> tuple[bool, int, dict[str, Any], str | None]:
        """校验远程密码并执行有界防爆破限流（PBKDF2 在锁外执行，避免阻塞全局状态锁）。"""
        now_ts = time.monotonic() if now is None else float(now)
        key = (str(client_key or "unknown").strip() or "unknown")[:64]
        pw_str = str(password or "")

        with self._lock:
            if not self._config.get("enabled"):
                return False, int(HTTPStatus.FORBIDDEN), {"ok": False, "error": "电脑端当前未开启远程访问"}, None
            p_hash = str(self._config.get("password_hash") or "")
            p_salt = str(self._config.get("password_salt") or "")
            if not p_hash or not p_salt:
                return False, int(HTTPStatus.FORBIDDEN), {"ok": False, "error": "电脑端尚未设置远程访问密码"}, None
            if self._global_locked_until > now_ts:
                wait_g = max(1, int(math.ceil(self._global_locked_until - now_ts)))
                return (
                    False,
                    int(HTTPStatus.TOO_MANY_REQUESTS),
                    {"ok": False, "error": f"远程登录尝试过于频繁，请 {wait_g} 秒后再试", "retry_after": wait_g},
                    None,
                )
            rec = self._login_failures.get(key)
            if rec and float(rec.get("locked_until", 0.0)) > now_ts:
                wait_s = max(1, int(math.ceil(float(rec["locked_until"]) - now_ts)))
                return (
                    False,
                    int(HTTPStatus.TOO_MANY_REQUESTS),
                    {"ok": False, "error": f"密码连续错误次数过多，请 {wait_s} 秒后再试", "retry_after": wait_s},
                    None,
                )

        # 在锁外执行 PBKDF2 校验，并限制并发槽位与输入长度防止 CPU DoS
        if len(pw_str) > REMOTE_MAX_PASSWORD_LEN:
            matched = False
        else:
            if not self._pbkdf2_sem.acquire(timeout=3.0):
                return (
                    False,
                    int(HTTPStatus.TOO_MANY_REQUESTS),
                    {"ok": False, "error": "认证服务繁忙，请稍后再试", "retry_after": 3},
                    None,
                )
            try:
                matched = verify_remote_password(pw_str, p_salt, p_hash)
            finally:
                self._pbkdf2_sem.release()

        with self._lock:
            if not self._config.get("enabled"):
                return False, int(HTTPStatus.FORBIDDEN), {"ok": False, "error": "电脑端当前未开启远程访问"}, None
            # 防止验密期间密码已被本机修改
            if matched and (
                str(self._config.get("password_hash") or "") == p_hash
                and str(self._config.get("password_salt") or "") == p_salt
            ):
                self._login_failures.pop(key, None)
                self._global_fail_count = 0
                token = self.sign_session_cookie()
                return True, int(HTTPStatus.OK), {"ok": True, "message": "登录成功"}, token

            # 密码错误：清理过期项后累计单 IP 与全局失败次数
            self._prune_login_failures_locked(now_ts)
            rec_cur = self._login_failures.get(key)
            prev_count = int(rec_cur.get("count", 0)) if rec_cur else 0
            new_count = prev_count + 1
            self._global_fail_count += 1
            if self._global_fail_count >= REMOTE_GLOBAL_FAILURE_THRESHOLD:
                self._global_fail_count = 0
                self._global_locked_until = now_ts + REMOTE_GLOBAL_LOCK_SECONDS
            if new_count >= REMOTE_LOGIN_MAX_FAILURES:
                self._login_failures[key] = {
                    "count": 0,
                    "locked_until": now_ts + REMOTE_LOGIN_LOCK_SECONDS,
                    "last_seen": now_ts,
                }
                lock_s = int(REMOTE_LOGIN_LOCK_SECONDS)
                return (
                    False,
                    int(HTTPStatus.TOO_MANY_REQUESTS),
                    {"ok": False, "error": f"密码连续输错 {REMOTE_LOGIN_MAX_FAILURES} 次，已锁定 {lock_s} 秒", "retry_after": lock_s},
                    None,
                )
            self._login_failures[key] = {"count": new_count, "locked_until": 0.0, "last_seen": now_ts}
            left = REMOTE_LOGIN_MAX_FAILURES - new_count
            return (
                False,
                int(HTTPStatus.UNAUTHORIZED),
                {"ok": False, "error": f"密码错误，还可尝试 {left} 次", "attempts_left": left},
                None,
            )

    def startup_restore(self) -> None:
        """服务启动时若持久化配置为已开启远程且已设密码，则自动恢复穿透进程。"""
        with self._lock:
            should_start = bool(self._config.get("enabled")) and self.has_password()
        if should_start:
            self.start_tunnel()

    def start_tunnel(self) -> dict[str, Any]:
        """按当前配置静默拉起 ngrok 或 Cloudflare Tunnel（先在锁外回收旧托管进程，再锁内复核 enabled 防冲突与 TOCTOU）。"""
        old_proc: subprocess.Popen[str] | None = None
        old_kind = ""
        with self._lock:
            old_proc, old_kind = self._detach_tunnel_locked()
        if old_proc is not None:
            _kill_process_tree_silent(old_proc)
            wt.log(f"[远程监控] 已停止旧的 {old_kind or 'tunnel'} 穿透进程")

        with self._lock:
            if not self._config.get("enabled"):
                return self.get_status_snapshot(is_remote=False)
            mode = str(self._config.get("tunnel_mode") or "quick")
            custom_url = str(self._config.get("custom_public_url") or "").strip()
            self._tunnel_error = ""
            self._tunnel_public_url = ""
            self._tunnel_started_at = wt.now_str()
            self._updated_at = wt.now_str()

            if mode == "external":
                self._tunnel_phase = "external"
                self._tunnel_public_url = custom_url
                snap = self.get_status_snapshot(is_remote=False)
                threading.Thread(target=self._notify_change, daemon=True).start()
                return snap

            popen_env: dict[str, str] | None = None
            tunnel_kind = "cloudflared"
            if mode == "ngrok":
                tunnel_kind = "ngrok"
                ngrok_bin = find_ngrok_executable(self.script_dir)
                if not ngrok_bin:
                    self._tunnel_phase = "error"
                    self._tunnel_error = "未检测到 ngrok，请先执行 winget install Ngrok.Ngrok 或将 ngrok.exe 放入 tools/ 目录"
                    snap = self.get_status_snapshot(is_remote=False)
                    threading.Thread(target=self._notify_change, daemon=True).start()
                    return snap
                raw_domain = str(self._config.get("ngrok_domain") or "").strip()
                try:
                    ngrok_host, ngrok_url = normalize_ngrok_domain(raw_domain)
                except ValueError as exc:
                    self._tunnel_phase = "error"
                    self._tunnel_error = str(exc)
                    snap = self.get_status_snapshot(is_remote=False)
                    threading.Thread(target=self._notify_change, daemon=True).start()
                    return snap
                if not ngrok_host:
                    self._tunnel_phase = "error"
                    self._tunnel_error = "ngrok 固定域名模式需要先填写您的固定域名（如 https://your-name.ngrok-free.dev）"
                    snap = self.get_status_snapshot(is_remote=False)
                    threading.Thread(target=self._notify_change, daemon=True).start()
                    return snap
                cmd = [
                    ngrok_bin,
                    "http",
                    str(self.port),
                    "--url",
                    ngrok_host,
                    "--log",
                    "stdout",
                    "--log-format",
                    "logfmt",
                ]
                self._tunnel_public_url = ngrok_url
            else:
                cf_bin = find_cloudflared_executable(self.script_dir)
                if not cf_bin:
                    self._tunnel_phase = "error"
                    self._tunnel_error = "未检测到 cloudflared，请先执行 winget install Cloudflare.cloudflared 或将其放入 tools/cloudflared.exe"
                    snap = self.get_status_snapshot(is_remote=False)
                    threading.Thread(target=self._notify_change, daemon=True).start()
                    return snap

                if mode == "token":
                    token = str(self._config.get("named_tunnel_token") or "").strip()
                    if not token:
                        self._tunnel_phase = "error"
                        self._tunnel_error = "固定域名模式需要先填写 Cloudflare Tunnel Token"
                        snap = self.get_status_snapshot(is_remote=False)
                        threading.Thread(target=self._notify_change, daemon=True).start()
                        return snap
                    # 通过环境变量 TUNNEL_TOKEN 传参，避免命令行在任务管理器/进程列表暴露明文 Token
                    popen_env = os.environ.copy()
                    popen_env["TUNNEL_TOKEN"] = token
                    cmd = [cf_bin, "tunnel", "run", "--no-autoupdate"]
                    if custom_url:
                        self._tunnel_public_url = custom_url
                else:
                    cmd = [cf_bin, "tunnel", "--url", f"http://{BIND_HOST}:{self.port}", "--no-autoupdate"]

            popen_extra = dict(wt._hidden_subprocess_kwargs())
            if os.name != "nt":
                popen_extra["start_new_session"] = True
            try:
                proc = subprocess.Popen(
                    cmd,
                    shell=False,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    env=popen_env,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    bufsize=1,
                    **popen_extra,
                )
            except OSError as exc:
                self._tunnel_phase = "error"
                self._tunnel_error = f"启动 {tunnel_kind} 失败：{exc}"
                snap = self.get_status_snapshot(is_remote=False)
                threading.Thread(target=self._notify_change, daemon=True).start()
                return snap

            self._tunnel_gen += 1
            gen = self._tunnel_gen
            self._tunnel_proc = proc
            self._tunnel_kind = tunnel_kind
            self._tunnel_phase = "starting"
            wt.log(f"[远程监控] 已静默启动 {tunnel_kind} 穿透（模式={mode}，PID={proc.pid}）")
            threading.Thread(
                target=self._watch_tunnel_output,
                args=(proc, gen, mode, tunnel_kind),
                daemon=True,
                name=f"{tunnel_kind}-watch-{gen}",
            ).start()
            snap = self.get_status_snapshot(is_remote=False)
            threading.Thread(target=self._notify_change, daemon=True).start()
            return snap

    def _watch_tunnel_output(self, proc: subprocess.Popen[str], gen: int, mode: str, tunnel_kind: str = "cloudflared") -> None:
        recent_lines: list[str] = []
        stream = proc.stdout
        try:
            if stream is not None:
                try:
                    for raw_line in stream:
                        line = raw_line.strip()
                        if not line:
                            continue
                        recent_lines.append(line)
                        if len(recent_lines) > 16:
                            recent_lines.pop(0)
                        changed = False
                        with self._lock:
                            if gen != self._tunnel_gen:
                                return
                            if mode == "quick":
                                url = extract_trycloudflare_url(line)
                                if url and url != self._tunnel_public_url:
                                    self._tunnel_public_url = url
                                    self._tunnel_phase = "running"
                                    self._tunnel_error = ""
                                    self._updated_at = wt.now_str()
                                    changed = True
                                    wt.log(f"[远程监控] Cloudflare 临时公网地址已就绪：{url}")
                            elif mode == "token":
                                low = line.lower()
                                if "registered tunnel connection" in low or ("connection" in low and "registered" in low):
                                    if self._tunnel_phase != "running":
                                        self._tunnel_phase = "running"
                                        self._tunnel_error = ""
                                        self._updated_at = wt.now_str()
                                        changed = True
                                        wt.log("[远程监控] Cloudflare 固定域名 Tunnel 已建立连接")
                            elif mode == "ngrok":
                                low = line.lower()
                                m_url = _NGROK_LOG_URL_RE.search(line)
                                if m_url or "started tunnel" in low or "client session established" in low:
                                    if m_url:
                                        self._tunnel_public_url = m_url.group(1)
                                    if self._tunnel_phase != "running":
                                        self._tunnel_phase = "running"
                                        self._tunnel_error = ""
                                        self._updated_at = wt.now_str()
                                        changed = True
                                        wt.log(f"[远程监控] ngrok 固定域名穿透已就绪：{self._tunnel_public_url}")
                        if changed:
                            self._notify_change()
                except Exception:
                    pass
            rc = None
            try:
                rc = proc.wait(timeout=2.0)
            except Exception:
                pass
            changed_exit = False
            with self._lock:
                if gen == self._tunnel_gen:
                    self._tunnel_proc = None
                    self._tunnel_kind = ""
                    if self._config.get("enabled"):
                        self._tunnel_phase = "error"
                        tail = ""
                        for item in reversed(recent_lines):
                            if any(k in item.lower() for k in ("err_ngrok", "lvl=eror", "lvl=crit", "err=", "error", "fail", "invalid", "unauthorized", "unable", "timeout")):
                                tail = item
                                break
                        if not tail and recent_lines:
                            tail = recent_lines[-1]
                        tok = str(self._config.get("named_tunnel_token") or "").strip()
                        if tok and tok in tail:
                            tail = tail.replace(tok, "***")
                        tail = wt.sanitize_github_text(tail)
                        self._tunnel_error = f"{tunnel_kind} 已退出（exit={rc}）{('：' + tail[:180]) if tail else ''}"
                        self._updated_at = wt.now_str()
                        changed_exit = True
                        wt.log(f"[远程监控] {self._tunnel_error}")
            if changed_exit:
                self._notify_change()
        finally:
            try:
                if stream is not None:
                    stream.close()
            except Exception:
                pass
            try:
                if proc.poll() is not None:
                    proc.wait(timeout=1.0)
            except Exception:
                pass

    def _detach_tunnel_locked(self) -> tuple[subprocess.Popen[str] | None, str]:
        self._tunnel_gen += 1
        proc = self._tunnel_proc
        kind = self._tunnel_kind
        self._tunnel_proc = None
        self._tunnel_kind = ""
        self._tunnel_phase = "stopped"
        self._tunnel_public_url = ""
        self._tunnel_error = ""
        self._updated_at = wt.now_str()
        return proc, kind

    def stop_tunnel(self) -> None:
        with self._lock:
            proc, kind = self._detach_tunnel_locked()
        if proc is not None:
            _kill_process_tree_silent(proc)
            wt.log(f"[远程监控] 已停止 {kind or 'tunnel'} 穿透进程")
        self._notify_change()

    def shutdown(self) -> None:
        """彻底退出控制台时在锁外回收托管穿透（ngrok / cloudflared）子进程树。"""
        with self._lock:
            proc, kind = self._detach_tunnel_locked()
        if proc is not None:
            _kill_process_tree_silent(proc)
            wt.log(f"[远程监控] 已停止 {kind or 'tunnel'} 穿透进程")

    def update_config(self, patch: dict[str, Any]) -> dict[str, Any]:
        """本机直连更新远程配置、密码与穿透开关，返回最新状态（首次自动生成密码时附 generated_password）。"""
        if not isinstance(patch, dict):
            raise ValueError("配置参数必须为 JSON 对象")

        generated_password: str | None = None
        need_start = False
        need_stop = False

        with self._lock:
            old_enabled = bool(self._config.get("enabled"))
            old_mode = str(self._config.get("tunnel_mode") or "quick")
            old_ngrok_domain = str(self._config.get("ngrok_domain") or "")
            old_token = str(self._config.get("named_tunnel_token") or "")
            old_custom_url = str(self._config.get("custom_public_url") or "")

            if "tunnel_mode" in patch:
                mode = str(patch.get("tunnel_mode") or "").strip().lower()
                if mode not in self.VALID_MODES:
                    raise ValueError(f"不支持的穿透模式: {mode}")
                self._config["tunnel_mode"] = mode

            if "ngrok_domain" in patch:
                raw_ng = str(patch.get("ngrok_domain") or "").strip()
                if raw_ng:
                    _, norm_ng_url = normalize_ngrok_domain(raw_ng)
                    self._config["ngrok_domain"] = norm_ng_url
                else:
                    self._config["ngrok_domain"] = ""

            if "custom_public_url" in patch:
                curl = str(patch.get("custom_public_url") or "").strip()
                if curl and not (curl.startswith("https://") or curl.startswith("http://")):
                    raise ValueError("自定义公网地址需以 https:// 或 http:// 开头")
                self._config["custom_public_url"] = curl.rstrip("/")

            if patch.get("clear_token"):
                self._config["named_tunnel_token"] = ""
            elif "named_tunnel_token" in patch:
                new_tok = str(patch.get("named_tunnel_token") or "").strip()
                if new_tok:
                    self._config["named_tunnel_token"] = new_tok

            password_updated = False
            if patch.get("regenerate_password"):
                generated_password = generate_remote_password(12)
                p_hash, p_salt = hash_remote_password(generated_password)
                self._config["password_hash"] = p_hash
                self._config["password_salt"] = p_salt
                self._config["cookie_secret"] = secrets.token_hex(32)
                self._login_failures.clear()
                password_updated = True
            elif "password" in patch:
                raw_pw = str(patch.get("password") or "").strip()
                if raw_pw:
                    if len(raw_pw) < 4 or len(raw_pw) > 128:
                        raise ValueError("远程密码长度需在 4~128 位之间")
                    p_hash, p_salt = hash_remote_password(raw_pw)
                    self._config["password_hash"] = p_hash
                    self._config["password_salt"] = p_salt
                    self._config["cookie_secret"] = secrets.token_hex(32)
                    self._login_failures.clear()
                    password_updated = True

            if "enabled" in patch:
                self._config["enabled"] = bool(patch.get("enabled"))

            new_enabled = bool(self._config.get("enabled"))
            new_mode = str(self._config.get("tunnel_mode") or "quick")
            new_ngrok_domain = str(self._config.get("ngrok_domain") or "")
            new_token = str(self._config.get("named_tunnel_token") or "")
            new_custom_url = str(self._config.get("custom_public_url") or "")

            # 首次开启远程若尚未设置密码，自动生成高强度随机口令并一次性展示给本机用户
            if new_enabled and not (self._config.get("password_hash") and self._config.get("password_salt")):
                generated_password = generate_remote_password(12)
                p_hash, p_salt = hash_remote_password(generated_password)
                self._config["password_hash"] = p_hash
                self._config["password_salt"] = p_salt
                self._config["cookie_secret"] = secrets.token_hex(32)
                password_updated = True

            self._save_config_locked()
            self._updated_at = wt.now_str()

            restart_req = bool(patch.get("restart_tunnel"))
            if not new_enabled:
                need_stop = True
            else:
                proc_alive = self._tunnel_proc is not None and self._tunnel_proc.poll() is None
                if (
                    not old_enabled
                    or new_mode != old_mode
                    or new_token != old_token
                    or (new_mode == "ngrok" and new_ngrok_domain != old_ngrok_domain)
                    or restart_req
                    or (new_mode in ("ngrok", "quick", "token") and not proc_alive)
                    or (new_mode == "external" and self._tunnel_phase != "external")
                ):
                    need_start = True
                elif new_custom_url != old_custom_url and new_mode in ("token", "external"):
                    self._tunnel_public_url = new_custom_url

        if need_stop:
            self.stop_tunnel()
        elif need_start:
            self.start_tunnel()
        else:
            self._notify_change()

        snap = self.get_status_snapshot(is_remote=False)
        res: dict[str, Any] = {
            "ok": True,
            "remote": snap,
            "password_updated": password_updated,
        }
        if generated_password is not None:
            res["generated_password"] = generated_password
        return res

    def get_status_snapshot(self, *, is_remote: bool = False) -> dict[str, Any]:
        cf_bin = find_cloudflared_executable(self.script_dir)
        ngrok_bin = find_ngrok_executable(self.script_dir)
        with self._lock:
            proc = self._tunnel_proc
            running = proc is not None and proc.poll() is None
            mode = str(self._config.get("tunnel_mode") or "quick")
            ngrok_domain = str(self._config.get("ngrok_domain") or "")
            custom_url = str(self._config.get("custom_public_url") or "")
            fallback_url = ""
            if self._config.get("enabled"):
                if mode == "ngrok":
                    fallback_url = ngrok_domain
                elif mode in ("token", "external"):
                    fallback_url = custom_url
            pub_url = self._tunnel_public_url or fallback_url
            snap: dict[str, Any] = {
                "enabled": bool(self._config.get("enabled")),
                "has_password": bool(self._config.get("password_hash") and self._config.get("password_salt")),
                "tunnel_mode": mode,
                "ngrok_domain": ngrok_domain,
                "has_token": bool(self._config.get("named_tunnel_token")),
                "custom_public_url": custom_url,
                "cloudflared_installed": bool(cf_bin),
                "install_command": "winget install Cloudflare.cloudflared",
                "ngrok_installed": bool(ngrok_bin),
                "ngrok_install_command": "winget install Ngrok.Ngrok",
                "tunnel_running": bool(running) or (bool(self._config.get("enabled")) and mode == "external"),
                "tunnel_phase": self._tunnel_phase if self._config.get("enabled") else "stopped",
                "public_url": pub_url if self._config.get("enabled") else "",
                "tunnel_error": self._tunnel_error if self._config.get("enabled") else "",
                "tunnel_started_at": self._tunnel_started_at if self._config.get("enabled") else "",
                "updated_at": self._updated_at,
            }
            if not is_remote:
                snap["cloudflared_path"] = cf_bin or ""
                snap["ngrok_path"] = ngrok_bin or ""
                snap["tunnel_pid"] = int(proc.pid) if running and proc is not None else None
            return snap


def build_remote_login_html(remote_status: dict[str, Any], theme_state: dict[str, Any]) -> str:
    """生成简洁优雅、适配 iPhone 竖屏与深浅主题的远程手机登录页。"""
    enabled = bool(remote_status.get("enabled"))
    theme = str(theme_state.get("theme") or "light")
    caption = str(theme_state.get("caption_color") or THEME_LIGHT_COLOR)
    status_style = "black-translucent" if theme == "dark" else "default"
    if not enabled:
        body_inner = """
        <div class="alert-box">
          <div class="alert-title">电脑端当前未开启远程访问</div>
          <p class="alert-desc">请在电脑端的 Goldbach Watch Console 顶部点击「远程监控」开启开关并设置访问密码后再刷新此页面。</p>
        </div>
        <button class="btn-primary" type="button" onclick="location.reload()">刷新状态</button>
        """
    else:
        body_inner = """
        <form id="loginForm" autocomplete="on">
          <label class="field-label" for="pwInput">远程访问密码</label>
          <div class="pw-wrap">
            <input id="pwInput" class="pw-input" type="password" inputmode="text" autocomplete="current-password" placeholder="请输入电脑端设置的远程密码" required autofocus />
            <button id="btnEye" class="btn-eye" type="button" aria-label="显示或隐藏密码">显示</button>
          </div>
          <div id="errBox" class="err-box" role="alert"></div>
          <button id="btnSubmit" class="btn-primary" type="submit">登录监控控制台</button>
        </form>
        <div class="sec-note">已启用 PBKDF2 密码锁与防爆破保护（连续输错 5 次锁定 60 秒）· 远程端仅限日常监控与操作，禁止关闭电脑后台。</div>
        """

    return f"""<!doctype html>
<html lang="zh-CN" data-theme="{theme}">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover" />
  <meta name="color-scheme" content="light dark" />
  <meta name="theme-color" content="{caption}" />
  <meta name="apple-mobile-web-app-capable" content="yes" />
  <meta name="mobile-web-app-capable" content="yes" />
  <meta name="apple-mobile-web-app-status-bar-style" content="{status_style}" />
  <link rel="manifest" href="/manifest.webmanifest" />
  <link rel="icon" type="image/svg+xml" href="/favicon.svg?v=2" />
  <link rel="icon" type="image/x-icon" href="/favicon.ico?v=2" />
  <link rel="apple-touch-icon" sizes="180x180" href="/apple-touch-icon.png?v=2" />
  <title>远程登录 · Goldbach Watch Console</title>
  <style>
    :root {{
      --bg: #F6F7FB; --card: #FFFFFF; --border: #E6E9F2; --text: #111827;
      --muted: #6B7280; --accent: #4F46E5; --accent-2: #6366F1;
      --rose: #E11D48; --rose-soft: #FFF1F2; --rose-border: #FECDD3;
      --input-bg: #F8FAFD; --shadow: 0 20px 44px -18px rgba(15, 23, 42, 0.16);
    }}
    [data-theme="dark"] {{
      --bg: #0F1219; --card: #171C27; --border: #262E3F; --text: #EDF2FA;
      --muted: #94A3B8; --accent: #818CF8; --accent-2: #6366F1;
      --rose: #FB7185; --rose-soft: rgba(244, 63, 94, 0.14); --rose-border: rgba(251, 113, 133, 0.34);
      --input-bg: #121722; --shadow: 0 24px 56px -18px rgba(0, 0, 0, 0.65);
    }}
    * {{ box-sizing: border-box; }}
    html, body {{
      margin: 0; padding: 0; min-height: 100dvh; background: var(--bg); color: var(--text);
      font-family: system-ui, -apple-system, BlinkMacSystemFont, "PingFang SC", "Microsoft YaHei", sans-serif;
      display: flex; align-items: center; justify-content: center;
      padding: calc(18px + env(safe-area-inset-top)) 16px calc(24px + env(safe-area-inset-bottom));
    }}
    .card {{
      width: 100%; max-width: 400px; background: var(--card); border: 1px solid var(--border);
      border-radius: 18px; padding: 26px 22px 22px; box-shadow: var(--shadow);
    }}
    .brand {{ display: flex; align-items: center; gap: 12px; margin-bottom: 20px; }}
    .logo {{
      width: 42px; height: 42px; border-radius: 12px; flex-shrink: 0;
      background: linear-gradient(135deg, #4F46E5, #6366F1); color: #fff;
      display: grid; place-items: center; box-shadow: 0 8px 18px -6px rgba(79, 70, 229, 0.5);
    }}
    .title {{ font-size: 17px; font-weight: 700; letter-spacing: -0.015em; }}
    .sub {{ font-size: 12.5px; color: var(--muted); margin-top: 2px; }}
    .field-label {{ display: block; font-size: 13px; font-weight: 600; margin-bottom: 8px; }}
    .pw-wrap {{ display: flex; gap: 8px; align-items: stretch; }}
    .pw-input {{
      flex: 1; min-width: 0; height: 44px; padding: 0 13px; border-radius: 11px;
      border: 1px solid var(--border); background: var(--input-bg); color: var(--text);
      font-size: 16px; outline: none; transition: border-color 0.15s ease;
    }}
    .pw-input:focus {{ border-color: var(--accent); }}
    .btn-eye {{
      padding: 0 13px; border-radius: 11px; border: 1px solid var(--border);
      background: var(--input-bg); color: var(--muted); font-size: 13px; font-weight: 600;
      cursor: pointer; white-space: nowrap;
    }}
    .err-box {{
      display: none; margin-top: 12px; padding: 10px 12px; border-radius: 10px;
      background: var(--rose-soft); border: 1px solid var(--rose-border);
      color: var(--rose); font-size: 13px; line-height: 1.45;
    }}
    .err-box.show {{ display: block; }}
    .btn-primary {{
      margin-top: 16px; width: 100%; height: 46px; border: none; border-radius: 12px;
      background: linear-gradient(135deg, #4F46E5, #6366F1); color: #fff;
      font-size: 15px; font-weight: 650; cursor: pointer;
      box-shadow: 0 8px 20px -8px rgba(79, 70, 229, 0.55);
    }}
    .btn-primary:disabled {{ opacity: 0.6; cursor: not-allowed; }}
    .sec-note {{
      margin-top: 16px; font-size: 11.5px; color: var(--muted); line-height: 1.55;
      border-top: 1px solid var(--border); padding-top: 12px;
    }}
    .alert-box {{
      padding: 14px; border-radius: 12px; background: var(--input-bg);
      border: 1px solid var(--border);
    }}
    .alert-title {{ font-weight: 700; font-size: 14.5px; margin-bottom: 6px; }}
    .alert-desc {{ margin: 0; font-size: 13px; color: var(--muted); line-height: 1.55; }}
  </style>
</head>
<body>
  <main class="card">
    <div class="brand">
      <div class="logo" aria-hidden="true">
        <svg width="22" height="22" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round">
          <path d="M12 2L2 7l10 5 10-5-10-5z"></path>
          <path d="M2 17l10 5 10-5"></path>
          <path d="M2 12l10 5 10-5"></path>
        </svg>
      </div>
      <div>
        <div class="title">Goldbach Watch Console</div>
        <div class="sub">远程手机监控 · v{APP_VERSION}</div>
      </div>
    </div>
    {body_inner}
  </main>
  <script>
    (function() {{
      try {{
        var saved = localStorage.getItem("goldbach_console_theme_v2");
        if (saved === "dark" || saved === "light") {{
          document.documentElement.setAttribute("data-theme", saved);
        }}
      }} catch (e) {{}}
      var form = document.getElementById("loginForm");
      if (!form) return;
      var pw = document.getElementById("pwInput");
      var eye = document.getElementById("btnEye");
      var err = document.getElementById("errBox");
      var btn = document.getElementById("btnSubmit");
      var lockTimer = null;
      eye.addEventListener("click", function() {{
        var show = pw.type === "password";
        pw.type = show ? "text" : "password";
        eye.textContent = show ? "隐藏" : "显示";
      }});
      function showErr(msg) {{
        err.textContent = msg;
        err.classList.add("show");
      }}
      function startLockCountdown(secs) {{
        if (lockTimer) clearInterval(lockTimer);
        var left = Math.max(1, parseInt(secs, 10) || 60);
        btn.disabled = true;
        showErr("密码连续错误次数过多，请 " + left + " 秒后再试");
        lockTimer = setInterval(function() {{
          left -= 1;
          if (left <= 0) {{
            clearInterval(lockTimer);
            lockTimer = null;
            btn.disabled = false;
            err.classList.remove("show");
          }} else {{
            showErr("密码连续错误次数过多，请 " + left + " 秒后再试");
          }}
        }}, 1000);
      }}
      form.addEventListener("submit", async function(e) {{
        e.preventDefault();
        var val = (pw.value || "").trim();
        if (!val) {{ showErr("请输入远程访问密码"); return; }}
        btn.disabled = true;
        err.classList.remove("show");
        try {{
          var resp = await fetch("/api/remote/login", {{
            method: "POST",
            cache: "no-store",
            credentials: "same-origin",
            headers: {{ "Content-Type": "application/json", "Accept": "application/json" }},
            body: JSON.stringify({{ password: val }})
          }});
          var data = await resp.json().catch(function() {{ return {{}}; }});
          if (resp.ok && data.ok) {{
            location.replace("/");
            return;
          }}
          if (resp.status === 429 && data.retry_after) {{
            startLockCountdown(data.retry_after);
            return;
          }}
          showErr(data.error || ("登录失败（HTTP " + resp.status + "）"));
          btn.disabled = false;
          pw.focus();
          pw.select();
        }} catch (ex) {{
          showErr("网络连接异常，请稍后重试");
          btn.disabled = false;
        }}
      }});
    }})();
  </script>
</body>
</html>"""


class ConsoleHTTPServer(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = (os.name != "nt")

    def __init__(
        self,
        server_address: tuple[str, int],
        handler_cls: type[BaseHTTPRequestHandler],
        engine: wt.MonitorEngine,
        port: int,
        *,
        window_mode: str = "browser",
        on_shutdown_callback: Callable[[], None] | None = None,
        remote_manager: RemoteAccessManager | None = None,
    ) -> None:
        super().__init__(server_address, handler_cls)
        self.engine = engine
        self.port = port
        self.window_mode = window_mode
        self.on_shutdown_callback = on_shutdown_callback
        self.remote_manager = remote_manager or RemoteAccessManager(
            port=port,
            on_change=lambda snap: engine.events.publish("remote", snap),
        )
        self._sse_sem = threading.BoundedSemaphore(MAX_CONCURRENT_SSE)
        self.started_at = wt.now_str()
        self.shutdown_event = threading.Event()
        self._shutdown_lock = threading.Lock()
        self._shutdown_started = False
        self._shutdown_done_event = threading.Event()
        self._engine_shutdown_lock = threading.Lock()
        self._engine_shutdown_done = False

    def handle_error(self, request: Any, client_address: Any) -> None:
        exc = sys.exc_info()[1]
        if isinstance(exc, (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, TimeoutError)):
            return
        _log_startup_error(f"HTTP 请求未捕获异常 ({client_address}):\n{traceback.format_exc()}")

    def shutdown_engine_once(self) -> None:
        with self._engine_shutdown_lock:
            if self._engine_shutdown_done:
                return
            self._engine_shutdown_done = True
        try:
            self.remote_manager.shutdown()
        except Exception:
            pass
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
                # 先极短让 HTTP 200 响应发出，随后立即销毁窗口、回收穿透进程并释放监听端口
                if close_window:
                    time.sleep(0.08)
                try:
                    self.remote_manager.shutdown()
                except Exception:
                    pass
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

    def setup(self) -> None:
        super().setup()
        try:
            self.request.settimeout(HTTP_SOCKET_TIMEOUT_SECONDS)
        except Exception:
            pass

    def log_message(self, format: str, *args: Any) -> None:
        # 静音标准 HTTP 访问日志，避免 pythonw.exe 无 stderr 时抛错或刷屏
        return

    def _get_access_info(self) -> dict[str, Any]:
        client_ip = self.client_address[0] if self.client_address else ""
        t_mode = self.server.remote_manager.get_tunnel_mode()
        return classify_request_access(client_ip, self.headers, self.server.port, tunnel_mode=t_mode)

    def _check_csrf_origin(self, access: dict[str, Any]) -> str | None:
        """拦截跨站简单 POST（含本地恶意网页 CSRF）：校验 Sec-Fetch-Site 与 Origin 同源性（兼容反代 X-Forwarded-Host 与默认端口归一化）。"""
        sfs = _get_header_ci(self.headers, "Sec-Fetch-Site").lower()
        if sfs == "cross-site":
            return "安全策略：已拦截跨站写请求（Sec-Fetch-Site: cross-site）"
        origin = _get_header_ci(self.headers, "Origin")
        if origin:
            if origin.lower() == "null":
                return "安全策略：已拦截匿名 Origin 写请求"
            try:
                parsed_origin = urlparse(origin)
                origin_scheme = (parsed_origin.scheme or "").strip().lower()
                origin_default_port = 443 if origin_scheme == "https" else (80 if origin_scheme == "http" else None)
                origin_host = _normalize_host_port(parsed_origin.netloc or "", default_port=origin_default_port)
            except Exception:
                origin_host = ""
            req_host_raw = str(access.get("host") or "").strip().lower()
            if not access.get("is_remote"):
                allowed = {f"127.0.0.1:{self.server.port}", f"localhost:{self.server.port}", f"[::1]:{self.server.port}"}
                if origin_host not in allowed:
                    return "安全策略：已拦截非本机同源的跨站写请求"
            else:
                req_default_port = 443 if access.get("is_https") else 80
                allowed_remote_hosts: set[str] = set()
                for fh in (access.get("forwarded_hosts") or []):
                    norm_fh = _normalize_host_port(fh, default_port=req_default_port)
                    if norm_fh:
                        allowed_remote_hosts.add(norm_fh)
                if req_host_raw:
                    norm_req = _normalize_host_port(req_host_raw, default_port=req_default_port)
                    local_loopbacks = {
                        f"127.0.0.1:{self.server.port}",
                        f"localhost:{self.server.port}",
                        f"[::1]:{self.server.port}",
                        "127.0.0.1",
                        "localhost",
                        "[::1]",
                    }
                    # 当存在外网 X-Forwarded-Host 时，忽略反代重写后的本机回环 Host；否则保留 Host 作为校验基准
                    if norm_req and (not allowed_remote_hosts or norm_req not in local_loopbacks):
                        allowed_remote_hosts.add(norm_req)
                if not origin_host:
                    return "安全策略：已拦截格式无效的 Origin 写请求"
                if allowed_remote_hosts and origin_host not in allowed_remote_hosts:
                    return "安全策略：已拦截与当前域名不同源的写请求"
        return None

    def _is_remote_authenticated(self) -> bool:
        cookie_hdr = self.headers.get("Cookie") or ""
        token = self.server.remote_manager.extract_cookie_token(cookie_hdr)
        return self.server.remote_manager.verify_session_cookie(token)

    def _send_bytes(
        self,
        status: int,
        content_type: str,
        body: bytes,
        *,
        cache_control: str = "no-store",
        extra_headers: list[tuple[str, str]] | None = None,
    ) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        if cache_control == "no-store":
            self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
            self.send_header("Pragma", "no-cache")
            self.send_header("Expires", "0")
        else:
            self.send_header("Cache-Control", cache_control)
        if extra_headers:
            for k, v in extra_headers:
                self.send_header(k, v)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def _send_json(
        self,
        status: int,
        payload: dict[str, Any],
        *,
        extra_headers: list[tuple[str, str]] | None = None,
    ) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self._send_bytes(status, "application/json; charset=utf-8", body, extra_headers=extra_headers)

    def _read_json_body(self) -> dict[str, Any]:
        self._body_consumed = True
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
        ctype = _get_header_ci(self.headers, "Content-Type").lower()
        media_type = ctype.split(";", 1)[0].strip() if ctype else ""
        if media_type and media_type != "application/json":
            raise ValueError("Content-Type 必须为 application/json")
        raw = self.rfile.read(length)
        if not raw or not raw.strip():
            return {}
        try:
            data = json.loads(raw.decode("utf-8"))
        except ValueError as exc:
            raise ValueError(f"JSON 解析失败: {exc}") from exc
        if not isinstance(data, dict):
            raise ValueError("请求体必须为 JSON 对象")
        return data

    def _drain_unread_post_body(self) -> None:
        """在无参 POST 路由结束后安全排空未消费的请求体（如 `{}`），防止污染 HTTP/1.1 Keep-Alive 复用连接。"""
        if getattr(self, "_body_consumed", False):
            return
        self._body_consumed = True
        raw_len = self.headers.get("Content-Length")
        if not raw_len:
            return
        try:
            length = int(raw_len)
        except ValueError:
            self.close_connection = True
            return
        if length <= 0:
            return
        if length > MAX_JSON_BODY_BYTES:
            self.close_connection = True
            return
        try:
            remaining = length
            while remaining > 0:
                chunk = self.rfile.read(min(remaining, 65536))
                if not chunk:
                    self.close_connection = True
                    break
                remaining -= len(chunk)
        except Exception:
            self.close_connection = True

    def _handle_sse(self, *, is_remote: bool = False, session_token: str = "") -> None:
        if not self.server._sse_sem.acquire(blocking=False):
            self._send_json(HTTPStatus.SERVICE_UNAVAILABLE, {"ok": False, "error": "实时推送连接数已达上限"})
            return
        sub_id = -1
        try:
            try:
                self.request.settimeout(HTTP_SOCKET_TIMEOUT_SECONDS)
            except Exception:
                pass
            self.close_connection = True
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-cache, no-store, must-revalidate")
            self.send_header("Pragma", "no-cache")
            self.send_header("Connection", "close")
            self.send_header("X-Accel-Buffering", "no")
            self.end_headers()

            sub_id, q = self.server.engine.events.subscribe(maxsize=250)
            snap = self.server.engine.get_state_snapshot()
            snap["is_remote"] = bool(is_remote)
            snap["remote"] = self.server.remote_manager.get_status_snapshot(is_remote=is_remote)
            init_payload = json.dumps(snap, ensure_ascii=False)
            self.wfile.write(f"event: state\ndata: {init_payload}\n\n".encode("utf-8"))
            self.wfile.flush()

            last_tx = time.monotonic()
            while not self.server.shutdown_event.is_set():
                if is_remote and not self.server.remote_manager.verify_session_cookie(session_token):
                    break
                try:
                    ev_type, ev_data = q.get(timeout=2.0)
                    if self.server.shutdown_event.is_set():
                        break
                    if is_remote and not self.server.remote_manager.verify_session_cookie(session_token):
                        break
                    if ev_type == "remote" and is_remote and isinstance(ev_data, dict):
                        ev_data = self.server.remote_manager.get_status_snapshot(is_remote=True)
                    encoded = json.dumps(ev_data, ensure_ascii=False)
                    chunk = f"event: {ev_type}\ndata: {encoded}\n\n".encode("utf-8")
                    self.wfile.write(chunk)
                    self.wfile.flush()
                    last_tx = time.monotonic()
                except queue.Empty:
                    now_m = time.monotonic()
                    if (now_m - last_tx) >= SSE_HEARTBEAT_SECONDS:
                        # 同步发送注释保活与具名轻量 ping 事件，便于代理保活与手机端检测连接假活
                        self.wfile.write(b": keepalive\nevent: ping\ndata: {}\n\n")
                        self.wfile.flush()
                        last_tx = now_m
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, TimeoutError, OSError):
            pass
        finally:
            if sub_id != -1:
                self.server.engine.events.unsubscribe(sub_id)
            self.server._sse_sem.release()

    def do_GET(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        path = parsed.path
        qs = parse_qs(parsed.query)
        access = self._get_access_info()
        is_remote = bool(access["is_remote"])

        # 静态图标与 Manifest 始终放行，保证远程登录页与 iPhone 添加主屏幕图标正常显示
        if path == "/manifest.webmanifest":
            manifest = build_web_manifest()
            data = json.dumps(manifest, ensure_ascii=False).encode("utf-8")
            self._send_bytes(HTTPStatus.OK, "application/manifest+json; charset=utf-8", data, cache_control="no-store")
            return

        if path in ("/favicon.svg", "/favicon.ico", "/favicon.png", "/apple-touch-icon.png"):
            kind = "apple-touch" if path == "/apple-touch-icon.png" else path.rsplit(".", 1)[1]
            ctype, data = get_favicon_asset(kind)
            self._send_bytes(HTTPStatus.OK, ctype, data, cache_control="public, max-age=300")
            return

        is_authed = (not is_remote) or self._is_remote_authenticated()

        if path in ("/", "/index.html", "/dashboard.html"):
            if is_remote and not is_authed:
                theme_state = load_ui_theme_state()
                remote_snap = self.server.remote_manager.get_status_snapshot(is_remote=True)
                login_html = build_remote_login_html(remote_snap, theme_state)
                self._send_bytes(HTTPStatus.OK, "text/html; charset=utf-8", login_html.encode("utf-8"))
                return
            if DASHBOARD_HTML.is_file():
                try:
                    raw_html = DASHBOARD_HTML.read_text(encoding="utf-8")
                    theme_state = load_ui_theme_state()
                    raw_html = raw_html.replace(
                        '<html lang="zh-CN" data-theme="light">',
                        f'<html lang="zh-CN" data-theme="{theme_state["theme"]}" data-theme-mode="{theme_state["mode"]}" data-server-theme-synced="{"1" if theme_state.get("persisted") else "0"}" data-is-remote="{"1" if is_remote else "0"}">',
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

        # 远程未认证访问任意 API / SSE 一律返回 401
        if is_remote and not is_authed:
            self._send_json(HTTPStatus.UNAUTHORIZED, {"ok": False, "error": "需要远程登录认证", "auth_required": True})
            return

        if path == "/api/health":
            health_payload: dict[str, Any] = {
                "ok": True,
                "app": APP_ID,
                "version": APP_VERSION,
                "port": self.server.port,
                "status": self.server.engine.status,
                "window_mode": self.server.window_mode,
                "window_ready": bool(_get_active_webview_hwnd()),
                "started_at": self.server.started_at,
                "is_remote": is_remote,
            }
            if not is_remote:
                health_payload["pid"] = os.getpid()
            self._send_json(HTTPStatus.OK, health_payload)
            return

        if path == "/api/remote/status":
            self._send_json(HTTPStatus.OK, {
                "ok": True,
                "is_remote": is_remote,
                "remote": self.server.remote_manager.get_status_snapshot(is_remote=is_remote),
            })
            return

        if path == "/api/state":
            try:
                log_limit = int((qs.get("log_limit") or ["200"])[0])
            except ValueError:
                log_limit = 200
            snap = self.server.engine.get_state_snapshot(log_limit=log_limit)
            snap["is_remote"] = is_remote
            snap["remote"] = self.server.remote_manager.get_status_snapshot(is_remote=is_remote)
            self._send_json(HTTPStatus.OK, snap)
            return

        if path == "/api/events":
            tok = self.server.remote_manager.extract_cookie_token(self.headers.get("Cookie") or "") if is_remote else ""
            self._handle_sse(is_remote=is_remote, session_token=tok)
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
        self._body_consumed = False
        parsed = urlparse(self.path)
        path = parsed.path
        eng = self.server.engine
        access = self._get_access_info()
        is_remote = bool(access["is_remote"])
        is_https = bool(access["is_https"])

        try:
            # 跨站 POST（含本地恶意网页 CSRF）同源校验
            csrf_err = self._check_csrf_origin(access)
            if csrf_err:
                self._send_json(HTTPStatus.FORBIDDEN, {"ok": False, "error": csrf_err})
                return

            # 远程登录/登出接口（允许未认证调用）
            if path == "/api/remote/login":
                body = self._read_json_body()
                pw = str(body.get("password") or "")
                ok, code, payload, cookie_tok = self.server.remote_manager.authenticate_login(
                    pw,
                    str(access.get("remote_ip") or "unknown"),
                )
                extra: list[tuple[str, str]] = []
                if ok and cookie_tok:
                    extra.append(("Set-Cookie", self.server.remote_manager.format_set_cookie(cookie_tok, is_https=is_https)))
                elif code == int(HTTPStatus.TOO_MANY_REQUESTS) and payload.get("retry_after"):
                    extra.append(("Retry-After", str(payload["retry_after"])))
                self._send_json(code, payload, extra_headers=extra)
                return

            if path == "/api/remote/logout":
                cur_tok = self.server.remote_manager.extract_cookie_token(self.headers.get("Cookie") or "")
                if cur_tok:
                    self.server.remote_manager.revoke_session_cookie(cur_tok)
                clear_cookie = self.server.remote_manager.format_set_cookie("", is_https=is_https, max_age=0)
                self._send_json(HTTPStatus.OK, {"ok": True, "message": "已退出远程登录"}, extra_headers=[("Set-Cookie", clear_cookie)])
                return

            # 远程高危物理拦截（无论是否已登录，一律 403）
            if is_remote and path in REMOTE_FORBIDDEN_POST_PATHS:
                if path in ("/api/control/shutdown", "/api/shutdown"):
                    msg = "安全策略：远程会话禁止关闭电脑端后台服务"
                elif path == "/api/remote/config":
                    msg = "安全策略：远程会话禁止修改远程访问配置与密码"
                elif path == "/api/update/apply":
                    msg = "安全策略：程序热更新与重启仅限电脑本机操作"
                else:
                    msg = "安全策略：GitHub 宿主机账号变更仅限电脑本机操作"
                self._send_json(HTTPStatus.FORBIDDEN, {"ok": False, "error": msg})
                return

            # 远程未认证访问其余所有 POST 接口一律返回 401
            if is_remote and not self._is_remote_authenticated():
                self._send_json(HTTPStatus.UNAUTHORIZED, {"ok": False, "error": "需要远程登录认证", "auth_required": True})
                return

            if path == "/api/remote/config":
                body = self._read_json_body()
                res = self.server.remote_manager.update_config(body)
                self._send_json(HTTPStatus.OK, res)
                return

            if path == "/api/alerts/rule/dismiss":
                body = self._read_json_body()
                aid = str(body.get("id") or "").strip() or None
                self._send_json(HTTPStatus.OK, eng.dismiss_rule_alert(aid))
                return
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
                q_err = str(quota.get("error") or "").strip()
                q_ok = bool(quota.get("available")) and not bool(q_err)
                self._send_json(HTTPStatus.OK, {"ok": q_ok, "quota": quota, "error": q_err})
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
                if is_remote:
                    # 远程手机端切换主题仅作用于手机本地浏览器，不改电脑原生标题栏与本机配置
                    self._send_json(HTTPStatus.OK, {"ok": True, "remote_local_only": True})
                    return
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
                if is_remote and "site" in body:
                    cur_site = str(eng.get_config().get("site") or "").strip().rstrip("/")
                    new_site = str(body.get("site") or "").strip().rstrip("/")
                    if new_site and new_site != cur_site:
                        self._send_json(HTTPStatus.FORBIDDEN, {"ok": False, "error": "安全策略：远程会话禁止修改目标站点地址 (site)"})
                        return
                    body.pop("site", None)
                res = eng.update_config(body)
                self._send_json(HTTPStatus.OK, res)
                return
            self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": f"未知接口: {path}"})
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, TimeoutError):
            return
        except ValueError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
        except Exception as exc:
            _log_startup_error(f"POST {path} 内部异常: {exc!r}")
            err_msg = "服务器内部异常，请稍后重试" if is_remote else str(exc)
            self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {"ok": False, "error": err_msg})
        finally:
            self._drain_unread_post_body()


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
    httpd.remote_manager.startup_restore()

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
