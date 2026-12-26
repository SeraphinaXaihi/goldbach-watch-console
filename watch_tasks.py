#!/usr/bin/env python3
"""多研究台新题监控脚本（Windows / Python 3.10+ 零外部依赖，单文件独立运行）。

核心能力：
1. 默认每 60 秒并发轮询全部 11 个有效研究台（catalogue 增量缓存模式或 tasks 模式）。
2. 两层预筛：题面完全匹配“难度：简单/中等/困难”直接放行；其余按积分上限、依赖、研究级与前沿规则过滤。
3. 支持默认单槽位或 --parallel 多槽位（独立 git worktree + 共享只读 Mathlib 缓存 + 后台轻量 Git 预热）。
4. 实时流式落盘 agy 日志，自动识别提交后的 status --wait 阶段，默认 10 分钟超时释放且支持新题即时抢占。
"""

from __future__ import annotations

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
import ctypes
from datetime import datetime
import json
import os
from pathlib import Path
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Callable
import urllib.error
import urllib.request
import zipfile

try:
    import winsound
except ImportError:
    winsound = None  # type: ignore[assignment]


SCRIPT_DIR = Path(__file__).resolve().parent
CLI_SCRIPT = SCRIPT_DIR / "goldbach-proofs-cli" / "goldbach_cli.py"
FAST_CHECK_SCRIPT = SCRIPT_DIR / "fast_check.py"
WORK_DIR = SCRIPT_DIR / "goldbach-work"
WORKTREES_DIR = SCRIPT_DIR / "goldbach-worktrees"
STATE_FILE = SCRIPT_DIR / ".watch_tasks_seen.json"
LOCK_FILE = SCRIPT_DIR / ".watch_tasks_agy.lock"
WEB_CONFIG_FILE = SCRIPT_DIR / ".watch_tasks_web_config.json"
HISTORY_FILE = SCRIPT_DIR / ".watch_tasks_history.json"
RATE_STATE_FILE = SCRIPT_DIR / ".watch_tasks_rate_state.json"
OVERFLOW_QUEUE_FILE = SCRIPT_DIR / ".watch_tasks_overflow_queue.json"
LOG_DIR = SCRIPT_DIR / "watch_tasks_logs"
RESUBMIT_WORKTREE_DIR = WORKTREES_DIR / "resubmit-runner"
UPDATE_BACKUP_DIR = SCRIPT_DIR / ".update_backup"

APP_VERSION = "2.0.3"
DEFAULT_GITHUB_REPO = "SeraphinaXaihi/goldbach-watch-console"
GITHUB_REPO = (os.environ.get("GOLDBACH_WATCH_GITHUB_REPO") or DEFAULT_GITHUB_REPO).strip() or DEFAULT_GITHUB_REPO
UPDATE_WHITELIST_FILES: tuple[str, ...] = (
    "watch_tasks.py",
    "web_server.py",
    "dashboard.html",
    "fast_check.py",
    "启动控制台.vbs",
    "README.md",
)
UPDATE_CORE_REQUIRED_FILES: tuple[str, ...] = ("watch_tasks.py", "web_server.py", "dashboard.html")
UPDATE_CHECK_CACHE_SECONDS = 300.0

DEFAULT_SITE = "https://www.goldbach.tech"
DEFAULT_WEB_PORT = 8765
MAX_LOG_BUFFER = 500
MAX_HISTORY_ITEMS = 200
DEFAULT_WAIT_TIMEOUT_SECONDS = 600  # status --wait 最多维持 10 分钟
DEFAULT_LEAN_WARMUP_INTERVAL = 300  # 空闲时每 5 分钟轻触一次核心 Mathlib .olean 页缓存
DEFAULT_OVERFLOW_RECONCILE_INTERVAL = 35.0  # 后台独立状态巡检（在途槽位/排队/待补交）周期（秒）
DEFAULT_BG_VERIFY_POLL_INTERVAL = 12.0      # 后台静默核验池轮询间隔（秒）
DEFAULT_RATE_PRUNE_INTERVAL = 12.0  # 60 分钟滑动窗口后台定时修剪与广播周期（秒）
RATE_LIMIT_WINDOW_SECONDS = 3600    # 平台近 60 分钟 ACCEPTED 滑动窗口时长（秒）
DEFAULT_HOURLY_ACCEPT_LIMIT = 12    # 平台近 60 分钟提交通过上限（12 题）
DEFAULT_RESUBMIT_COOLDOWN_SECONDS = 120  # 补交再次遭遇 429 后的退避冷却时间（秒）
DEFAULT_RESUBMIT_POLL_INTERVAL = 20.0    # 待补交滑动窗口巡检间隔（秒）
DEFAULT_RESUBMIT_VERIFY_INTERVAL = 45.0  # 待补交列表定时核验清理间隔（秒）
_CLOSED_TASK_STATUSES = frozenset({"closed", "proved", "resolved", "accepted", "solved", "completed"})
DEFAULT_AGY_MODEL = "neon"
DEFAULT_AGY_EFFORT = "high"
FASTPASS_DIFFICULTY_EXACT_TAGS = ("难度：简单", "难度：中等", "难度：困难")
VALID_AGY_EFFORTS = ("none", "low", "medium", "high", "xhigh", "max")

_EFFORTS_4 = ("low", "medium", "high", "xhigh")
_EFFORTS_3 = ("low", "medium", "high")
_MODEL_FAMILY_SPECS: tuple[tuple[tuple[str, ...], str, tuple[str, ...], str], ...] = (
    (("neon", "gemini-4-neon"), "gemini-4-neon", _EFFORTS_4, "gemini-4-neon"),
    (("helium", "gemini-helium", "gemini-4-helium"), "gemini-helium", _EFFORTS_4, "gemini-4-helium"),
    (("carbon", "gemini-4-carbon"), "gemini-4-carbon", _EFFORTS_3, "gemini-4-carbon"),
    (("hydrogen", "gemini-4-hydrogen"), "gemini-4-hydrogen", _EFFORTS_4, "gemini-4-hydrogen"),
    (("opus", "claude-opus-5-5"), "claude-opus-5-5", _EFFORTS_3, "claude-opus-5-5"),
    (("sonnet", "claude-sonnet-5-5"), "claude-sonnet-5-5", _EFFORTS_3, "claude-sonnet-5-5"),
)
AGY_MODEL_FAMILIES: dict[str, tuple[str, tuple[str, ...], str]] = {
    alias: (prefix, efforts, submit_id)
    for aliases, prefix, efforts, submit_id in _MODEL_FAMILY_SPECS
    for alias in aliases
}
AGY_FIXED_MODELS: dict[str, tuple[str, str]] = {
    **dict.fromkeys(
        ("orchestrator-neon", "gemini-pro-orchestrator-neon"),
        ("gemini-pro-orchestrator-neon", "gemini-4-neon"),
    ),
    **dict.fromkeys(
        ("orchestrator", "orchestrator-carbon", "gemini-pro-orchestrator"),
        ("gemini-pro-orchestrator", "gemini-4-carbon"),
    ),
}

_MODEL_GROUP_ORDER = ("Gemini", "Claude", "Orchestrator", "其他")
_EFFORT_ORDER = ("none", "low", "medium", "high", "xhigh", "max")
_BUILTIN_MODEL_CATALOG_ORDER: tuple[dict[str, Any], ...] = (
    {
        "value": "neon",
        "base_id": "gemini-4-neon",
        "display_name": "Gemini 4 Neon",
        "group": "Gemini",
        "supported_efforts": list(_EFFORTS_4),
        "fixed": False,
        "aliases": ["neon", "gemini-4-neon"],
    },
    {
        "value": "helium",
        "base_id": "gemini-helium",
        "display_name": "Gemini 4 Helium",
        "group": "Gemini",
        "supported_efforts": list(_EFFORTS_4),
        "fixed": False,
        "aliases": ["helium", "gemini-helium", "gemini-4-helium"],
    },
    {
        "value": "carbon",
        "base_id": "gemini-4-carbon",
        "display_name": "Gemini 4 Carbon",
        "group": "Gemini",
        "supported_efforts": list(_EFFORTS_3),
        "fixed": False,
        "aliases": ["carbon", "gemini-4-carbon"],
    },
    {
        "value": "hydrogen",
        "base_id": "gemini-4-hydrogen",
        "display_name": "Gemini 4 Hydrogen",
        "group": "Gemini",
        "supported_efforts": list(_EFFORTS_4),
        "fixed": False,
        "aliases": ["hydrogen", "gemini-4-hydrogen"],
    },
    {
        "value": "opus",
        "base_id": "claude-opus-5-5",
        "display_name": "Claude Opus 5.5",
        "group": "Claude",
        "supported_efforts": list(_EFFORTS_3),
        "fixed": False,
        "aliases": ["opus", "claude-opus-5-5"],
    },
    {
        "value": "sonnet",
        "base_id": "claude-sonnet-5-5",
        "display_name": "Claude Sonnet 5.5",
        "group": "Claude",
        "supported_efforts": list(_EFFORTS_3),
        "fixed": False,
        "aliases": ["sonnet", "claude-sonnet-5-5"],
    },
    {
        "value": "orchestrator-neon",
        "base_id": "gemini-pro-orchestrator-neon",
        "display_name": "Gemini Pro Orchestrator Neon",
        "group": "Orchestrator",
        "supported_efforts": [],
        "fixed": True,
        "aliases": ["orchestrator-neon", "gemini-pro-orchestrator-neon"],
    },
    {
        "value": "orchestrator",
        "base_id": "gemini-pro-orchestrator",
        "display_name": "Gemini Pro Orchestrator",
        "group": "Orchestrator",
        "supported_efforts": [],
        "fixed": True,
        "aliases": ["orchestrator", "orchestrator-carbon", "gemini-pro-orchestrator"],
    },
)
_BUILTIN_MODEL_BY_BASE: dict[str, dict[str, Any]] = {
    item["base_id"]: item for item in _BUILTIN_MODEL_CATALOG_ORDER
}
_BUILTIN_MODEL_ORDER_INDEX: dict[str, int] = {
    item["base_id"]: idx for idx, item in enumerate(_BUILTIN_MODEL_CATALOG_ORDER)
}
_DYNAMIC_MODEL_LOCK = threading.Lock()
_DYNAMIC_MODEL_INDEX: dict[str, dict[str, Any]] = {}

DEFAULT_PROBLEMS = (
    "goldbach", "erdos", "odd-perfect", "quadratic-primes", "legendre",
    "twin-primes", "planar-jacobian", "no-three-in-line", "log-rank",
    "joshi-abc", "tfc",
)
EXCLUDED_ID_SUBSTRINGS = ("-cut-", "conjecture", "-open", "frontier", "-research-")

# 预筛研究级/前沿拦截规则表：(仅无前置依赖时生效, 关键词集合, 跳过原因)
_RESEARCH_KEYWORD_RULES: tuple[tuple[bool, tuple[str, ...], str], ...] = (
    (
        False,
        ("【难度：研究级】", "【难度：研究】", "难度为研究级", "difficulty: research-level",
         "difficulty: research]", "research-level", "研究级"),
        "标注为研究级前沿难题",
    ),
    (
        False,
        ("hecke ratios", "zeta ratios", "ratios conjecture", "bombieri–lang", "bombieri-lang", "vojta"),
        "前沿未证假设/L函数比值猜想",
    ),
    (
        True,
        ("超出 mathlib", "超出mathlib", "beyond mathlib", "outside mathlib", "not in mathlib",
         "missing from mathlib", "尚无 mathlib", "mathlib 中尚未", "mathlib尚未"),
        "官方说明明确标注超出Mathlib理论范围",
    ),
    (
        True,
        ("平方根消去", "square-root cancellation", "sqrt cancellation",
         "adolphson–sperber", "adolphson-sperber", "denef–loeser", "denef-loeser",
         "weil ii", "ℓ-adic", "l-adic", "étale cohomology", "etale cohomology", "平展上同调"),
        "无前置拆解的深层指数和/上同调定理",
    ),
    (
        False,
        ("chowla", "指数消去", "指数节省", "指数幂节省", "幂次节省",
         "exponential saving", "power saving", "cancellation"),
        "无条件Chowla/特征和指数消去前沿定理",
    ),
)

_GIT_WORKTREE_LOCK = threading.Lock()
_GIT_PREWARM_STATE_LOCK = threading.Lock()
_LAST_GIT_FETCH_TS: float = 0.0
_LAST_GIT_FETCH_WALL: str = ""
_LAST_GIT_COST_S: float = 0.0
_LAST_GIT_ERROR: str = ""
_LAST_ORIGIN_MAIN_SHA: str = ""
_GIT_PREWARM_RUNNING: bool = False
_SLOT_READY_SHA: dict[int, str] = {}
_SLOT_MASKED_SHA: dict[int, str] = {}
_LEAN_WARMUP_STATE_LOCK = threading.Lock()
_LAST_LEAN_WARMUP_TS: float = 0.0
_LAST_LEAN_WARMUP_WALL: str = ""
_LAST_LEAN_COST_S: float = 0.0
_LAST_LEAN_ERROR: str = ""
_LEAN_WARMUP_RUNNING: bool = False
_LOG_LISTENERS_LOCK = threading.Lock()
_LOG_LISTENERS: list[Callable[[dict[str, Any]], None]] = []
_LOG_SEQ: int = 0


# ---------------------------------------------------------------------------
# 通用工具、日志广播与模型配置解析
# ---------------------------------------------------------------------------

def now_str() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def register_log_listener(listener: Callable[[dict[str, Any]], None]) -> None:
    with _LOG_LISTENERS_LOCK:
        if listener not in _LOG_LISTENERS:
            _LOG_LISTENERS.append(listener)


def unregister_log_listener(listener: Callable[[dict[str, Any]], None]) -> None:
    with _LOG_LISTENERS_LOCK:
        try:
            _LOG_LISTENERS.remove(listener)
        except ValueError:
            pass


def _infer_log_level(msg: str) -> str:
    if any(k in msg for k in ("错误：", "失败", "异常", "REJECTED", "PERM_DENIED", "ERROR")):
        return "error"
    if any(k in msg for k in ("警告：", "超时", "抢占", "SKIPPED", "CLOSED", "SUPERSEDED", "熔断")):
        return "warn"
    if any(k in msg for k in ("ACCEPTED", "权威核验通过", "权威核验已通过", "已就绪", "启动 agy")):
        return "success"
    return "info"


def log(msg: str) -> None:
    global _LOG_SEQ
    ts = now_str()
    if sys.stdout is not None:
        try:
            print(f"[{ts}] {msg}", flush=True)
        except Exception:
            pass
    with _LOG_LISTENERS_LOCK:
        _LOG_SEQ += 1
        entry = {"id": _LOG_SEQ, "ts": ts, "level": _infer_log_level(msg), "message": msg}
        listeners = list(_LOG_LISTENERS)
    for fn in listeners:
        try:
            fn(entry)
        except Exception:
            pass


class EventHub:
    """线程安全的内存事件广播总线，供 SSE 实时推送使用（满队列丢弃最旧事件，绝不阻塞生产者）。"""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._subscribers: dict[int, queue.Queue[tuple[str, dict[str, Any]]]] = {}
        self._next_id = 1

    def subscribe(self, maxsize: int = 200) -> tuple[int, queue.Queue[tuple[str, dict[str, Any]]]]:
        q: queue.Queue[tuple[str, dict[str, Any]]] = queue.Queue(maxsize=max(10, maxsize))
        with self._lock:
            sub_id = self._next_id
            self._next_id += 1
            self._subscribers[sub_id] = q
        return sub_id, q

    def unsubscribe(self, sub_id: int) -> None:
        with self._lock:
            self._subscribers.pop(sub_id, None)

    def publish(self, event_type: str, data: dict[str, Any]) -> None:
        with self._lock:
            queues = list(self._subscribers.values())
        payload = (event_type, data)
        for q in queues:
            try:
                q.put_nowait(payload)
            except queue.Full:
                try:
                    q.get_nowait()
                except queue.Empty:
                    pass
                try:
                    q.put_nowait(payload)
                except queue.Full:
                    pass


def build_cli_env(site: str) -> dict[str, str]:
    env = os.environ.copy()
    env["GOLDBACH_SITE"] = site.rstrip("/")
    return env


_NO_WINDOW_FLAGS = getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0


def _hidden_subprocess_kwargs() -> dict[str, Any]:
    """统一构造 Windows 彻底无黑框子进程参数（同时启用 CREATE_NO_WINDOW 与 STARTF_USESHOWWINDOW/SW_HIDE）。"""
    if os.name != "nt":
        return {}
    si = subprocess.STARTUPINFO()
    si.dwFlags |= getattr(subprocess, "STARTF_USESHOWWINDOW", 0)
    si.wShowWindow = getattr(subprocess, "SW_HIDE", 0)
    return {"creationflags": _NO_WINDOW_FLAGS, "startupinfo": si}


def _cli_python_executable() -> str:
    """在 pythonw.exe 无窗口环境下优先解析同级 python.exe，确保子进程 stdout/stderr 稳定捕获且无黑框。"""
    exe = Path(sys.executable)
    if os.name == "nt" and exe.name.lower() == "pythonw.exe":
        cand = exe.with_name("python.exe")
        if cand.is_file():
            return str(cand)
    return sys.executable


def _run_cmd(
    cmd: list[str],
    *,
    timeout: int = 30,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    """统一封装外部子进程调用，固定 UTF-8 捕获、DEVNULL 标准输入、错误容错与 Windows 无黑框双重屏蔽。"""
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        **_hidden_subprocess_kwargs(),
    )


def _atomic_write_json(path: Path, payload: dict[str, Any]) -> None:
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    os.replace(tmp, path)


def find_agy_executable() -> str | None:
    """检查 PATH 及默认安装目录是否存在 agy；Windows 下优先原生 .exe，避免误选 .cmd/.bat 包装脚本。"""
    fallback_wrapper: str | None = None
    if found := shutil.which("agy"):
        fp = Path(found)
        if os.name == "nt" and fp.suffix.lower() in (".cmd", ".bat"):
            sibling_exe = fp.with_suffix(".exe")
            if sibling_exe.is_file():
                return str(sibling_exe)
            fallback_wrapper = found
        else:
            return found
    candidates = [Path.home() / ".local" / "bin" / "agy"]
    if local_app_data := os.environ.get("LOCALAPPDATA"):
        candidates.insert(0, Path(local_app_data) / "agy" / "bin" / "agy.exe")
    for p in candidates:
        if p.is_file():
            return str(p)
    return fallback_wrapper


def resolve_agy_model_config(
    model_spec: str | None = None,
    effort_spec: str | None = None,
    submit_model_override: str | None = None,
) -> dict[str, str]:
    """解析 agy 模型与思考强度，默认 neon (high)，并推导平台 submit 归因 ID。"""
    raw_model = (model_spec or DEFAULT_AGY_MODEL).strip()
    low_model = raw_model.lower()
    raw_effort = (effort_spec or "").strip().lower()
    warnings: list[str] = []

    if raw_effort and raw_effort not in VALID_AGY_EFFORTS:
        raise ValueError(f"不支持的思考强度 {effort_spec!r}，可选值：{', '.join(VALID_AGY_EFFORTS)}")

    def _result(agy_model: str, agy_effort: str, inferred_submit: str) -> dict[str, str]:
        return {
            "agy_model": agy_model,
            "agy_effort": agy_effort,
            "submit_model": (submit_model_override or "").strip() or inferred_submit,
            "warning": "; ".join(warnings),
        }

    # 1. 固定无强度后缀模型（如 orchestrator）
    if low_model in AGY_FIXED_MODELS:
        agy_model, inferred_submit = AGY_FIXED_MODELS[low_model]
        return _result(agy_model, raw_effort, inferred_submit)

    # 2. 解析可能携带的强度后缀（如 gemini-4-neon-high / gemini-helium-xhigh / neon-xhigh）
    base_key, embedded_effort = low_model, ""
    for suffix in ("xhigh", "high", "medium", "low"):
        if low_model.endswith(f"-{suffix}"):
            candidate = low_model[: -(len(suffix) + 1)]
            if candidate in AGY_MODEL_FAMILIES:
                base_key, embedded_effort = candidate, suffix
                break

    # 3. 命中内置模型家族：按支持的思考强度范围组合标准 agy 模型 ID
    if base_key in AGY_MODEL_FAMILIES:
        prefix, supported_efforts, inferred_submit = AGY_MODEL_FAMILIES[base_key]
        mapped_effort = raw_effort or embedded_effort or DEFAULT_AGY_EFFORT
        if mapped_effort == "max":
            mapped_effort = "xhigh" if "xhigh" in supported_efforts else "high"
            warnings.append(f"模型 {prefix} 将思考强度 max 映射为 {mapped_effort}")
        elif mapped_effort == "none":
            mapped_effort = "low"
            warnings.append(f"模型 {prefix} 不支持无思考档位，已回退为 {mapped_effort}")
        elif mapped_effort not in supported_efforts:
            fallback = supported_efforts[-1]
            warnings.append(f"模型 {prefix} 仅支持 {'/'.join(supported_efforts)}，已将 {mapped_effort} 调整为 {fallback}")
            mapped_effort = fallback
        return _result(f"{prefix}-{mapped_effort}", mapped_effort, inferred_submit)

    # 3.5 命中动态拉取的新模型目录：自动按其实际 supported_efforts 组合或固定透传
    dyn_entry: dict[str, Any] | None = None
    dyn_embedded_effort = ""
    with _DYNAMIC_MODEL_LOCK:
        if low_model in _DYNAMIC_MODEL_INDEX:
            dyn_entry = _DYNAMIC_MODEL_INDEX[low_model]
        else:
            for suffix in ("xhigh", "high", "medium", "low", "max", "none"):
                if low_model.endswith(f"-{suffix}"):
                    cand = low_model[: -(len(suffix) + 1)]
                    if cand in _DYNAMIC_MODEL_INDEX:
                        dyn_entry = _DYNAMIC_MODEL_INDEX[cand]
                        dyn_embedded_effort = suffix
                        break
    if dyn_entry is not None:
        dyn_base = str(dyn_entry.get("base_id") or low_model)
        dyn_fixed = bool(dyn_entry.get("fixed"))
        dyn_efforts = tuple(str(x).lower() for x in (dyn_entry.get("supported_efforts") or ()))
        if dyn_fixed or not dyn_efforts:
            return _result(dyn_base, raw_effort, dyn_base)
        mapped_effort = raw_effort or dyn_embedded_effort or DEFAULT_AGY_EFFORT
        if mapped_effort == "max" and "max" not in dyn_efforts:
            mapped_effort = "xhigh" if "xhigh" in dyn_efforts else ("high" if "high" in dyn_efforts else dyn_efforts[-1])
            warnings.append(f"模型 {dyn_base} 将思考强度 max 映射为 {mapped_effort}")
        elif mapped_effort == "none" and "none" not in dyn_efforts:
            mapped_effort = dyn_efforts[0]
            warnings.append(f"模型 {dyn_base} 不支持无思考档位，已回退为 {mapped_effort}")
        elif mapped_effort not in dyn_efforts:
            fallback = "high" if "high" in dyn_efforts else dyn_efforts[-1]
            warnings.append(f"模型 {dyn_base} 仅支持 {'/'.join(dyn_efforts)}，已将 {mapped_effort} 调整为 {fallback}")
            mapped_effort = fallback
        return _result(f"{dyn_base}-{mapped_effort}", mapped_effort, dyn_base)

    # 4. 未知/未来新模型 ID：原样透传给 agy（避免重复强度后缀）
    m_suf = re.match(r"^(.*)-(xhigh|high|medium|low|max|none)$", low_model)
    inferred_submit = (m_suf.group(1) if m_suf and m_suf.group(1) else low_model) or raw_model
    eff_fallback = raw_effort or (m_suf.group(2) if m_suf else "") or DEFAULT_AGY_EFFORT
    return _result(raw_model, eff_fallback, inferred_submit)


# ---------------------------------------------------------------------------
# Windows 桌面提醒、剪贴板与进程工具
# ---------------------------------------------------------------------------

def beep_alert() -> None:
    if winsound is not None:
        try:
            winsound.Beep(1046, 180)
            winsound.Beep(1318, 240)
            return
        except RuntimeError:
            try:
                winsound.MessageBeep(winsound.MB_ICONEXCLAMATION)
                return
            except RuntimeError:
                pass
    if sys.stdout is not None:
        try:
            print("\a", end="", flush=True)
        except Exception:
            pass


def copy_to_clipboard_windows(text: str) -> bool:
    """通过 Win32 CF_UNICODETEXT 写入剪贴板，避免中文乱码。"""
    if os.name != "nt":
        return False
    user32, kernel32 = ctypes.windll.user32, ctypes.windll.kernel32
    kernel32.GlobalAlloc.argtypes, kernel32.GlobalAlloc.restype = [ctypes.c_uint, ctypes.c_size_t], ctypes.c_void_p
    kernel32.GlobalLock.argtypes, kernel32.GlobalLock.restype = [ctypes.c_void_p], ctypes.c_void_p
    kernel32.GlobalUnlock.argtypes = [ctypes.c_void_p]
    kernel32.GlobalFree.argtypes = [ctypes.c_void_p]
    user32.OpenClipboard.argtypes = [ctypes.c_void_p]
    user32.SetClipboardData.argtypes, user32.SetClipboardData.restype = [ctypes.c_uint, ctypes.c_void_p], ctypes.c_void_p

    data = text.encode("utf-16-le") + b"\x00\x00"
    if not user32.OpenClipboard(None):
        return False
    hmem = None
    try:
        user32.EmptyClipboard()
        hmem = kernel32.GlobalAlloc(0x0002, len(data))
        if not hmem or not (ptr := kernel32.GlobalLock(hmem)):
            return False
        try:
            ctypes.memmove(ptr, data, len(data))
        finally:
            kernel32.GlobalUnlock(hmem)
        if not user32.SetClipboardData(13, hmem):
            return False
        hmem = None
        return True
    finally:
        if hmem:
            kernel32.GlobalFree(hmem)
        user32.CloseClipboard()


def popup_alert_async(title: str, message: str) -> None:
    if os.name != "nt":
        return

    def _show() -> None:
        try:
            ctypes.windll.user32.MessageBoxW(None, message, title, 0x0 | 0x40 | 0x40000)
        except Exception as exc:
            log(f"弹窗提示失败: {exc}")

    threading.Thread(target=_show, daemon=True).start()


def is_pid_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    if os.name == "nt":
        handle = ctypes.windll.kernel32.OpenProcess(0x00100000, False, pid)
        if not handle:
            return False
        ctypes.windll.kernel32.CloseHandle(handle)
        return True
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


# ---------------------------------------------------------------------------
# 提交收据检测、孤儿等待进程清理与多槽位并发管理器
# ---------------------------------------------------------------------------

def resolve_git_dir(work_dir: Path) -> Path | None:
    """解析普通仓库或 git worktree 对应的真实 .git 目录（纯文件读取）。"""
    dot_git = work_dir / ".git"
    if dot_git.is_dir():
        return dot_git
    if dot_git.is_file():
        try:
            for line in dot_git.read_text(encoding="utf-8", errors="replace").splitlines():
                if line.lower().startswith("gitdir:"):
                    p = Path(line.split(":", 1)[1].strip())
                    if not p.is_absolute():
                        p = (work_dir / p).resolve()
                    return p if p.is_dir() else None
        except OSError:
            return None
    return None


def find_uploaded_submission_receipt(
    work_dir: Path,
    task_ids: set[str],
    started_wall_ts: float,
) -> dict[str, Any] | None:
    """检查槽位 .git 目录是否已落盘本次任务 uploaded=True 的直传/认领收据。"""
    git_dir = resolve_git_dir(work_dir)
    if git_dir is None:
        return None
    best: dict[str, Any] | None = None
    for pat in ("goldbach-direct-*.json", "goldbach-task*.json"):
        for receipt_path in git_dir.glob(pat):
            if not receipt_path.is_file():
                continue
            try:
                mtime = receipt_path.stat().st_mtime
                if mtime < started_wall_ts - 2.0:
                    continue
                data = json.loads(receipt_path.read_text(encoding="utf-8", errors="replace"))
            except (OSError, ValueError):
                continue
            if not isinstance(data, dict):
                continue
            gap_obj = data.get("gap")
            gap_id = str(gap_obj.get("id") or "") if isinstance(gap_obj, dict) else ""
            req = data.get("requested")
            if not gap_id or (task_ids and gap_id not in task_ids):
                continue
            if not isinstance(req, dict) or req.get("uploaded") is not True:
                continue
            if best is None or mtime > best["mtime"]:
                best = {
                    "gap_id": gap_id,
                    "submission_id": str(req.get("submission_id") or ""),
                    "mtime": mtime,
                    "receipt_path": receipt_path,
                }
    return best


def kill_orphan_status_wait_processes(task_id: str) -> int:
    """精准清理指定题号残留的 `goldbach_cli.py status ... --wait` 后台 Python 进程。"""
    if not task_id or os.name != "nt":
        return 0
    safe_tid = task_id.replace("'", "''")
    ps_script = (
        "$ErrorActionPreference='SilentlyContinue'; "
        f"$tid='{safe_tid}'; "
        "Get-CimInstance Win32_Process | Where-Object { "
        "$_.ProcessId -ne $PID -and $_.Name -match '^(python|py)' "
        "-and $_.CommandLine -and $_.CommandLine -like '*goldbach_cli.py*' "
        "-and $_.CommandLine -like '*status*' -and $_.CommandLine -like '*--wait*' "
        "-and $_.CommandLine -like ('*' + $tid + '*') "
        "} | ForEach-Object { $_.ProcessId }"
    )
    try:
        proc = _run_cmd(["powershell", "-NoProfile", "-Command", ps_script], timeout=10)
        if proc.returncode != 0:
            return 0
        pids = [int(ln.strip()) for ln in proc.stdout.splitlines() if ln.strip().isdigit()]
    except Exception:
        return 0

    killed = 0
    for pid in pids:
        if pid == os.getpid():
            continue
        try:
            _run_cmd(["taskkill", "/PID", str(pid), "/T", "/F"], timeout=10)
            killed += 1
        except Exception:
            pass
    return killed


def query_receipt_state_once(state: dict[str, Any] | None, site: str) -> dict[str, Any] | None:
    """使用官方 CLI 的 poll_status 对内存收据字典做一次零 Token 即时状态查询（彻底脱离 worktree 磁盘文件）。"""
    if not isinstance(state, dict) or not state.get("token"):
        return None
    try:
        cli_root = str(CLI_SCRIPT.parent)
        if cli_root not in sys.path:
            sys.path.insert(0, cli_root)
        prev_site = os.environ.get("GOLDBACH_SITE")
        os.environ["GOLDBACH_SITE"] = site.rstrip("/")
        try:
            from goldbach_cli.submissions import poll_status  # type: ignore[import-not-found]
            info = poll_status(state, attempts=1)
            return info if isinstance(info, dict) else None
        finally:
            if prev_site is None:
                os.environ.pop("GOLDBACH_SITE", None)
            else:
                os.environ["GOLDBACH_SITE"] = prev_site
    except BaseException:
        return None


def query_receipt_status_once(receipt_path: Path | None, site: str) -> dict[str, Any] | None:
    """使用官方 CLI 的 poll_status 对收据文件做一次即时状态查询（不依赖当前 git HEAD）。"""
    if receipt_path is None or not receipt_path.is_file():
        return None
    try:
        state = json.loads(receipt_path.read_text(encoding="utf-8", errors="replace"))
    except (OSError, ValueError):
        return None
    return query_receipt_state_once(state if isinstance(state, dict) else None, site)


class AgyConcurrencyGuard:
    """多槽位并发管理器（进程内锁 + 文件锁），支持等待态检测、超时释放、新题抢占与退出级联清理。"""

    def __init__(
        self,
        lock_path: Path,
        max_slots: int = 1,
        *,
        on_state_change: Callable[[], None] | None = None,
        on_slot_waiting: Callable[[int], None] | None = None,
    ) -> None:
        self._lock_path = lock_path
        self._max_slots = max(1, max_slots)
        self._on_state_change = on_state_change
        self._on_slot_waiting = on_slot_waiting
        self._thread_lock = threading.Lock()
        self._slots: dict[int, dict[str, Any]] = {}
        self._procs: dict[int, subprocess.Popen[str]] = {}
        self._runtime: dict[int, dict[str, Any]] = {}
        self._done_events: dict[int, threading.Event] = {}

    def _notify_slot_waiting(self, slot_idx: int) -> None:
        if self._on_slot_waiting is not None:
            try:
                self._on_slot_waiting(slot_idx)
            except Exception:
                pass

    def _notify_change(self) -> None:
        if self._on_state_change is not None:
            try:
                self._on_state_change()
            except Exception:
                pass

    @property
    def max_slots(self) -> int:
        with self._thread_lock:
            return self._max_slots

    def set_max_slots(self, new_max: int) -> None:
        with self._thread_lock:
            self._max_slots = max(1, int(new_max))
            self._flush_lock_locked()
        self._notify_change()

    @staticmethod
    def _slot_target_gap(rt: dict[str, Any] | None, default: str = "") -> str:
        if not rt:
            return default
        tids = rt.get("task_ids") or []
        return str(rt.get("submitted_gap_id") or (tids[0] if tids else default))

    @staticmethod
    def _kill_slot_tree(
        slot_idx: int,
        proc: subprocess.Popen[str] | None,
        target_gap: str,
        *,
        log_orphans: bool = False,
    ) -> None:
        if proc is not None and proc.poll() is None:
            try:
                if os.name == "nt":
                    _run_cmd(["taskkill", "/PID", str(proc.pid), "/T", "/F"], timeout=15)
                else:
                    proc.terminate()
            except Exception as exc:
                log(f"结束槽位 #{slot_idx} agy 进程树失败（PID={proc.pid}）: {exc}")
        if target_gap:
            killed = kill_orphan_status_wait_processes(target_gap)
            if killed and log_orphans:
                log(f"已额外清理槽位 #{slot_idx}（{target_gap}）残留的 {killed} 个 status --wait 子进程。")

    def _read_external_active(self) -> list[dict[str, Any]]:
        if not self._lock_path.exists():
            return []
        try:
            info = json.loads(self._lock_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return []
        raw_slots = info.get("active_slots")
        if isinstance(raw_slots, list):
            items = [x for x in raw_slots if isinstance(x, dict)]
        elif info.get("pid") or info.get("agy_pid"):
            items = [info]
        else:
            items = []

        my_pid = os.getpid()
        return [
            item
            for item in items
            if int(item.get("pid", 0) or 0) != my_pid
            and (is_pid_alive(int(item.get("pid", 0) or 0)) or is_pid_alive(int(item.get("agy_pid", 0) or 0)))
        ]

    def _flush_lock_locked(self) -> None:
        combined = self._read_external_active() + [dict(v) for v in self._slots.values()]
        if not combined:
            self._lock_path.unlink(missing_ok=True)
            return
        payload: dict[str, Any] = {
            "pid": os.getpid(),
            "max_slots": self._max_slots,
            "updated_at": now_str(),
            "active_count": len(combined),
            "active_slots": combined,
            "task_id": combined[0].get("task_id"),
        }
        if combined[0].get("agy_pid") is not None:
            payload["agy_pid"] = combined[0].get("agy_pid")
        _atomic_write_json(self._lock_path, payload)

    def try_acquire(self, task_id: str, *, preferred_slot: int | None = None) -> int | None:
        """为 task_id 申请空闲槽位编号（1..max_slots）；若指定 preferred_slot 则严格仅占用该空闲槽位。"""
        with self._thread_lock:
            all_active = self._read_external_active() + list(self._slots.values())
            if len(all_active) >= self._max_slots or any(i.get("task_id") == task_id for i in all_active):
                return None
            used = {int(i.get("slot", 0) or 0) for i in all_active if int(i.get("slot", 0) or 0) > 0}
            if preferred_slot is not None:
                if (
                    isinstance(preferred_slot, bool)
                    or not isinstance(preferred_slot, int)
                    or preferred_slot < 1
                    or preferred_slot > self._max_slots
                    or preferred_slot in used
                ):
                    return None
                slot_idx = preferred_slot
            else:
                slot_idx = next((i for i in range(1, self._max_slots + 1) if i not in used), None)
            if slot_idx is None:
                return None
            now_wall = time.time()
            self._slots[slot_idx] = {
                "slot": slot_idx,
                "pid": os.getpid(),
                "task_id": task_id,
                "phase": "working",
                "started_at": now_str(),
                "started_ts": round(now_wall, 3),
            }
            self._runtime[slot_idx] = {
                "problem": "",
                "task_ids": [],
                "work_dir": WORK_DIR,
                "started_wall_ts": now_wall,
                "started_mono": time.monotonic(),
                "phase": "working",
                "wait_started_mono": None,
                "wait_started_wall_ts": None,
                "submitted_gap_id": None,
                "submission_id": None,
                "receipt_path": None,
                "log_file": None,
                "agy_model": "",
                "agy_effort": "",
                "fastpass_tag": "",
                "candidate_points": None,
                "listed_points": None,
                "locked_points": None,
                "terminated_reason": None,
                "terminating": False,
            }
            self._done_events[slot_idx] = threading.Event()
            self._flush_lock_locked()
        self._notify_change()
        return slot_idx

    def register_runtime(
        self,
        slot_idx: int,
        *,
        problem: str,
        task_ids: list[str],
        work_dir: Path,
        started_wall_ts: float,
        log_file: Path | None = None,
        agy_model: str = "",
        agy_effort: str = "",
        fastpass_tag: str = "",
        started_mono: float | None = None,
        candidate_points: int | None = None,
    ) -> None:
        with self._thread_lock:
            if (rt := self._runtime.get(slot_idx)) is not None:
                rt.update(
                    problem=problem,
                    task_ids=list(task_ids),
                    work_dir=work_dir,
                    started_wall_ts=started_wall_ts,
                    started_mono=started_mono if started_mono is not None else time.monotonic(),
                    log_file=log_file,
                    agy_model=agy_model,
                    agy_effort=agy_effort,
                    fastpass_tag=fastpass_tag,
                    candidate_points=candidate_points,
                    listed_points=candidate_points,
                )
            if slot_idx in self._slots:
                self._slots[slot_idx]["work_dir"] = str(work_dir)
                self._slots[slot_idx]["started_ts"] = round(float(started_wall_ts), 3)
                self._flush_lock_locked()
        self._notify_change()

    def update_slot_points(self, slot_idx: int, points: int, *, source: str = "locked") -> bool:
        """收到保密直传锁定分值或权威结算分后，实时校准槽位显示分并记录轻量日志。"""
        if isinstance(points, bool) or not isinstance(points, int) or points < 0:
            return False
        changed = False
        log_line = ""
        with self._thread_lock:
            rt = self._runtime.get(slot_idx)
            if rt is None:
                return False
            prev_pts = rt.get("candidate_points")
            listed_pts = rt.get("listed_points")
            prev_locked = rt.get("locked_points")
            if prev_locked == points and prev_pts == points:
                return False
            rt["locked_points"] = points
            rt["candidate_points"] = points
            changed = True
            ref_pts = prev_pts if isinstance(prev_pts, int) else listed_pts
            if isinstance(ref_pts, int) and ref_pts != points:
                gid_disp = self._slot_target_gap(rt, default="?")
                prob_disp = str(rt.get("problem") or "?")
                log_line = f"[分值校准] 槽位 #{slot_idx} [{prob_disp}] {gid_disp}：列表 {ref_pts} -> 锁定 {points}（来源={source}）"
        if log_line:
            log(log_line)
        if changed:
            self._notify_change()
        return changed

    def bind_process(self, slot_idx: int, proc: subprocess.Popen[str], work_dir: Path | None = None) -> None:
        with self._thread_lock:
            self._procs[slot_idx] = proc
            if slot_idx in self._slots:
                self._slots[slot_idx]["agy_pid"] = proc.pid
                if work_dir is not None:
                    self._slots[slot_idx]["work_dir"] = str(work_dir)
                self._flush_lock_locked()
        self._notify_change()

    def mark_status_waiting(
        self,
        slot_idx: int,
        *,
        gap_id: str | None = None,
        submission_id: str | None = None,
        receipt_path: Path | None = None,
        wait_started_mono: float | None = None,
        wait_started_wall_ts: float | None = None,
        source: str = "receipt",
    ) -> bool:
        """将槽位标记为已提交并进入 status --wait 监听阶段（幂等，首次切换返回 True）。"""
        switched, receipt_newly_bound, log_line = False, False, ""
        now_m = time.monotonic()
        now_w = time.time()
        with self._thread_lock:
            rt = self._runtime.get(slot_idx)
            if rt is None or rt.get("terminating"):
                return False
            if gap_id and not rt.get("submitted_gap_id"):
                rt["submitted_gap_id"] = gap_id
            if submission_id and not rt.get("submission_id"):
                rt["submission_id"] = submission_id
            if receipt_path is not None and rt.get("receipt_path") is None:
                rt["receipt_path"] = receipt_path
                receipt_newly_bound = True

            if rt.get("phase") != "status_waiting":
                eff_mono = wait_started_mono if wait_started_mono is not None else now_m
                if wait_started_wall_ts is not None:
                    eff_wall = float(wait_started_wall_ts)
                else:
                    eff_wall = now_w - max(0.0, now_m - eff_mono)
                rt["phase"] = "status_waiting"
                rt["wait_started_mono"] = eff_mono
                rt["wait_started_wall_ts"] = eff_wall
                switched = True
                if slot_idx in self._slots:
                    self._slots[slot_idx].update(
                        phase="status_waiting",
                        wait_started_at=now_str(),
                        wait_started_ts=round(eff_wall, 3),
                    )
                    if rt.get("submitted_gap_id"):
                        self._slots[slot_idx]["submitted_gap_id"] = rt["submitted_gap_id"]
                    self._flush_lock_locked()
                gid_disp = self._slot_target_gap(rt, default="?")
                sid_disp = f"，sid={rt['submission_id'][:10]}" if rt.get("submission_id") else ""
                log_line = (
                    f"[等待监听] 槽位 #{slot_idx} [{rt.get('problem') or '?'}] {gid_disp} "
                    f"已完成提交并进入 status --wait（检测来源={source}{sid_disp}，可超时释放或被新题抢占）"
                )
        if switched and log_line:
            log(log_line)
            self._notify_change()
        if switched or receipt_newly_bound:
            self._notify_slot_waiting(slot_idx)
        return switched

    def refresh_waiting_states(self) -> None:
        """扫描活跃槽位本地收据，客观识别已完成 submit 上传并进入 status --wait 的槽位。"""
        with self._thread_lock:
            candidates = [
                (slot_idx, Path(rt["work_dir"]), set(rt.get("task_ids") or []), float(rt.get("started_wall_ts") or 0.0))
                for slot_idx, rt in self._runtime.items()
                if not rt.get("terminating") and (rt.get("phase") != "status_waiting" or rt.get("receipt_path") is None)
            ]
        for slot_idx, work_dir, task_ids, started_wall_ts in candidates:
            receipt = find_uploaded_submission_receipt(work_dir, task_ids, started_wall_ts)
            if receipt is None:
                continue
            wait_mono = time.monotonic() - max(0.0, time.time() - float(receipt["mtime"]))
            self.mark_status_waiting(
                slot_idx,
                gap_id=receipt["gap_id"],
                submission_id=receipt["submission_id"],
                receipt_path=receipt["receipt_path"],
                wait_started_mono=wait_mono,
                wait_started_wall_ts=float(receipt["mtime"]),
                source="receipt",
            )

    @staticmethod
    def _is_log_indicating_submitted(log_file: Path | None) -> bool:
        """检查单题日志尾部是否已出现本地提交/直传成功标记，避免误杀刚提交的任务。"""
        if log_file is None or not isinstance(log_file, Path) or not log_file.is_file():
            return False
        try:
            size = log_file.stat().st_size
            with log_file.open("rb") as fh:
                if size > 16384:
                    fh.seek(size - 16384)
                tail = fh.read().decode("utf-8", errors="replace")
        except OSError:
            return False
        low = tail.lower()
        if "[status_wait_start" in low:
            return True
        if any(tok in low for tok in (
            "submitted directly",
            "submission queued",
            "direct submission",
            "\"uploaded\": true",
            "uploaded=true",
            "\"pr_url\"",
            "pull request created",
        )):
            return True
        if re.search(r"submission_id[\"']?\s*[:=]\s*[\"']?[0-9a-z_-]{6,}", low):
            return True
        return False

    def peek_next_free_slot(self) -> int | None:
        with self._thread_lock:
            all_active = self._read_external_active() + list(self._slots.values())
            if len(all_active) >= self._max_slots:
                return None
            used = {int(i.get("slot", 0) or 0) for i in all_active if int(i.get("slot", 0) or 0) > 0}
            return next((i for i in range(1, self._max_slots + 1) if i not in used), None)

    def get_working_slots_for_patrol(self) -> list[dict[str, Any]]:
        """返回处于 working 且尚未提交的本进程活跃槽位快照（严格排除 status_waiting、terminating 与外部槽位）。"""
        self.refresh_waiting_states()
        out: list[dict[str, Any]] = []
        with self._thread_lock:
            for slot_idx, rt in self._runtime.items():
                if rt.get("terminating") or rt.get("phase") != "working":
                    continue
                if rt.get("submission_id") or rt.get("receipt_path") is not None:
                    continue
                prob = str(rt.get("problem") or "").strip()
                tids = [str(x).strip() for x in (rt.get("task_ids") or []) if str(x).strip()]
                if not prob or not tids:
                    continue
                out.append({
                    "slot": slot_idx,
                    "problem": prob,
                    "task_id": tids[0],
                    "task_ids": tids,
                    "work_dir": Path(rt.get("work_dir") or WORK_DIR),
                    "started_wall_ts": float(rt.get("started_wall_ts") or 0.0),
                    "log_file": rt.get("log_file"),
                })
        return out

    def abort_slot_inflight(
        self,
        slot_idx: int,
        *,
        outcome_tag: str,
        reason_detail: str,
        banner: str,
    ) -> bool:
        """对确认尚未提交的在途槽位执行熔断切断（含二次防误杀核验，干净终止进程树并记录单题日志）。"""
        with self._thread_lock:
            rt = self._runtime.get(slot_idx)
            if rt is None or rt.get("terminating") or rt.get("phase") != "working":
                return False
            if rt.get("submission_id") or rt.get("receipt_path") is not None:
                return False
            work_dir = Path(rt.get("work_dir") or WORK_DIR)
            task_ids = set(rt.get("task_ids") or [])
            started_wall_ts = float(rt.get("started_wall_ts") or 0.0)
            log_file = rt.get("log_file") if isinstance(rt.get("log_file"), Path) else None

        # 二次防误杀核验：在锁外快速检查本地直传收据与日志尾部提交标记
        receipt = find_uploaded_submission_receipt(work_dir, task_ids, started_wall_ts)
        if receipt is not None:
            wait_mono = time.monotonic() - max(0.0, time.time() - float(receipt["mtime"]))
            self.mark_status_waiting(
                slot_idx,
                gap_id=receipt["gap_id"],
                submission_id=receipt["submission_id"],
                receipt_path=receipt["receipt_path"],
                wait_started_mono=wait_mono,
                source="receipt",
            )
            return False
        if self._is_log_indicating_submitted(log_file):
            return False

        norm_tag = "CLOSED" if outcome_tag.upper() == "CLOSED" else "PREEMPTED"
        term_reason = f"inflight_{norm_tag.lower()}"
        with self._thread_lock:
            rt = self._runtime.get(slot_idx)
            if rt is None or rt.get("terminating") or rt.get("phase") != "working":
                return False
            if rt.get("submission_id") or rt.get("receipt_path") is not None:
                return False
            rt["inflight_abort_tag"] = norm_tag
            rt["inflight_abort_detail"] = reason_detail

        done_ev = self._terminate_slot_process(slot_idx, reason=term_reason, banner=banner)
        if done_ev is not None and log_file is not None:
            try:
                with log_file.open("a", encoding="utf-8") as fh:
                    fh.write(f"\n[{now_str()}] {banner}\n")
                    fh.flush()
            except OSError:
                pass
        return done_ev is not None

    def get_slot_outcome_meta(self, slot_idx: int) -> dict[str, Any]:
        with self._thread_lock:
            rt = self._runtime.get(slot_idx)
            return dict(rt) if rt is not None else {}

    def _terminate_slot_process(self, slot_idx: int, *, reason: str, banner: str) -> threading.Event | None:
        with self._thread_lock:
            rt = self._runtime.get(slot_idx)
            if rt is None or rt.get("terminating"):
                return None
            rt["terminating"] = True
            rt["terminated_reason"] = reason
            proc, done_ev = self._procs.get(slot_idx), self._done_events.get(slot_idx)
            target_gap = self._slot_target_gap(rt)
            if slot_idx in self._slots:
                self._slots[slot_idx]["phase"] = f"terminating:{reason}"
                self._flush_lock_locked()

        log(banner)
        self._notify_change()
        self._kill_slot_tree(slot_idx, proc, target_gap, log_orphans=True)
        return done_ev

    def terminate_slot(self, slot_idx: int, *, reason: str = "manual_terminate") -> bool:
        """主动终止指定活跃槽位进程树及残留 status --wait 进程。"""
        with self._thread_lock:
            rt = self._runtime.get(slot_idx)
            if rt is None or rt.get("terminating"):
                return False
            prob = str(rt.get("problem") or "?")
            gid = self._slot_target_gap(rt, "?")
        done_ev = self._terminate_slot_process(
            slot_idx,
            reason=reason,
            banner=f"[手动终止] 控制台请求立即结束槽位 #{slot_idx} [{prob}] {gid}...",
        )
        return done_ev is not None

    def enforce_wait_timeouts(self, wait_timeout_seconds: int) -> int:
        """巡检处于 status --wait 的槽位，达到上限即终止并释放槽位。"""
        self.refresh_waiting_states()
        if wait_timeout_seconds <= 0:
            return 0
        now_mono = time.monotonic()
        expired: list[tuple[int, str, str, float]] = []
        with self._thread_lock:
            for slot_idx, rt in self._runtime.items():
                ws = rt.get("wait_started_mono")
                if rt.get("terminating") or rt.get("phase") != "status_waiting" or not isinstance(ws, (int, float)):
                    continue
                waited = now_mono - float(ws)
                if waited >= wait_timeout_seconds:
                    expired.append((slot_idx, str(rt.get("problem") or "?"), self._slot_target_gap(rt, "?"), waited))

        count = 0
        for slot_idx, prob, gid, waited in expired:
            banner = (
                f"[等待超时] 槽位 #{slot_idx} [{prob}] {gid} 已在 status --wait 持续等待 "
                f"{waited:.0f}s（达到上限 {wait_timeout_seconds}s），正在结束等待进程以释放槽位"
                f"（证明已保密直传，平台 CI 将继续在后台核验）..."
            )
            if self._terminate_slot_process(slot_idx, reason="wait_timeout", banner=banner) is not None:
                count += 1
        return count

    def preempt_waiting_slot(self, new_problem: str, new_task_id: str, wait_release_s: float = 12.0) -> bool:
        """无空闲槽位且出现新题时，抢占等待最久的 status --wait 槽位并等待其完全释放。"""
        self.refresh_waiting_states()
        now_mono = time.monotonic()
        victim: tuple[int, str, str, float] | None = None
        with self._thread_lock:
            waiting = [
                (
                    float(rt["wait_started_mono"]) if isinstance(rt.get("wait_started_mono"), (int, float)) else now_mono,
                    slot_idx,
                    str(rt.get("problem") or "?"),
                    self._slot_target_gap(rt, "?"),
                )
                for slot_idx, rt in self._runtime.items()
                if not rt.get("terminating") and rt.get("phase") == "status_waiting"
            ]
            if waiting:
                ws_val, slot_idx, prob, gid = min(waiting, key=lambda x: x[0])
                victim = (slot_idx, prob, gid, max(0.0, now_mono - ws_val))

        if victim is None:
            return False
        slot_idx, old_prob, old_gid, waited = victim
        done_ev = self._terminate_slot_process(
            slot_idx,
            reason="preempted",
            banner=(
                f"[抢占释放] 检测到新可执行题目 [{new_problem}] {new_task_id} 且无空闲槽位，"
                f"立即结束正在 status --wait 的槽位 #{slot_idx}（原题 [{old_prob}] {old_gid}，"
                f"已等待 {waited:.0f}s，已安全提交至平台 CI），切出槽位运行新题！"
            ),
        )
        if done_ev is None:
            return False
        if not done_ev.wait(timeout=wait_release_s):
            log(f"警告：等待槽位 #{slot_idx} 退出释放超过 {wait_release_s:.0f}s，强制清理槽位锁。")
            self.release(slot_idx)
        return True

    def pick_waiting_slot_for_handoff(self, preferred_slot: int | None = None) -> dict[str, Any] | None:
        """挑选待移交后台静默核验的 status_waiting 槽位（指定槽位或最早进入等待态的槽位），返回其运行时上下文副本。"""
        self.refresh_waiting_states()
        now_mono = time.monotonic()
        with self._thread_lock:
            candidates: list[tuple[float, int, dict[str, Any]]] = []
            for slot_idx, rt in self._runtime.items():
                if preferred_slot is not None and slot_idx != preferred_slot:
                    continue
                if rt.get("terminating") or rt.get("phase") != "status_waiting":
                    continue
                ws = float(rt["wait_started_mono"]) if isinstance(rt.get("wait_started_mono"), (int, float)) else now_mono
                snap = dict(rt)
                snap["slot"] = slot_idx
                snap["target_gap_id"] = self._slot_target_gap(rt)
                candidates.append((ws, slot_idx, snap))
            if not candidates:
                return None
            candidates.sort(key=lambda x: (x[0], x[1]))
            return candidates[0][2]

    def handoff_waiting_slot(self, slot_idx: int, *, banner: str) -> threading.Event | None:
        """将已交接至后台静默核验池的等待槽位安全终止并释放（reason=handoff_bg_verify）。"""
        return self._terminate_slot_process(slot_idx, reason="handoff_bg_verify", banner=banner)

    def release(self, slot_idx: int | None = None, *, expected_task_id: str | None = None) -> str:
        with self._thread_lock:
            if slot_idx is None:
                self._slots.clear()
                self._procs.clear()
                self._runtime.clear()
                for ev in self._done_events.values():
                    ev.set()
                self._done_events.clear()
                self._flush_lock_locked()
                changed = True
                reason = "all_released"
            else:
                slot_info = self._slots.get(slot_idx)
                if expected_task_id is not None and (slot_info is None or slot_info.get("task_id") != expected_task_id):
                    return "already_released"
                self._slots.pop(slot_idx, None)
                self._procs.pop(slot_idx, None)
                rt = self._runtime.pop(slot_idx, None)
                reason = str(rt.get("terminated_reason") or "") if rt is not None else "already_released"
                if (ev := self._done_events.pop(slot_idx, None)) is not None:
                    ev.set()
                self._flush_lock_locked()
                changed = True
        if changed:
            self._notify_change()
        return reason

    def terminate_active(self) -> None:
        with self._thread_lock:
            items = [
                (slot_idx, self._procs.get(slot_idx), self._slots.get(slot_idx, {}).get("task_id"),
                 self._slot_target_gap(self._runtime.get(slot_idx)))
                for slot_idx in list(self._slots.keys())
            ]
        for slot_idx, proc, task, target_gap in items:
            if proc is not None and proc.poll() is None:
                log(f"正在结束槽位 #{slot_idx} 关联的 agy 进程树（PID={proc.pid}, task={task}）...")
            self._kill_slot_tree(slot_idx, proc, target_gap)
        self.release(None)

    @property
    def active_tasks(self) -> list[str]:
        with self._thread_lock:
            return [str(i["task_id"]) for i in (self._read_external_active() + list(self._slots.values())) if i.get("task_id")]

    @property
    def active_task(self) -> str | None:
        tasks = self.active_tasks
        return ", ".join(tasks) if tasks else None

    @property
    def free_slots(self) -> int:
        with self._thread_lock:
            return max(0, self._max_slots - len(self._read_external_active()) - len(self._slots))

    def is_slot_active(self, slot_idx: int) -> bool:
        with self._thread_lock:
            if slot_idx in self._slots:
                return True
            return any(int(item.get("slot", 0) or 0) == slot_idx for item in self._read_external_active())

    def has_active_slots(self) -> bool:
        with self._thread_lock:
            return bool(self._slots) or bool(self._read_external_active())

    def active_slot_indices_above(self, limit: int) -> list[int]:
        """返回编号大于 limit 的活跃槽位（含本进程与外部锁记录）。"""
        with self._thread_lock:
            busy = {idx for idx in self._slots if idx > limit}
            for item in self._read_external_active():
                s_idx = int(item.get("slot", 0) or 0)
                if s_idx > limit:
                    busy.add(s_idx)
        return sorted(busy)

    def active_task_keys(self) -> set[tuple[str, str]]:
        """返回当前所有活跃槽位（含本进程与外部锁）正在攻关的 (problem, task_id) 集合。"""
        keys: set[tuple[str, str]] = set()
        with self._thread_lock:
            for item in list(self._slots.values()) + self._read_external_active():
                raw = str(item.get("task_id") or "").strip()
                if ":" in raw:
                    p, t = raw.split(":", 1)
                    if p and t:
                        keys.add((p, t))
            for rt in self._runtime.values():
                prob = str(rt.get("problem") or "").strip()
                for t in rt.get("task_ids") or ():
                    ts = str(t).strip()
                    if prob and ts:
                        keys.add((prob, ts))
        return keys

    def get_slots_snapshot(self, wait_timeout_seconds: int = DEFAULT_WAIT_TIMEOUT_SECONDS) -> list[dict[str, Any]]:
        """返回各槽位实时状态快照（含空闲槽位、Unix 时间戳、耗时、等待超时倒计时与外部进程槽位）。"""
        now_mono = time.monotonic()
        now_wall = time.time()
        server_now = round(now_wall, 3)
        with self._thread_lock:
            max_slots = self._max_slots
            local_slots = {k: dict(v) for k, v in self._slots.items()}
            local_rt = {k: dict(v) for k, v in self._runtime.items()}
            ext_items = self._read_external_active()

        ext_by_slot: dict[int, dict[str, Any]] = {}
        ext_extra: list[dict[str, Any]] = []
        for item in ext_items:
            s_idx = int(item.get("slot", 0) or 0)
            if s_idx > 0 and s_idx not in local_slots and s_idx not in ext_by_slot:
                ext_by_slot[s_idx] = item
            else:
                ext_extra.append(item)

        all_indices = sorted(set(range(1, max_slots + 1)) | set(local_slots.keys()) | set(ext_by_slot.keys()))
        result: list[dict[str, Any]] = []
        for idx in all_indices:
            if idx in local_slots:
                s = local_slots[idx]
                rt = local_rt.get(idx) or {}
                phase = str(rt.get("phase") or s.get("phase") or "working")
                if rt.get("terminating"):
                    phase = "terminating"
                started_mono = rt.get("started_mono")
                elapsed_s = round(max(0.0, now_mono - float(started_mono)), 1) if isinstance(started_mono, (int, float)) else 0.0
                started_wall = rt.get("started_wall_ts")
                started_ts = round(float(started_wall), 3) if isinstance(started_wall, (int, float)) else round(now_wall - elapsed_s, 3)
                ws_mono = rt.get("wait_started_mono")
                wait_elapsed_s = round(max(0.0, now_mono - float(ws_mono)), 1) if phase == "status_waiting" and isinstance(ws_mono, (int, float)) else None
                wait_remaining_s = (
                    round(max(0.0, float(wait_timeout_seconds) - wait_elapsed_s), 1)
                    if wait_elapsed_s is not None and wait_timeout_seconds > 0
                    else None
                )
                ws_wall = rt.get("wait_started_wall_ts")
                wait_started_ts = (
                    round(float(ws_wall), 3)
                    if phase == "status_waiting" and isinstance(ws_wall, (int, float))
                    else (round(now_wall - wait_elapsed_s, 3) if wait_elapsed_s is not None else None)
                )
                wait_deadline_ts = (
                    round(wait_started_ts + float(wait_timeout_seconds), 3)
                    if wait_started_ts is not None and wait_timeout_seconds > 0
                    else None
                )
                lf = rt.get("log_file")
                log_name = lf.name if isinstance(lf, Path) else (Path(str(lf)).name if lf else "")
                tids = list(rt.get("task_ids") or [])
                raw_tid = str(s.get("task_id") or "")
                lead_id = tids[0] if tids else (raw_tid.split(":", 1)[1] if ":" in raw_tid else raw_tid)
                result.append({
                    "slot": idx,
                    "status": phase,
                    "external": False,
                    "problem": str(rt.get("problem") or (raw_tid.split(":", 1)[0] if ":" in raw_tid else "")),
                    "task_id": lead_id,
                    "task_ids": tids,
                    "submitted_gap_id": str(rt.get("submitted_gap_id") or ""),
                    "submission_id": str(rt.get("submission_id") or ""),
                    "agy_pid": s.get("agy_pid"),
                    "agy_model": str(rt.get("agy_model") or ""),
                    "agy_effort": str(rt.get("agy_effort") or ""),
                    "fastpass_tag": str(rt.get("fastpass_tag") or ""),
                    "points": rt.get("candidate_points"),
                    "listed_points": rt.get("listed_points"),
                    "locked_points": rt.get("locked_points"),
                    "work_dir": str(rt.get("work_dir") or s.get("work_dir") or ""),
                    "started_at": str(s.get("started_at") or ""),
                    "started_ts": started_ts,
                    "elapsed_seconds": elapsed_s,
                    "wait_started_ts": wait_started_ts,
                    "wait_deadline_ts": wait_deadline_ts,
                    "wait_elapsed_seconds": wait_elapsed_s,
                    "wait_remaining_seconds": wait_remaining_s,
                    "server_now": server_now,
                    "log_file": log_name,
                    "terminating": bool(rt.get("terminating")),
                    "terminated_reason": str(rt.get("terminated_reason") or ""),
                })
            elif idx in ext_by_slot:
                ext = ext_by_slot[idx]
                raw_tid = str(ext.get("task_id") or "")
                ext_started_ts = ext.get("started_ts")
                if not isinstance(ext_started_ts, (int, float)) and ext.get("started_at"):
                    try:
                        ext_started_ts = datetime.strptime(str(ext["started_at"]), "%Y-%m-%d %H:%M:%S").timestamp()
                    except ValueError:
                        ext_started_ts = None
                ext_elapsed = round(max(0.0, now_wall - float(ext_started_ts)), 1) if isinstance(ext_started_ts, (int, float)) else None
                result.append({
                    "slot": idx,
                    "status": str(ext.get("phase") or "working"),
                    "external": True,
                    "problem": raw_tid.split(":", 1)[0] if ":" in raw_tid else "",
                    "task_id": raw_tid.split(":", 1)[1] if ":" in raw_tid else raw_tid,
                    "task_ids": [],
                    "submitted_gap_id": str(ext.get("submitted_gap_id") or ""),
                    "submission_id": "",
                    "agy_pid": ext.get("agy_pid"),
                    "agy_model": "",
                    "agy_effort": "",
                    "fastpass_tag": "",
                    "points": None,
                    "listed_points": None,
                    "locked_points": None,
                    "work_dir": str(ext.get("work_dir") or ""),
                    "started_at": str(ext.get("started_at") or ""),
                    "started_ts": round(float(ext_started_ts), 3) if isinstance(ext_started_ts, (int, float)) else None,
                    "elapsed_seconds": ext_elapsed,
                    "wait_started_ts": None,
                    "wait_deadline_ts": None,
                    "wait_elapsed_seconds": None,
                    "wait_remaining_seconds": None,
                    "server_now": server_now,
                    "log_file": "",
                    "terminating": False,
                    "terminated_reason": "",
                })
            else:
                result.append({
                    "slot": idx,
                    "status": "idle",
                    "external": False,
                    "problem": "",
                    "task_id": "",
                    "task_ids": [],
                    "submitted_gap_id": "",
                    "submission_id": "",
                    "agy_pid": None,
                    "agy_model": "",
                    "agy_effort": "",
                    "fastpass_tag": "",
                    "points": None,
                    "listed_points": None,
                    "locked_points": None,
                    "work_dir": "",
                    "started_at": "",
                    "started_ts": None,
                    "elapsed_seconds": 0.0,
                    "wait_started_ts": None,
                    "wait_deadline_ts": None,
                    "wait_elapsed_seconds": None,
                    "wait_remaining_seconds": None,
                    "server_now": server_now,
                    "log_file": "",
                    "terminating": False,
                    "terminated_reason": "",
                })
        return result


# ---------------------------------------------------------------------------
# Git 预热、Windows 兼容屏蔽与并行 Worktree 准备
# ---------------------------------------------------------------------------

def _resolve_git_dir(repo_dir: Path) -> Path | None:
    """解析标准仓库或 git worktree 对应的真实 .git 元数据目录。"""
    dot_git = repo_dir / ".git"
    if dot_git.is_dir():
        return dot_git
    if dot_git.is_file():
        try:
            first_line = dot_git.read_text(encoding="utf-8", errors="replace").splitlines()[0].strip()
            if first_line.lower().startswith("gitdir:"):
                raw = first_line.split(":", 1)[1].strip()
                if raw:
                    target = Path(raw)
                    return target if target.is_absolute() else (repo_dir / target).resolve()
        except Exception:
            return None
    return None


def _get_index_lock_path(repo_dir: Path) -> Path | None:
    git_dir = _resolve_git_dir(repo_dir)
    return (git_dir / "index.lock") if git_dir is not None else None


def _cleanup_stale_index_lock(repo_dir: Path, *, stale_after_seconds: float = 30.0) -> bool:
    """安全清理陈旧的 git index.lock（仅在超时陈旧且无活跃 git 进程持有文件句柄时删除）。"""
    lock_path = _get_index_lock_path(repo_dir)
    if lock_path is None or not lock_path.exists():
        return False
    try:
        st = lock_path.stat()
    except OSError:
        return False
    age_s = max(0.0, time.time() - st.st_mtime)
    if age_s < stale_after_seconds:
        return False
    try:
        lock_path.unlink()
        log(f"[Git自愈] 已清理陈旧索引锁 {lock_path}（残留 {age_s:.0f}s，大小 {st.st_size}B）")
        return True
    except FileNotFoundError:
        return True
    except PermissionError:
        # Windows 下若仍有活跃 git.exe 打开写入该文件，系统会拒绝 unlink，安全跳过绝不误删
        return False
    except OSError as exc:
        log(f"[Git自愈] 尝试清理索引锁 {lock_path} 失败: {exc}")
        return False


def _run_git_checkout_with_lock_recovery(
    slot_dir: Path,
    cmd: list[str],
    *,
    timeout: int,
    stale_after_seconds: float = 30.0,
) -> subprocess.CompletedProcess[str]:
    """执行 git checkout 命令；若撞上 index.lock，先尝试安全清理陈旧锁或短暂等待活锁释放后重试一次。"""
    proc = _run_cmd(cmd, timeout=timeout)
    if proc.returncode == 0:
        return proc
    err_text = f"{proc.stderr}\n{proc.stdout}".lower()
    if "index.lock" not in err_text:
        return proc

    recovered = _cleanup_stale_index_lock(slot_dir, stale_after_seconds=stale_after_seconds)
    if not recovered:
        lock_path = _get_index_lock_path(slot_dir)
        for wait_s in (0.6, 1.2):
            time.sleep(wait_s)
            if lock_path is None or not lock_path.exists():
                recovered = True
                break
            if _cleanup_stale_index_lock(slot_dir, stale_after_seconds=stale_after_seconds):
                recovered = True
                break
    if recovered:
        return _run_cmd(cmd, timeout=timeout)
    return proc


def mask_windows_case_collisions(repo_dir: Path) -> int:
    """Windows NTFS 下屏蔽上游大小写冲突路径，防止 submit 误报脏工作区；失败返回 -1。"""
    if os.name != "nt" or not (repo_dir / ".git").exists():
        return 0
    try:
        proc = _run_cmd(["git", "-C", str(repo_dir), "ls-files"], timeout=20)
        if proc.returncode != 0:
            return -1
        groups: dict[str, list[str]] = {}
        for rel in (ln.strip() for ln in proc.stdout.splitlines() if ln.strip()):
            groups.setdefault(rel.casefold(), []).append(rel)
        colliding = [p for paths in groups.values() if len(paths) > 1 for p in paths]
        if colliding:
            upd = _run_cmd(["git", "-C", str(repo_dir), "update-index", "--assume-unchanged", "--", *colliding], timeout=20)
            if upd.returncode != 0:
                return -1
        return len(colliding)
    except Exception:
        return -1


def _ensure_lake_packages_junction(slot_dir: Path) -> None:
    """将主仓库预编译 Mathlib .lake/packages 通过目录联接共享给独立 worktree。"""
    src_packages = WORK_DIR / "lean" / ".lake" / "packages"
    if not src_packages.is_dir():
        return
    dst_lake = slot_dir / "lean" / ".lake"
    dst_lake.mkdir(parents=True, exist_ok=True)
    dst_packages = dst_lake / "packages"
    if dst_packages.exists() or dst_packages.is_symlink():
        return
    if os.name == "nt":
        proc = _run_cmd(["cmd", "/c", "mklink", "/J", str(dst_packages), str(src_packages)], timeout=15)
        if proc.returncode != 0:
            raise RuntimeError(f"创建 .lake/packages 目录联接失败: {(proc.stderr or proc.stdout).strip()}")
    else:
        os.symlink(src_packages, dst_packages, target_is_directory=True)


def _git_short_rev(repo_dir: Path, rev: str) -> str:
    try:
        proc = _run_cmd(["git", "-C", str(repo_dir), "rev-parse", "--short", rev], timeout=10)
        return proc.stdout.strip() if proc.returncode == 0 else ""
    except Exception:
        return ""


def prewarm_git_origin(*, min_age_seconds: float = 0.0, nonblocking: bool = False, log_unchanged: bool = False) -> bool:
    """轻量级 `git fetch --no-tags origin main` 预热主仓库 origin/main（不触碰工作区）。"""
    global _LAST_GIT_FETCH_TS, _LAST_GIT_FETCH_WALL, _LAST_GIT_COST_S, _LAST_GIT_ERROR, _LAST_ORIGIN_MAIN_SHA
    if not (WORK_DIR / ".git").exists():
        return False
    if min_age_seconds > 0 and _LAST_GIT_FETCH_TS > 0 and (time.monotonic() - _LAST_GIT_FETCH_TS) < min_age_seconds:
        return True
    if not _GIT_WORKTREE_LOCK.acquire(blocking=not nonblocking):
        return False
    try:
        if min_age_seconds > 0 and _LAST_GIT_FETCH_TS > 0 and (time.monotonic() - _LAST_GIT_FETCH_TS) < min_age_seconds:
            return True
        old_sha = _git_short_rev(WORK_DIR, "origin/main")
        t0 = time.monotonic()
        proc = _run_cmd(["git", "-C", str(WORK_DIR), "fetch", "--no-tags", "origin", "main"], timeout=45)
        cost = time.monotonic() - t0
        if proc.returncode != 0:
            err = ((proc.stderr or proc.stdout).strip().splitlines() or ["unknown error"])[0]
            _LAST_GIT_ERROR = err
            _LAST_GIT_COST_S = round(cost, 2)
            log(f"[Git预热] fetch origin main 失败（耗时 {cost:.1f}s）: {err}")
            return False
        new_sha = _git_short_rev(WORK_DIR, "origin/main")
        first_run = _LAST_GIT_FETCH_TS == 0.0
        _LAST_GIT_FETCH_TS = time.monotonic()
        _LAST_GIT_FETCH_WALL = now_str()
        _LAST_GIT_COST_S = round(cost, 2)
        _LAST_GIT_ERROR = ""
        if new_sha:
            _LAST_ORIGIN_MAIN_SHA = new_sha
        if new_sha and old_sha and new_sha != old_sha:
            log(f"[Git预热] origin/main 已更新: {old_sha} -> {new_sha}（耗时 {cost:.1f}s）")
        elif first_run or log_unchanged:
            log(f"[Git预热] origin/main 已就绪: {new_sha or 'unknown'}（耗时 {cost:.1f}s）")
        return True
    except Exception as exc:
        _LAST_GIT_ERROR = str(exc)
        log(f"[Git预热] 异常（忽略并在下轮重试）: {exc}")
        return False
    finally:
        _GIT_WORKTREE_LOCK.release()


def trigger_git_prewarm_async(
    min_age_seconds: float,
    *,
    on_ready: Callable[[], None] | None = None,
    on_done: Callable[[bool], None] | None = None,
    log_unchanged: bool = False,
) -> bool:
    global _GIT_PREWARM_RUNNING
    if min_age_seconds <= 0:
        return False
    with _GIT_PREWARM_STATE_LOCK:
        if _GIT_PREWARM_RUNNING or (_LAST_GIT_FETCH_TS > 0 and (time.monotonic() - _LAST_GIT_FETCH_TS) < min_age_seconds):
            return False
        _GIT_PREWARM_RUNNING = True

    def _worker() -> None:
        global _GIT_PREWARM_RUNNING
        ok = False
        try:
            ok = prewarm_git_origin(min_age_seconds=min_age_seconds, nonblocking=True, log_unchanged=log_unchanged)
            if ok and on_ready is not None:
                try:
                    on_ready()
                except Exception as exc:
                    log(f"[槽位预热] 回调异常（忽略）: {exc}")
        finally:
            with _GIT_PREWARM_STATE_LOCK:
                _GIT_PREWARM_RUNNING = False
            if on_done is not None:
                try:
                    on_done(ok)
                except Exception:
                    pass

    threading.Thread(target=_worker, daemon=True, name="git-prewarm").start()
    return True


def trigger_lean_warmup_async(
    min_age_seconds: float,
    *,
    is_busy_fn: Callable[[], bool] | None = None,
    on_done: Callable[[bool], None] | None = None,
    log_always: bool = False,
) -> bool:
    """在空闲期后台执行一次 fast_check.py --warmup，保持 lean.exe 与高频 Mathlib .olean 驻留 OS 页缓存。"""
    global _LEAN_WARMUP_RUNNING
    if min_age_seconds <= 0 or not FAST_CHECK_SCRIPT.is_file() or not (WORK_DIR / "lean" / "lean-toolchain").is_file():
        return False
    if is_busy_fn is not None and is_busy_fn():
        return False
    with _LEAN_WARMUP_STATE_LOCK:
        if _LEAN_WARMUP_RUNNING or (_LAST_LEAN_WARMUP_TS > 0 and (time.monotonic() - _LAST_LEAN_WARMUP_TS) < min_age_seconds):
            return False
        _LEAN_WARMUP_RUNNING = True

    def _worker() -> None:
        global _LEAN_WARMUP_RUNNING, _LAST_LEAN_WARMUP_TS, _LAST_LEAN_WARMUP_WALL, _LAST_LEAN_COST_S, _LAST_LEAN_ERROR
        ok = False
        try:
            if is_busy_fn is not None and is_busy_fn():
                return
            t0 = time.monotonic()
            proc = _run_cmd(
                [_cli_python_executable(), str(FAST_CHECK_SCRIPT), "--warmup", "--repo", str(WORK_DIR)],
                timeout=120,
                cwd=SCRIPT_DIR,
            )
            cost = time.monotonic() - t0
            _LAST_LEAN_COST_S = round(cost, 2)
            if proc.returncode == 0:
                first_run = _LAST_LEAN_WARMUP_TS == 0.0
                _LAST_LEAN_WARMUP_TS = time.monotonic()
                _LAST_LEAN_WARMUP_WALL = now_str()
                _LAST_LEAN_ERROR = ""
                ok = True
                if first_run or log_always:
                    log(f"[Lean预热] 核心 Mathlib 页缓存已就绪（耗时 {cost:.1f}s）")
            else:
                err = ((proc.stderr or proc.stdout).strip().splitlines() or ["unknown error"])[0]
                _LAST_LEAN_ERROR = err
                log(f"[Lean预热] 预热失败（耗时 {cost:.1f}s，忽略）: {err}")
        except Exception as exc:
            _LAST_LEAN_ERROR = str(exc)
            log(f"[Lean预热] 异常（忽略）: {exc}")
        finally:
            with _LEAN_WARMUP_STATE_LOCK:
                _LEAN_WARMUP_RUNNING = False
            if on_done is not None:
                try:
                    on_done(ok)
                except Exception:
                    pass

    threading.Thread(target=_worker, daemon=True, name="lean-cache-warmup").start()
    return True


def get_prewarm_status() -> dict[str, Any]:
    """返回 Git 与 Lean 双预热引擎的结构化实时状态。"""
    now_mono = time.monotonic()
    with _GIT_PREWARM_STATE_LOCK:
        git_running = _GIT_PREWARM_RUNNING
    with _LEAN_WARMUP_STATE_LOCK:
        lean_running = _LEAN_WARMUP_RUNNING
    git_age = round(max(0.0, now_mono - _LAST_GIT_FETCH_TS), 1) if _LAST_GIT_FETCH_TS > 0 else None
    lean_age = round(max(0.0, now_mono - _LAST_LEAN_WARMUP_TS), 1) if _LAST_LEAN_WARMUP_TS > 0 else None
    return {
        "git": {
            "running": git_running,
            "sha": _LAST_ORIGIN_MAIN_SHA,
            "last_at": _LAST_GIT_FETCH_WALL,
            "age_seconds": git_age,
            "last_cost_seconds": _LAST_GIT_COST_S if _LAST_GIT_FETCH_WALL or _LAST_GIT_ERROR else None,
            "last_error": _LAST_GIT_ERROR,
            "hint": get_git_prewarm_hint(),
            "ready_slots": {str(k): v for k, v in sorted(_SLOT_READY_SHA.items())},
        },
        "lean": {
            "running": lean_running,
            "last_at": _LAST_LEAN_WARMUP_WALL,
            "age_seconds": lean_age,
            "last_cost_seconds": _LAST_LEAN_COST_S if _LAST_LEAN_WARMUP_WALL or _LAST_LEAN_ERROR else None,
            "last_error": _LAST_LEAN_ERROR,
        },
    }


def get_git_prewarm_hint() -> str:
    if _LAST_GIT_FETCH_TS <= 0:
        return "如需同步请仅用 git fetch --no-tags origin main"
    age = max(0, int(time.monotonic() - _LAST_GIT_FETCH_TS))
    sha_part = f" {_LAST_ORIGIN_MAIN_SHA}" if _LAST_ORIGIN_MAIN_SHA else ""
    return f"已于 {age}s 前后台预热至{sha_part}，可直接切分支无需重复全量 git fetch origin"


def _sync_slot_worktree_locked(
    slot_idx: int,
    *,
    branch_name: str | None = None,
    allow_fetch: bool = True,
) -> Path:
    """在持有 _GIT_WORKTREE_LOCK 下同步单个槽位 worktree；命中热槽位时走秒级快路径。"""
    global _LAST_GIT_FETCH_TS, _LAST_ORIGIN_MAIN_SHA
    slot_dir = WORKTREES_DIR / f"slot-{slot_idx}"
    WORKTREES_DIR.mkdir(parents=True, exist_ok=True)
    if allow_fetch and (_LAST_GIT_FETCH_TS <= 0 or (time.monotonic() - _LAST_GIT_FETCH_TS) > 120):
        fetch_proc = _run_cmd(["git", "-C", str(WORK_DIR), "fetch", "--no-tags", "origin", "main"], timeout=45)
        if fetch_proc.returncode == 0:
            _LAST_GIT_FETCH_TS = time.monotonic()
            if sha := _git_short_rev(WORK_DIR, "origin/main"):
                _LAST_ORIGIN_MAIN_SHA = sha
        else:
            log(f"警告：槽位 #{slot_idx} git fetch origin main 失败，将使用本地现有 origin/main")

    cur_sha = _LAST_ORIGIN_MAIN_SHA or _git_short_rev(WORK_DIR, "origin/main")
    if cur_sha:
        _LAST_ORIGIN_MAIN_SHA = cur_sha

    # 入口自愈：在持有 _GIT_WORKTREE_LOCK 且槽位非活跃时，先清理残留的陈旧 index.lock
    if (slot_dir / ".git").exists():
        _cleanup_stale_index_lock(slot_dir, stale_after_seconds=30.0)
    idx_lock = _get_index_lock_path(slot_dir)
    has_idx_lock = bool(idx_lock and idx_lock.exists())

    # 热槽位快路径：已预建、无残留索引锁、已同步到最新 origin/main 且工作区干净，直接切分支（<0.3s）
    if (
        cur_sha
        and not has_idx_lock
        and (slot_dir / ".git").exists()
        and _SLOT_READY_SHA.get(slot_idx) == cur_sha
        and (slot_dir / "lean" / ".lake" / "packages").exists()
    ):
        if branch_name:
            sw = _run_git_checkout_with_lock_recovery(
                slot_dir,
                ["git", "-C", str(slot_dir), "checkout", "-B", branch_name, "origin/main"],
                timeout=30,
            )
            if sw.returncode == 0:
                _SLOT_READY_SHA.pop(slot_idx, None)
                return slot_dir
            # 快路径异常则回退完整同步
        else:
            return slot_dir

    if not (slot_dir / ".git").exists():
        if slot_dir.exists():
            shutil.rmtree(slot_dir, ignore_errors=True)
        _run_cmd(["git", "-C", str(WORK_DIR), "worktree", "prune"], timeout=20)
        add_proc = _run_cmd(
            ["git", "-C", str(WORK_DIR), "worktree", "add", "--detach", str(slot_dir), "origin/main"],
            timeout=90,
        )
        if add_proc.returncode != 0:
            _SLOT_READY_SHA.pop(slot_idx, None)
            raise RuntimeError(f"创建独立 worktree {slot_dir} 失败: {(add_proc.stderr or add_proc.stdout).strip()}")
        _SLOT_MASKED_SHA.pop(slot_idx, None)
    else:
        det = _run_git_checkout_with_lock_recovery(
            slot_dir,
            ["git", "-C", str(slot_dir), "checkout", "--force", "--detach", "origin/main"],
            timeout=45,
        )
        if det.returncode != 0:
            _SLOT_READY_SHA.pop(slot_idx, None)
            raise RuntimeError(f"槽位 #{slot_idx} 重置至 origin/main 失败: {(det.stderr or det.stdout).strip()}")
        _run_cmd(["git", "-C", str(slot_dir), "clean", "-fd", "lean/Conjectures"], timeout=30)

    _ensure_lake_packages_junction(slot_dir)
    if not cur_sha or _SLOT_MASKED_SHA.get(slot_idx) != cur_sha:
        masked_cnt = mask_windows_case_collisions(slot_dir)
        if cur_sha and masked_cnt >= 0:
            _SLOT_MASKED_SHA[slot_idx] = cur_sha

    if branch_name:
        sw = _run_git_checkout_with_lock_recovery(
            slot_dir,
            ["git", "-C", str(slot_dir), "checkout", "-B", branch_name, "origin/main"],
            timeout=30,
        )
        if sw.returncode != 0:
            _SLOT_READY_SHA.pop(slot_idx, None)
            raise RuntimeError(f"槽位 #{slot_idx} 切换分支 {branch_name} 失败: {(sw.stderr or sw.stdout).strip()}")
        _SLOT_READY_SHA.pop(slot_idx, None)
    elif cur_sha:
        _SLOT_READY_SHA[slot_idx] = cur_sha
    return slot_dir


def prepare_slot_worktree(slot_idx: int, *, branch_name: str | None = None) -> Path:
    """为并行槽位准备独立的 git worktree（热槽位直通 + 可选直接切好目标分支）。"""
    with _GIT_WORKTREE_LOCK:
        return _sync_slot_worktree_locked(slot_idx, branch_name=branch_name, allow_fetch=True)


def prewarm_idle_slot_worktrees(
    max_slots: int,
    guard: AgyConcurrencyGuard,
    *,
    only_slots: list[int] | None = None,
) -> None:
    """后台预热当前空闲的并行 worktree 至最新 origin/main，严禁触碰任何活跃槽位。"""
    targets = only_slots if only_slots is not None else list(range(1, max_slots + 1))
    for slot_idx in targets:
        if guard.is_slot_active(slot_idx):
            continue
        if not _GIT_WORKTREE_LOCK.acquire(blocking=False):
            return
        try:
            if guard.is_slot_active(slot_idx):
                continue
            cur_sha = _LAST_ORIGIN_MAIN_SHA or _git_short_rev(WORK_DIR, "origin/main")
            slot_dir = WORKTREES_DIR / f"slot-{slot_idx}"
            idx_lock = _get_index_lock_path(slot_dir)
            if (
                cur_sha
                and not (idx_lock and idx_lock.exists())
                and (slot_dir / ".git").exists()
                and _SLOT_READY_SHA.get(slot_idx) == cur_sha
                and (slot_dir / "lean" / ".lake" / "packages").exists()
            ):
                continue
            _sync_slot_worktree_locked(slot_idx, branch_name=None, allow_fetch=False)
        except Exception as exc:
            log(f"[槽位预热] 槽位 #{slot_idx} 预热异常（忽略）: {exc}")
        finally:
            _GIT_WORKTREE_LOCK.release()


def trigger_idle_slots_prewarm_async(
    max_slots: int,
    guard: AgyConcurrencyGuard,
    *,
    only_slots: list[int] | None = None,
    on_done: Callable[[], None] | None = None,
) -> None:
    def _runner() -> None:
        try:
            prewarm_idle_slot_worktrees(max_slots, guard, only_slots=only_slots)
        finally:
            if on_done is not None:
                try:
                    on_done()
                except Exception:
                    pass

    threading.Thread(
        target=_runner,
        daemon=True,
        name="slot-worktree-prewarm",
    ).start()


# ---------------------------------------------------------------------------
# 基线持久化、CLI 封装与两层候选预筛
# ---------------------------------------------------------------------------

def load_seen_state(path: Path) -> dict[str, set[str]]:
    if not path.is_file():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(by_problem := data.get("seen_by_problem"), dict):
            return {str(p): {str(x) for x in ids} for p, ids in by_problem.items() if isinstance(ids, list)}
        if isinstance(legacy_ids := data.get("seen_ids"), list):
            return {str(data.get("problem") or "goldbach"): {str(x) for x in legacy_ids}}
    except (OSError, ValueError) as exc:
        log(f"警告：读取历史记录 {path.name} 失败，将重新建立基线（{exc}）")
    return {}


def save_seen_state(path: Path, seen_by_problem: dict[str, set[str]], mode: str) -> None:
    counts = {prob: len(ids) for prob, ids in sorted(seen_by_problem.items())}
    _atomic_write_json(
        path,
        {
            "mode": mode,
            "updated_at": now_str(),
            "total_count": sum(counts.values()),
            "counts": counts,
            "seen_by_problem": {prob: sorted(ids) for prob, ids in sorted(seen_by_problem.items())},
        },
    )


def _truncate_error_summary(text: str, max_chars: int = 200) -> str:
    """将多行或超长 CLI 错误输出压缩为单行短摘要（上限默认 200 字符），杜绝上百行 JSON 刷屏。"""
    cleaned = re.sub(r"\s+", " ", str(text or "").strip())
    if len(cleaned) <= max_chars:
        return cleaned
    return cleaned[: max(1, max_chars - 3)].rstrip() + "..."


def run_goldbach_cli(cli_args: list[str], site: str, timeout: int = 60, cwd: Path | None = None) -> dict[str, Any]:
    proc = _run_cmd([_cli_python_executable(), str(CLI_SCRIPT), *cli_args], timeout=timeout, cwd=cwd, env=build_cli_env(site))
    if proc.returncode != 0:
        stdout_raw = (proc.stdout or "").strip()
        if stdout_raw:
            try:
                parsed = json.loads(stdout_raw)
                if isinstance(parsed, dict) and not parsed.get("error"):
                    cmd_preview = " ".join(str(x) for x in cli_args[:3])
                    log(
                        f"[CLI容错] {cmd_preview} 非零退出 (exit={proc.returncode})，"
                        f"但已捕获完整合法 JSON 输出，已宽容采用。"
                    )
                    return parsed
            except Exception:
                pass
        err_src = (proc.stderr or "").strip() or stdout_raw or f"exit={proc.returncode}"
        raise RuntimeError(f"CLI 执行失败 (exit={proc.returncode}): {_truncate_error_summary(err_src, 200)}")
    return json.loads(proc.stdout)


def parse_semver(version: str) -> tuple[int, ...]:
    """解析语义化版本号（兼容前导 v/V、补丁位与预发布后缀），提取纯数字段元组。"""
    raw = str(version or "").strip()
    if raw.lower().startswith("v"):
        raw = raw[1:]
    core = re.split(r"[-+]", raw, maxsplit=1)[0]
    nums: list[int] = []
    for part in core.split("."):
        m = re.match(r"^(\d+)", part.strip())
        if not m:
            break
        nums.append(int(m.group(1)))
    while len(nums) < 3:
        nums.append(0)
    return tuple(nums)


def is_newer_version(latest: str, current: str = APP_VERSION) -> bool:
    """按语义化版本号判断 latest 是否严格高于 current。"""
    if not str(latest or "").strip():
        return False
    lt = parse_semver(latest)
    ct = parse_semver(current)
    max_len = max(len(lt), len(ct))
    lt_pad = lt + (0,) * (max_len - len(lt))
    ct_pad = ct + (0,) * (max_len - len(ct))
    return lt_pad > ct_pad


def resolve_github_repo(override: str | None = None) -> str:
    val = str(override or os.environ.get("GOLDBACH_WATCH_GITHUB_REPO") or GITHUB_REPO or DEFAULT_GITHUB_REPO).strip()
    return val or DEFAULT_GITHUB_REPO


def check_github_latest_release(
    repo: str | None = None,
    *,
    current_version: str = APP_VERSION,
    timeout: int = 8,
) -> dict[str, Any]:
    """通过标准库 urllib 请求 GitHub Releases API 检测新版本（断网/限流/无发布时优雅降级）。"""
    eff_repo = resolve_github_repo(repo)
    cur_clean = str(current_version or APP_VERSION).lstrip("vV")
    base_res: dict[str, Any] = {
        "ok": False,
        "checked": True,
        "has_update": False,
        "current_version": cur_clean,
        "latest_version": "",
        "release_notes": "",
        "html_url": f"https://github.com/{eff_repo}/releases",
        "zip_url": "",
        "repo": eff_repo,
        "published_at": "",
        "checked_at": now_str(),
        "checked_ts": time.time(),
        "error": "",
    }
    api_url = f"https://api.github.com/repos/{eff_repo}/releases/latest"
    req = urllib.request.Request(
        api_url,
        headers={
            "User-Agent": f"Goldbach-Watch-Console/{cur_clean}",
            "Accept": "application/vnd.github+json",
        },
        method="GET",
    )
    try:
        with urllib.request.urlopen(req, timeout=max(2, int(timeout))) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
        data = json.loads(raw)
        if not isinstance(data, dict):
            base_res["error"] = "GitHub 返回格式异常"
            return base_res
        tag = str(data.get("tag_name") or "").strip()
        latest_clean = tag.lstrip("vV")
        zip_url = str(data.get("zipball_url") or "").strip()
        if not zip_url and tag:
            zip_url = f"https://github.com/{eff_repo}/archive/refs/tags/{tag}.zip"
        base_res.update({
            "ok": True,
            "has_update": is_newer_version(latest_clean, cur_clean),
            "latest_version": latest_clean,
            "tag_name": tag,
            "release_name": str(data.get("name") or tag or ""),
            "release_notes": str(data.get("body") or "").strip(),
            "html_url": str(data.get("html_url") or base_res["html_url"]),
            "zip_url": zip_url,
            "published_at": str(data.get("published_at") or ""),
            "error": "",
        })
        return base_res
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            base_res["error"] = "仓库暂无已发布的 Release"
        elif exc.code == 403:
            base_res["error"] = "GitHub API 触发速率限制，请稍后重试"
        else:
            base_res["error"] = f"GitHub API 返回 HTTP {exc.code}"
        return base_res
    except Exception as exc:
        base_res["error"] = _truncate_error_summary(f"检查更新失败：{exc}", 160)
        return base_res


def extract_whitelisted_update_zip(
    zip_path: Path,
    staging_dir: Path,
    whitelist: tuple[str, ...] = UPDATE_WHITELIST_FILES,
) -> dict[str, Path]:
    """校验更新压缩包完整性，并严格按白名单提取仓库根目录下的核心文件（严防路径穿越与误触用户数据）。"""
    if not zip_path.is_file() or not zipfile.is_zipfile(zip_path):
        raise ValueError("下载的更新包不是有效的 Zip 文件")
    allowed = set(whitelist)
    staging_dir.mkdir(parents=True, exist_ok=True)
    staged: dict[str, Path] = {}

    with zipfile.ZipFile(zip_path, "r") as zf:
        bad_member = zf.testzip()
        if bad_member is not None:
            raise ValueError(f"更新压缩包完整性校验失败（损坏成员：{bad_member}）")
        infos = [info for info in zf.infolist() if not info.is_dir()]
        if not infos:
            raise ValueError("更新压缩包内容为空")

        # 识别 GitHub zipball / archive 的单顶层目录前缀（如 owner-repo-sha/）
        norm_entries: list[tuple[zipfile.ZipInfo, list[str]]] = []
        top_dirs: set[str] = set()
        has_root_file = False
        for info in infos:
            parts = [p for p in info.filename.replace("\\", "/").split("/") if p]
            if not parts or any(p in (".", "..") for p in parts):
                continue
            norm_entries.append((info, parts))
            if len(parts) == 1:
                has_root_file = True
            else:
                top_dirs.add(parts[0])
        strip_prefix = (len(top_dirs) == 1 and not has_root_file)

        for info, parts in norm_entries:
            rel_parts = parts[1:] if strip_prefix else parts
            # 严格仅匹配仓库根目录下的白名单文件，不接受任意子目录文件
            if len(rel_parts) != 1:
                continue
            fname = rel_parts[0]
            if fname not in allowed:
                continue
            data = zf.read(info)
            dest = staging_dir / fname
            dest.write_bytes(data)
            staged[fname] = dest

    missing_core = [f for f in UPDATE_CORE_REQUIRED_FILES if f not in staged]
    if missing_core:
        raise ValueError(f"更新包缺少必需核心文件：{', '.join(missing_core)}")
    return staged


def apply_staged_update_files(
    staged_files: dict[str, Path],
    target_dir: Path,
    backup_dir: Path,
    whitelist: tuple[str, ...] = UPDATE_WHITELIST_FILES,
) -> tuple[list[str], Path]:
    """备份现有核心文件至 backup_dir/<timestamp>/，并严格仅覆盖白名单文件，绝不触碰任何用户配置/日志/工作区。"""
    allowed = set(whitelist)
    stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    snap_backup_dir = backup_dir / stamp
    snap_backup_dir.mkdir(parents=True, exist_ok=True)

    updated: list[str] = []
    for fname in whitelist:
        if fname not in allowed or fname not in staged_files:
            continue
        src = Path(staged_files[fname])
        if not src.is_file():
            continue
        dst = target_dir / fname
        if dst.is_file():
            shutil.copy2(dst, snap_backup_dir / fname)
        tmp_dst = target_dir / f".{fname}.updating.tmp"
        shutil.copy2(src, tmp_dst)
        os.replace(tmp_dst, dst)
        updated.append(fname)
    return updated, snap_backup_dir


def _windowless_python_executable() -> str:
    """Windows 下优先解析同目录 pythonw.exe，用于静默无感热更新重启脚本。"""
    exe = Path(sys.executable)
    if os.name == "nt":
        pyw = exe.with_name("pythonw.exe")
        if pyw.is_file():
            return str(pyw)
        found = shutil.which("pythonw.exe")
        if found and "\\microsoft\\windowsapps\\" not in found.lower():
            return found
    return str(exe)


def _spawn_silent_updater_and_restart(
    *,
    staging_dir: Path,
    target_dir: Path,
    backup_dir: Path,
    old_pid: int,
    port: int,
    whitelist: tuple[str, ...] = UPDATE_WHITELIST_FILES,
) -> None:
    """拉起独立静默 pythonw.exe 微型脚本：等待旧服务释放端口 -> 备份并覆盖白名单文件 -> 同端口静默重启。"""
    helper_script = staging_dir / "_apply_update_restart.py"
    cfg_payload = {
        "staging_dir": str(staging_dir),
        "target_dir": str(target_dir),
        "backup_dir": str(backup_dir),
        "old_pid": int(old_pid),
        "port": int(port),
        "whitelist": list(whitelist),
    }
    cfg_path = staging_dir / "_update_plan.json"
    cfg_path.write_text(json.dumps(cfg_payload, ensure_ascii=False), encoding="utf-8")

    script_src = r'''from __future__ import annotations
import datetime
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import time

plan_path = Path(sys.argv[1])
plan = json.loads(plan_path.read_text(encoding="utf-8"))
staging_dir = Path(plan["staging_dir"])
target_dir = Path(plan["target_dir"])
backup_dir = Path(plan["backup_dir"])
port = int(plan["port"])
whitelist = [str(x) for x in plan["whitelist"]]

def port_is_free(p: int) -> bool:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.settimeout(0.3)
        return s.connect_ex(("127.0.0.1", p)) != 0

deadline = time.time() + 25.0
while time.time() < deadline:
    if port_is_free(port):
        break
    time.sleep(0.3)
time.sleep(0.4)

stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
snap_dir = backup_dir / stamp
snap_dir.mkdir(parents=True, exist_ok=True)

for fname in whitelist:
    src = staging_dir / fname
    if not src.is_file():
        continue
    dst = target_dir / fname
    for attempt in range(8):
        try:
            if dst.is_file():
                shutil.copy2(dst, snap_dir / fname)
            tmp = target_dir / f".{fname}.updating.tmp"
            shutil.copy2(src, tmp)
            os.replace(tmp, dst)
            break
        except OSError:
            time.sleep(0.35)

web_script = target_dir / "web_server.py"
kwargs = {"cwd": str(target_dir), "stdin": subprocess.DEVNULL, "stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
if os.name == "nt":
    si = subprocess.STARTUPINFO()
    si.dwFlags |= getattr(subprocess, "STARTF_USESHOWWINDOW", 0)
    si.wShowWindow = getattr(subprocess, "SW_HIDE", 0)
    kwargs["startupinfo"] = si
    kwargs["creationflags"] = getattr(subprocess, "CREATE_NO_WINDOW", 0)

subprocess.Popen([sys.executable, str(web_script), "--port", str(port), "--no-browser"], **kwargs)
try:
    shutil.rmtree(staging_dir, ignore_errors=True)
except Exception:
    pass
'''
    helper_script.write_text(script_src, encoding="utf-8")
    py_exe = _windowless_python_executable()
    popen_kw: dict[str, Any] = {
        "cwd": str(staging_dir),
        "stdin": subprocess.DEVNULL,
        "stdout": subprocess.DEVNULL,
        "stderr": subprocess.DEVNULL,
        **_hidden_subprocess_kwargs(),
    }
    subprocess.Popen([py_exe, str(helper_script), str(cfg_path)], **popen_kw)


def _extract_bilingual(val: Any) -> tuple[str, str]:
    if isinstance(val, dict):
        return str(val.get("zh") or ""), str(val.get("en") or "")
    return str(val or ""), ""


def match_exact_fastpass_difficulty_tag(gap: dict[str, Any]) -> str | None:
    """严格判断题面（plain_statement）是否完全匹配“难度：简单/中等/困难”，命中则返回对应标签。"""
    texts = _extract_bilingual(gap.get("plain_statement"))
    return next((tag for tag in FASTPASS_DIFFICULTY_EXACT_TAGS if any(tag in t for t in texts)), None)


_ZH_DIFFICULTY_TAG_RE = re.compile(r"难度\s*[：:]\s*(简单|中等|困难)")


def match_exact_zh_difficulty_tag(gap: dict[str, Any]) -> str | None:
    """仅在中文题面正文中匹配 难度：简单 / 难度：中等 / 难度：困难（兼容全/半角冒号及空格，排除极难/研究级/纯英文）。"""
    ps = gap.get("plain_statement")
    if isinstance(ps, dict):
        zh_text = str(ps.get("zh") or "")
    elif isinstance(ps, str):
        zh_text = ps
    else:
        zh_text = ""
    if not zh_text and isinstance(gap.get("plain_zh"), str):
        zh_text = str(gap.get("plain_zh") or "")
    if not zh_text:
        return None
    m = _ZH_DIFFICULTY_TAG_RE.search(zh_text)
    return f"难度：{m.group(1)}" if m else None


def _extract_pending_verifications(gap: dict[str, Any] | None, live_meta: dict[str, Any] | None = None) -> int | None:
    """安全提取 pending_verifications 数值（优先取实时元数据，其次取 gap 字段）。"""
    for src in (live_meta, gap):
        if not isinstance(src, dict):
            continue
        val = src.get("pending_verifications")
        if isinstance(val, bool):
            continue
        if isinstance(val, int):
            return val
        if isinstance(val, str) and val.strip().isdigit():
            return int(val.strip())
    return None


def _build_prepare_snapshot(gap: dict[str, Any], template: str = "") -> dict[str, Any]:
    """提炼预筛已获取的冻结命题与模板快照，供直接注入 agy 提示词，消除重复 prepare 冷启动。"""
    plain_zh, plain_en = _extract_bilingual(gap.get("plain_statement"))
    brief_zh, brief_en = _extract_bilingual(gap.get("brief"))
    return {
        "id": str(gap.get("id") or ""),
        "file": str(gap.get("file") or ""),
        "module": str(gap.get("module") or ""),
        "depends_on": [str(x) for x in (gap.get("depends_on") or []) if x],
        "imports": [str(x) for x in (gap.get("imports") or []) if x],
        "statement": str(gap.get("statement") or ""),
        "template": template or str(gap.get("_prepare_template") or ""),
        "plain_zh": plain_zh or plain_en,
        "brief_zh": brief_zh or brief_en,
    }


_UNREADY_READINESS_VALUES = frozenset({"deps_incomplete", "blocked", "not_ready", "unready", "waiting_deps"})


def fetch_catalogue_proved_ids(problem: str, site: str) -> set[str] | None:
    """无黑框查询研究台 catalogue-status 获取已证完引理 ID 集合（失败返回 None）。"""
    try:
        data = run_goldbach_cli(["catalogue-status", "--problem", problem], site=site, timeout=25, cwd=WORK_DIR)
    except Exception:
        return None
    gaps = data.get("gaps")
    if not isinstance(gaps, list):
        return None
    return {str(g["id"]) for g in gaps if isinstance(g, dict) and g.get("id") and g.get("proved")}


def _extract_dep_ids(gap: dict[str, Any], live_meta: dict[str, Any] | None = None) -> list[str]:
    """统一提取题目声明的前置依赖 ID 列表（兼容 depends_on / prerequisites）。"""
    lm = live_meta or {}
    out: list[str] = []
    seen: set[str] = set()
    for src in (gap, lm):
        for key in ("depends_on", "prerequisites"):
            val = src.get(key)
            if isinstance(val, list):
                for item in val:
                    dep_id = str(item.get("id") if isinstance(item, dict) else item or "").strip()
                    if dep_id and dep_id not in seen:
                        seen.add(dep_id)
                        out.append(dep_id)
    return out


def check_unproved_dependencies(
    gap: dict[str, Any],
    live_meta: dict[str, Any] | None = None,
    proved_ids: set[str] | None = None,
) -> str | None:
    """严格检查前置依赖是否全部证完（适用于所有题目，包括困难/中等/简单直通）；未证完返回清晰原因，已证完返回 None。"""
    lm = live_meta or {}
    # 1. 平台 DAG 就绪标志 readiness（tasks --compact / v3 tasks 字段）
    for src in (lm, gap):
        readiness = str(src.get("readiness") or "").strip().lower()
        if readiness in _UNREADY_READINESS_VALUES or (readiness and readiness != "ready" and "dep" in readiness):
            return f"前置依赖未证完(readiness={readiness})"
        for bool_key in ("deps_proved", "dependencies_proved", "deps_ready"):
            if src.get(bool_key) is False:
                return f"前置依赖未证完({bool_key}=false)"
        for list_key in ("unproved_dependencies", "open_dependencies", "missing_dependencies", "blocked_by"):
            raw_list = src.get(list_key)
            if isinstance(raw_list, list) and raw_list:
                names = [str(x.get("id") if isinstance(x, dict) else x) for x in raw_list if x]
                if names:
                    return f"前置依赖未证完({', '.join(names[:3])})"
        dep_objs = src.get("dependencies")
        if isinstance(dep_objs, list) and dep_objs:
            unproved_objs: list[str] = []
            for d in dep_objs:
                if isinstance(d, dict):
                    st = str(d.get("status") or "").strip().lower()
                    if d.get("proved") is False or (st and st not in _CLOSED_TASK_STATUSES):
                        unproved_objs.append(str(d.get("id") or d.get("name") or "?"))
            if unproved_objs:
                return f"前置依赖未证完({', '.join(unproved_objs[:3])})"

    # 2. 基于 depends_on / prerequisites 与研究台已证集合 proved_ids 逐项核验
    deps = _extract_dep_ids(gap, lm)
    if deps and proved_ids is not None:
        if unproved := [d for d in deps if d not in proved_ids]:
            return f"前置依赖未证完({', '.join(unproved[:3])})"
    return None


def evaluate_gap_prefilter(
    gap: dict[str, Any],
    *,
    proved_ids: set[str] | None = None,
    allow_research: bool = False,
    allow_target: bool = False,
    allow_pending: bool = False,
    max_points: int | None = None,
    live_points: int | None = None,
    live_meta: dict[str, Any] | None = None,
) -> tuple[bool, str]:
    """根据 prepare 返回的 gap 元数据与实时积分判断是否值得唤醒通知 / agy。"""
    lm = live_meta or {}
    # 绝对最高优先级（高于难度标签直通）：已关闭、已有待核验提交、或前置依赖未证完一律拦截
    status_str = str(gap.get("status") or lm.get("status") or "").strip().lower()
    if status_str in ("closed", "proved", "resolved"):
        return False, f"任务已关闭(status={status_str})"
    if not allow_pending:
        pv = _extract_pending_verifications(gap, lm)
        if pv is not None and pv > 0:
            return False, f"已有待核验提交(pending_verifications={pv})"
    if dep_err := check_unproved_dependencies(gap, lm, proved_ids=proved_ids):
        return False, dep_err

    # 题面完全匹配“难度：简单 / 难度：中等 / 难度：困难”时直接放行（免研究级内容误拦截，但仍受上述前置依赖硬约束）
    if (matched_tag := match_exact_fastpass_difficulty_tag(gap)) is not None:
        return True, f"题面完全匹配“{matched_tag}”，直接放行"
    if gap.get("hard_flag") or lm.get("hard_flag"):
        return False, "已标记超难题(hard_flag)"
    if gap.get("challenge_only") or lm.get("challenge_only"):
        return False, "开放挑战题(challenge_only)"
    if not allow_target and str(gap.get("role") or lm.get("role") or "").strip().lower() == "target":
        return False, "终极总目标(role=target)"

    pts_base = gap.get("points_base")
    effective_pts = live_points if isinstance(live_points, int) else (pts_base if isinstance(pts_base, int) else None)
    if not allow_research and isinstance(max_points, int) and isinstance(effective_pts, int) and effective_pts > max_points:
        return False, f"高分研究/开放题(points={effective_pts} > 上限 {max_points})"

    deps = _extract_dep_ids(gap, lm)
    has_no_deps = (not deps) and not (gap.get("assumptions") or [])

    plain_zh, plain_en = _extract_bilingual(gap.get("plain_statement"))
    plain_low = f"{plain_zh}\n{plain_en}".lower()
    brief_zh, brief_en = _extract_bilingual(gap.get("brief"))
    brief_low = f"{brief_zh}\n{brief_en}".lower()
    stmt = str(gap.get("statement") or "")
    stmt_low = stmt.lower()
    tid_low = str(gap.get("id") or "").lower()
    source_low = str(gap.get("source") or "").lower()
    pts_num = effective_pts if isinstance(effective_pts, int) else 0

    # 拦截超出 Lean 4 / CI 算力上限的超大区间二元哥德巴赫验证题
    if (
        ("p.prime" in stmt_low and "q.prime" in stmt_low and "p + q = n" in stmt_low)
        or ("两个素数之和" in plain_zh and "区间" in plain_zh)
        or ("sum of two primes" in plain_low and "interval" in plain_low)
        or ("finite-standard-middle" in tid_low)
    ):
        if nums := [int(x) for x in re.findall(r"\b\d{10,}\b", stmt)]:
            span = (max(nums) - min(nums)) if len(nums) >= 2 else max(nums)
            if max(nums) > 10**13 or span > 10**12:
                return False, f"超大算力区间验证(跨度约 {span:.2e}，超出 CI 可行上限)"

    if not allow_research:
        if any(k in plain_low for k in ("猜想", "conjecture", "open problem", "未解决")):
            return False, "题面含开放猜想"
        combined_low = f"{plain_low}\n{brief_low}"
        is_conditional_reduction = any(k in combined_low for k in ("条件归约", "conditional reduction"))
        if not is_conditional_reduction:
            if (
                ("openai/math" in source_low and "preprints/" in source_low and pts_num >= 45)
                or ("未形式化的引理都需要在" in brief_low and pts_num >= 45)
            ):
                return False, f"前沿预印本主定理(pts={pts_num}，无前置拆解)"
            if re.search(r"(?:假设\s*\d|hypothesis\s+\d)", combined_low):
                return False, "前沿未证假设/L函数比值猜想"
            for require_no_deps, keywords, reason in _RESEARCH_KEYWORD_RULES:
                if require_no_deps and not has_no_deps:
                    continue
                if any(k in combined_low for k in keywords):
                    return False, reason
            if "chowla" in tid_low or ("polynomial (zmod 3)" in stmt_low and "normalizedfactors" in stmt_low and "ψ" in stmt):
                return False, "无条件Chowla/特征和指数消去前沿定理"

    return True, "通过预筛"


def prefilter_candidate(
    problem: str,
    task_id: str,
    site: str,
    *,
    proved_ids: set[str] | None = None,
    allow_research: bool = False,
    allow_target: bool = False,
    allow_pending: bool = False,
    max_points: int | None = None,
    live_points: int | None = None,
    live_meta: dict[str, Any] | None = None,
) -> tuple[bool, str, dict[str, Any] | None]:
    try:
        data = run_goldbach_cli(["prepare", task_id, "--problem", problem], site=site, timeout=30, cwd=WORK_DIR)
    except Exception as exc:
        msg = str(exc)
        if "task_closed" in msg or "(409)" in msg:
            return False, "已关闭(409 task_closed)", None
        return False, f"prepare异常({msg[:100]})", None

    gap = data.get("gap") if isinstance(data.get("gap"), dict) else data
    if not isinstance(gap, dict):
        return False, "prepare返回格式异常", None
    gap_enriched = dict(gap)
    if isinstance(tpl := data.get("template"), str) and tpl.strip():
        gap_enriched["_prepare_template"] = tpl
    eff_proved_ids = proved_ids
    # 若题目声明了前置依赖且尚未拿到 proved_ids，也未由实时列表明确标注 readiness=ready，自动补查 catalogue 已证集合核验
    if eff_proved_ids is None and _extract_dep_ids(gap_enriched, live_meta):
        lm_readiness = str((live_meta or {}).get("readiness") or gap_enriched.get("readiness") or "").strip().lower()
        if lm_readiness != "ready":
            eff_proved_ids = fetch_catalogue_proved_ids(problem, site)
    ok, reason = evaluate_gap_prefilter(
        gap_enriched,
        proved_ids=eff_proved_ids,
        allow_research=allow_research,
        allow_target=allow_target,
        allow_pending=allow_pending,
        max_points=max_points,
        live_points=live_points,
        live_meta=live_meta,
    )
    return ok, reason, gap_enriched


def fetch_live_tasks_meta(problem: str, site: str, limit: int = 100) -> dict[str, dict[str, Any]]:
    try:
        data = run_goldbach_cli(
            ["tasks", "--problem", problem, "--compact", "--limit", str(limit)],
            site=site,
            timeout=20,
            cwd=WORK_DIR,
        )
    except Exception as exc:
        log(f"提示：[{problem}] 补拉实时 tasks 元数据失败（将仅按 prepare 预筛）: {exc}")
        return {}
    return {str(t["id"]): t for t in (data.get("tasks") or []) if isinstance(t, dict) and t.get("id")}


def _candidate_sort_key(item: dict[str, Any]) -> tuple[int, int, int, int, int]:
    tag = str(item.get("fastpass_difficulty_tag") or "")
    try:
        fp_rank = FASTPASS_DIFFICULTY_EXACT_TAGS.index(tag)
    except ValueError:
        fp_rank = len(FASTPASS_DIFFICULTY_EXACT_TAGS)
    return (
        fp_rank,
        item.get("points") if isinstance(item.get("points"), int) else 999999,
        item.get("pending_verifications") or 0,
        item.get("reported_users") or 0,
        item.get("statement_chars") or 999999,
    )


def prefilter_candidates_batch(
    problem: str,
    candidates: list[dict[str, Any]],
    args: argparse.Namespace,
    proved_ids: set[str] | None = None,
    max_checks: int = 20,
) -> tuple[list[dict[str, Any]], list[tuple[str, str]]]:
    """并发对新候选执行实时元数据补充 + prepare 预筛，返回 (通过列表, 被跳过列表)。"""
    if args.no_prefilter or not candidates:
        return candidates, []

    raw_batch = candidates[:max_checks]
    live_meta = (
        fetch_live_tasks_meta(problem, args.site, limit=max(100, args.limit))
        if any(c.get("points") is None for c in raw_batch)
        else {}
    )
    to_check: list[dict[str, Any]] = []
    for c in raw_batch:
        merged = dict(c)
        lm_dict = dict(live_meta.get(c["id"]) or {})
        if c.get("readiness") and not lm_dict.get("readiness"):
            lm_dict["readiness"] = c.get("readiness")
        if lm_dict:
            merged["_live_meta"] = lm_dict
            for field in ("points", "reported_users", "pending_verifications", "statement_chars"):
                if merged.get(field) is None and (field != "points" or isinstance(lm_dict.get(field), int)):
                    merged[field] = lm_dict.get(field)
        to_check.append(merged)

    allow_pending = bool(getattr(args, "allow_pending", False))
    passed_map: dict[str, dict[str, Any]] = {}
    skipped: list[tuple[str, str]] = []
    with ThreadPoolExecutor(max_workers=max(1, min(max(args.workers, 8), len(to_check)))) as pool:
        fut_map = {
            pool.submit(
                prefilter_candidate,
                problem,
                c["id"],
                args.site,
                proved_ids=proved_ids,
                allow_research=args.allow_research,
                allow_target=args.allow_target,
                allow_pending=allow_pending,
                max_points=args.max_points,
                live_points=c.get("points") if isinstance(c.get("points"), int) else None,
                live_meta=c.get("_live_meta") if isinstance(c.get("_live_meta"), dict) else None,
            ): c
            for c in to_check
        }
        for fut in as_completed(fut_map):
            c = fut_map[fut]
            tid = c["id"]
            try:
                ok, reason, gap = fut.result()
            except Exception as exc:
                skipped.append((tid, f"预筛异常({exc})"))
                continue
            if not ok:
                skipped.append((tid, reason))
                continue
            enriched = {k: v for k, v in c.items() if k != "_live_meta"}
            enriched["prefilter_reason"] = reason
            if gap:
                if enriched.get("points") is None:
                    enriched["points"] = gap.get("points_base")
                plain_zh, _ = _extract_bilingual(gap.get("plain_statement"))
                enriched["plain_zh"] = plain_zh
                enriched["role"] = gap.get("role")
                enriched["fastpass_difficulty_tag"] = match_exact_fastpass_difficulty_tag(gap) or ""
                enriched["prepare_snapshot"] = _build_prepare_snapshot(gap)
            passed_map[tid] = enriched

    passed = sorted((passed_map[c["id"]] for c in to_check if c["id"] in passed_map), key=_candidate_sort_key)
    skipped.sort(key=lambda x: x[0])
    return passed, skipped


def is_candidate_id(task_id: str, include_conjectures: bool = False) -> bool:
    low = task_id.lower()
    if "-cut-" in low or low.startswith("l-goldbach-cut-"):
        return False
    return include_conjectures or not any(kw in low for kw in EXCLUDED_ID_SUBSTRINGS)


def fetch_poll_snapshot(
    mode: str,
    problem: str,
    limit: int,
    max_points: int,
    include_conjectures: bool,
    site: str,
    *,
    allow_pending: bool = False,
) -> tuple[set[str], list[dict[str, Any]], set[str] | None]:
    """返回单个研究台的 (全量 ID 集合, 候选列表, 已证明 ID 集合或 None)。"""
    if mode == "catalogue":
        gaps = [g for g in (run_goldbach_cli(["catalogue-status", "--problem", problem], site=site).get("gaps") or []) if isinstance(g, dict)]
        all_ids = {str(g["id"]) for g in gaps if g.get("id")}
        proved_ids = {str(g["id"]) for g in gaps if g.get("id") and g.get("proved")}
        candidates = [
            {"id": str(g["id"]), "points": None, "statement_chars": None}
            for g in gaps
            if g.get("id") and not g.get("proved") and not g.get("generated")
            and is_candidate_id(str(g["id"]), include_conjectures=include_conjectures)
        ]
        return all_ids, candidates, proved_ids

    tasks = [
        t for t in (run_goldbach_cli(["tasks", "--problem", problem, "--compact", "--limit", str(limit)], site=site).get("tasks") or [])
        if isinstance(t, dict)
    ]
    all_ids = {str(t["id"]) for t in tasks if t.get("id")}
    candidates = [
        {
            "id": str(t["id"]),
            "points": t.get("points"),
            "statement_chars": t.get("statement_chars"),
            "reported_users": t.get("reported_users"),
            "pending_verifications": t.get("pending_verifications"),
            "readiness": t.get("readiness"),
            "track": t.get("track"),
        }
        for t in tasks
        if t.get("id")
        and not t.get("hard_flag")
        and not t.get("challenge_only")
        and str(t.get("readiness") or "").strip().lower() not in _UNREADY_READINESS_VALUES
        and (allow_pending or not ((pv := _extract_pending_verifications(t)) is not None and pv > 0))
        and is_candidate_id(str(t["id"]), include_conjectures=include_conjectures)
        and not (isinstance(t.get("points"), int) and t["points"] > max_points)
    ]
    candidates.sort(key=_candidate_sort_key)
    return all_ids, candidates, None


# ---------------------------------------------------------------------------
# 攻关提示词、流式日志解析、结果归类与 agy Worker
# ---------------------------------------------------------------------------

def _format_prepared_snapshot_block(
    snapshot: dict[str, Any] | None,
    work_dir: Path,
    prechecked_branch: str,
) -> str:
    if not isinstance(snapshot, dict) or not (snapshot.get("template") or snapshot.get("statement")):
        return ""
    file_rel = str(snapshot.get("file") or "").strip()
    file_abs = str((work_dir / file_rel).resolve()) if file_rel else ""
    module = str(snapshot.get("module") or "").strip()
    deps = snapshot.get("depends_on") or []
    imps = snapshot.get("imports") or []
    plain_zh = str(snapshot.get("plain_zh") or "").strip()
    brief_zh = str(snapshot.get("brief_zh") or "").strip()
    template = str(snapshot.get("template") or "").strip()
    lines = ["\n【监控器已完成的 prepare 快照（严禁重复运行 prepare）】"]
    if prechecked_branch:
        lines.append(f"- 已就绪专用分支：{prechecked_branch}（已在 {work_dir} 切好，严禁再跑 git fetch / git checkout）")
    if file_rel:
        lines.append(f"- 目标文件：{file_rel}（绝对路径：{file_abs}）")
    if module:
        lines.append(f"- 模块名：{module}")
    lines.append(f"- 前置依赖 depends_on：{', '.join(deps) if deps else '无'} | 建议 imports：{', '.join(imps) if imps else '无'}")
    if plain_zh:
        lines.append(f"- 题面简述：{plain_zh[:260]}")
    if brief_zh:
        lines.append(f"- 提示：{brief_zh[:320]}")
    if template:
        lines.append("```lean\n" + template + "\n```")
    elif stmt := str(snapshot.get("statement") or "").strip():
        lines.append("```lean\n" + stmt + "\n```")
    return "\n".join(lines) + "\n"


def build_attack_prompt(
    task_ids: list[str],
    problem: str,
    site: str,
    *,
    work_dir: Path = WORK_DIR,
    parallel_mode: bool = False,
    wait_timeout_seconds: int = DEFAULT_WAIT_TIMEOUT_SECONDS,
    submit_model: str = "gemini-4-neon",
    fastpass_difficulty_tag: str = "",
    allow_pending: bool = False,
    prepared_snapshot: dict[str, Any] | None = None,
    prechecked_branch: str = "",
) -> str:
    id_list = "、".join(task_ids[:5])
    first_id = task_ids[0]
    wait_min_desc = (
        f"{wait_timeout_seconds // 60} 分钟（{wait_timeout_seconds} 秒）"
        if wait_timeout_seconds > 0 and wait_timeout_seconds % 60 == 0
        else (f"{wait_timeout_seconds} 秒" if wait_timeout_seconds > 0 else "不限时")
    )
    fastpass_note = (
        f"（直通放行提示：本题题面已完全匹配“{fastpass_difficulty_tag}”，监控程序已直接放行；"
        f"只要未遇 409 task_closed 且未触发 pending_verifications 跳过，请直接攻关，切勿因题面背景提及猜想或前沿名词而误跳过！）"
        if fastpass_difficulty_tag
        else ""
    )
    pending_skip_note = (
        ""
        if allow_pending
        else (
            "【排队熔断】运行 report 后必须立刻检查返回 JSON 的 `pending_verifications` 字段："
            "若 `pending_verifications > 0`（说明已有他人提交正在排 CI 核验），**立刻放弃本题、严禁编写或编译 Lean 代码**！"
            "若候选列表还有下一题则立即用 `report <NEXT_ID> --problem "
            f"{problem} --replace <lease_id>` 顺延切换；若无下一题则立刻输出 "
            "`[RESULT: SKIPPED | <ID> | pending_verifications=<N>]` 并立刻结束退出以释放槽位！"
        )
    )
    parallel_report_note = (
        f"（并行模式注意：CLI v2.11+ 的 report 默认遇 409 会自动顶掉旧租约，因此并行时请务必带 `--no-replace` 执行 report；"
        f"若返回 409 already_reporting，说明同研究台另一并行 agy 正持有展示租约，请勿顶掉，直接跳过 report 与续约，"
        f"照常在当前独立 worktree 目录 {work_dir} 完成证明编写、本地编译、git commit 与 submit 保密直传！"
        f"不同研究台则可各自正常 report 与续约。）"
        if parallel_mode
        else ""
    )
    snapshot_block = _format_prepared_snapshot_block(prepared_snapshot, work_dir, prechecked_branch)
    has_snapshot = bool(snapshot_block)
    step1_text = (
        f"1. 【极速零冷启动：严禁重复 prepare，勿调用 update_steps 浪费轮次】监控器已完成 {first_id} 的 prepare 并将冻结命题与模板内联在文末。{fastpass_note}"
        f"请直接基于下方快照快速核查是否命中红线（409 task_closed / hard_flag / 无拆解开放猜想 / 超出 CI 算力区间验证 / 缺前置依赖）；"
        f"若命中红线则顺延列表下一题（无下一题则直接简短说明并退出，绝不报备、绝不写代码）；\n"
        if has_snapshot
        else (
            f"1. 【必须先做可行性快检，严禁未评估就 report，勿调用 update_steps 浪费轮次】对 {first_id} 运行 prepare <ID> --problem {problem} 核查冻结命题与依赖。{fastpass_note}"
            f"如果命中以下任一红线，立刻跳过并顺延列表下一题；若列表全部命中红线，则直接用中文简短说明原因并立刻结束退出（绝不报备、绝不写代码）：\n"
            f"   - 已关闭（409 task_closed）或带 hard_flag；\n"
            f"   - 属于无条件开放猜想（强哥德巴赫、Chowla、Morton-Silverman、全维 Merel、Vojta、Bombieri-Lang 等）或无前置拆解的前沿大定理；\n"
            f"   - 属于超出 Lean 4 / CI 算力与 16 MiB 体积上限的超大暴力验证（例如跨度 > 10^12 的强哥德巴赫偶数区间验证）；\n"
            f"   - 依赖的前置引理尚未在 origin/main 备齐且难以在 15 分钟内独立自证。\n"
        )
    )
    branch_text = (
        f"监控器已在 {work_dir} 切好专用分支 `{prechecked_branch}`（严禁重复 git fetch/checkout），请直接"
        if prechecked_branch
        else (
            f"在当前目录 {work_dir} 中直接从 origin/main（{get_git_prewarm_hint()}）切出专用分支"
            f"（仅当缺少所需前置依赖文件时再执行轻量 `git fetch --no-tags origin main`，严禁执行耗时的全量 `git fetch origin`），"
        )
    )
    return (
        f"研究台 {problem} 刚刚出现通过预筛的新候选引理：{id_list}。\n"
        f"请立即在独立工作目录 {work_dir} 中使用官方 CLI {CLI_SCRIPT}（环境变量 GOLDBACH_SITE={site}，所有命令均带上 --problem {problem}）以最高速度完成攻关：\n"
        f"{step1_text}"
        f"2. 确认具备 15 分钟内清晰可行的 Lean 4 证明路径后，运行 report <ID> --problem {problem}{' --no-replace' if parallel_mode else ''} 获取 lease_id，"
        f"并在实际研究进程存活期间每 60 秒运行 renew-report LEASE_ID --problem {problem}；{pending_skip_note}{parallel_report_note}\n"
        f"3. {branch_text}"
        f"编写无 sorry、无新增公理的 Lean 4 证明并优先使用精简 Mathlib 子模块导入加速编译"
        f"（常用速查：实数用 `Mathlib.Basic.Real.Basic`；Finset 基数/并集/幂集/区间/求和用 `Mathlib.Data.Finset.Card`、`Mathlib.Data.Finset.Union`、`Mathlib.Data.Finset.Powerset`、`Mathlib.Data.Finset.Range`、`Mathlib.Algebra.BigOperators.Group.Finset.Basic`、`Mathlib.Algebra.Order.BigOperators.Group.Finset`；"
        f"数论分解/算术函数/模算术用 `Mathlib.Data.Nat.Factorization.Basic`、`Mathlib.NumberTheory.ArithmeticFunction.Misc`、`Mathlib.Data.ZMod.Basic`、`Mathlib.Data.Nat.Totient`；"
        f"线性/多项式策略用 `Mathlib.Tactic.Linarith`、`Mathlib.Tactic.Ring`；非必要勿 `import Mathlib`，也勿使用已废弃的 `Mathlib.Data.Real.Basic`）；\n"
        f"   【防超时拆分铁律】超过约 80 行的证明必须按子目标（如代数恒等式、`foldr` 展开、分支不等式、对数界）拆成独立顶层 `private lemma`，"
        f"把纯实数变量（如 `α β γ h : ℝ`）作为普通参数传入以隔离 `Real.log`/`Nat` 上下文与 `set` 展开；"
        f"严禁把 200+ 行逻辑堆进单个巨型 `theorem`，也勿对 `↔` 目标或重上下文裸跑 `nlinarith`/`linarith`（尽量显式 `linarith [h1, h2]`），避免单次编译冲破 `maxHeartbeats` 拖慢至 60~90s；\n"
        f"   【极速单命令闭环校验+直传】写完证明文件后，**直接用单条 PowerShell 命令**串联 `python {FAST_CHECK_SCRIPT} <证明文件绝对路径>` 与成功后的 `git add`、`git commit` 及 `submit`"
        f"（`if ($LASTEXITCODE -eq 0) {{ git add ...; git commit -m \"Prove <ID>\"; python {CLI_SCRIPT} submit --problem {problem} --gap <ID> --model {submit_model} --harness antigravity --harness-version unknown }}`），"
        f"一步完成静态守卫 + `lean.exe` 内核类型检查 + `#print axioms` 审计 + 零延迟保密直传（无需 `lake build` 或多一轮对话）；\n"
        f"4. 上传成功后先输出一行状态标记 `[STATUS_WAIT_START | <ID>]`，再在同一提交运行 status --problem {problem} --gap <ID> --wait 查看权威核验裁决"
        f"（注意：监控程序对 status --wait 最多维持 {wait_min_desc}，期间如检测到新可执行题目且无空闲槽位也会提前结束等待并切题，不影响平台 CI 后台继续核验）；\n"
        f"5. 严禁在核验 ACCEPTED 前执行 git push 到公开分支或创建 PR！\n"
        f"6. 最终回复的最后一行请务必用固定格式汇总结果（单行，便于监控台显示），例如：\n"
        f"   [RESULT: ACCEPTED | <ID> | points=<分>] 或 [RESULT: CLOSED | <ID> | 409 task_closed] "
        f"或 [RESULT: SUPERSEDED | <ID>] 或 [RESULT: REJECTED | <ID> | <原因>] 或 [RESULT: SKIPPED | <ID> | <原因>]"
        f"{snapshot_block}"
    )


def _extract_summary_line(log_text: str) -> str:
    meta_re = re.compile(r"^\[\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2}\] \[(?:INIT|STEP #|STDERR|STREAM_RESULT)\b")
    useful = [
        ln.strip()
        for ln in log_text.splitlines()
        if ln.strip()
        and not ln.strip().startswith(("root agent idle", "---", "===", "###", "> 注："))
        and not meta_re.match(ln.strip())
    ]
    if not useful:
        return ""
    for ln in reversed(useful):
        if ln.startswith("[RESULT:"):
            return ln[:160]
    for ln in useful:
        if any(k in ln for k in ("ACCEPTED", "已关闭", "task_closed", "命中红线", "REJECTED", "superseded", "跳过")):
            return ln[:140]
    return useful[-1][:140]


def _extract_step_detail(step: dict[str, Any]) -> str:
    direct_keys = ("tool_summary", "summary", "status_message", "command_line", "command", "path", "file_path", "error", "message")
    nested_keys = ("toolSummary", "tool_summary", "CommandLine", "command_line", "command", "Path", "path", "focus", "description")
    sources = [(step, direct_keys)] + [
        (sub, nested_keys) for ck in ("tool_call", "args", "input", "metadata") if isinstance(sub := step.get(ck), dict)
    ]
    for mapping, keys in sources:
        for k in keys:
            val = mapping.get(k)
            if isinstance(val, str) and val.strip():
                detail = val.strip().replace("\n", " ")
                return detail[:180] + ("..." if len(detail) > 180 else "")
    return ""


_TOKEN_USAGE_KEYS = ("input_tokens", "output_tokens", "thinking_tokens", "cache_read_tokens", "total_tokens")


def _format_token_count(val: int) -> str:
    if val >= 1_000_000:
        return f"{val / 1_000_000:.2f}M"
    if val >= 1_000:
        return f"{val / 1_000:.1f}k"
    return str(val)


def _normalize_usage_dict(raw: Any) -> dict[str, int]:
    if not isinstance(raw, dict):
        return {}
    out: dict[str, int] = {}
    for k in _TOKEN_USAGE_KEYS:
        v = raw.get(k)
        if isinstance(v, (int, float)) and not isinstance(v, bool) and v >= 0:
            out[k] = int(v)
    return out


def format_agy_token_usage(usage: dict[str, Any] | None) -> str:
    """将 agy stream-json 中的 token 用量字典格式化为紧凑摘要；无有效数据时返回空串。"""
    norm = _normalize_usage_dict(usage)
    if not norm:
        return ""
    in_tok = norm.get("input_tokens", 0)
    out_tok = norm.get("output_tokens", 0)
    think_tok = norm.get("thinking_tokens", 0)
    cache_tok = norm.get("cache_read_tokens", 0)
    total_tok = norm.get("total_tokens", 0) or (in_tok + out_tok)
    if total_tok <= 0:
        return ""
    parts = [f"in={_format_token_count(in_tok)}", f"out={_format_token_count(out_tok)}"]
    if think_tok > 0:
        parts.append(f"think={_format_token_count(think_tok)}")
    if cache_tok > 0:
        parts.append(f"cache={_format_token_count(cache_tok)}")
    return f"total={_format_token_count(total_tok)}({', '.join(parts)})"


def _fmt_quota_pct(frac: float) -> str:
    pct = max(0.0, min(100.0, frac * 100.0))
    if pct >= 99.95:
        return "100%"
    if pct <= 0.05:
        return "0%"
    return f"{pct:.1f}%"


def _parse_pct_float(text: str) -> float | None:
    m = re.search(r"(\d+(?:\.\d+)?)\s*%", text or "")
    if not m:
        return None
    try:
        return round(max(0.0, min(100.0, float(m.group(1)))), 1)
    except ValueError:
        return None


def parse_agy_quota_structured(raw_text: str) -> dict[str, Any]:
    """解析 `agy usage --json`（或纯文本表格），返回同时包含 Gemini 与 Claude/GPT 双组的结构化额度字典。"""
    ts_str = now_str()
    ts_num = time.time()
    empty_res: dict[str, Any] = {
        "available": False,
        "updated_at": ts_str,
        "updated_ts": ts_num,
        "groups": {},
        "error": "",
    }
    text = (raw_text or "").strip()
    if not text:
        return empty_res

    fallback_tsv = text
    groups_out: dict[str, dict[str, Any]] = {}
    try:
        obj = json.loads(text)
    except ValueError:
        obj = None

    if isinstance(obj, dict):
        if isinstance(obj.get("response"), str) and obj["response"].strip():
            fallback_tsv = obj["response"].strip()
        cmd_data = obj.get("command", {}).get("data") if isinstance(obj.get("command"), dict) else None
        raw_groups = cmd_data.get("groups") if isinstance(cmd_data, dict) else None
        if isinstance(raw_groups, list):
            for grp in raw_groups:
                if not isinstance(grp, dict):
                    continue
                gname = str(grp.get("name") or "")
                g_low = gname.lower()
                g_key = "claude_gpt" if any(k in g_low for k in ("claude", "gpt", "3p")) else ("gemini" if "gemini" in g_low else re.sub(r"[^a-z0-9]+", "_", g_low).strip("_") or "default")
                entry: dict[str, Any] = {
                    "label": "Claude/GPT" if g_key == "claude_gpt" else ("Gemini" if g_key == "gemini" else gname),
                    "raw_name": gname,
                    "five_hour_pct": None,
                    "five_hour_text": "",
                    "five_hour_reset": "",
                    "weekly_pct": None,
                    "weekly_text": "",
                    "weekly_reset": "",
                }
                for b in (grp.get("buckets") or []):
                    if not isinstance(b, dict):
                        continue
                    frac = b.get("remaining_fraction")
                    if not isinstance(frac, (int, float)) or isinstance(frac, bool):
                        continue
                    pct_val = round(max(0.0, min(100.0, float(frac) * 100.0)), 1)
                    pct_txt = _fmt_quota_pct(float(frac))
                    reset_t = str(b.get("reset_time") or "")
                    win = f"{b.get('window') or ''} {b.get('id') or ''} {b.get('name') or ''}".lower()
                    if "5h" in win or "five hour" in win:
                        entry["five_hour_pct"] = pct_val
                        entry["five_hour_text"] = pct_txt
                        entry["five_hour_reset"] = reset_t
                    elif "week" in win:
                        entry["weekly_pct"] = pct_val
                        entry["weekly_text"] = pct_txt
                        entry["weekly_reset"] = reset_t
                if entry["five_hour_pct"] is not None or entry["weekly_pct"] is not None:
                    groups_out[g_key] = entry

    if not groups_out:
        for line in fallback_tsv.splitlines():
            cols = [c.strip() for c in line.split("\t")]
            if len(cols) < 3 or not cols[2].endswith("%"):
                continue
            g_raw, w_low, pct_txt = cols[0], cols[1].lower(), cols[2]
            reset_t = cols[3] if len(cols) >= 4 else ""
            g_low = g_raw.lower()
            g_key = "claude_gpt" if any(k in g_low for k in ("claude", "gpt")) else "gemini"
            entry = groups_out.setdefault(
                g_key,
                {
                    "label": "Claude/GPT" if g_key == "claude_gpt" else "Gemini",
                    "raw_name": g_raw,
                    "five_hour_pct": None,
                    "five_hour_text": "",
                    "five_hour_reset": "",
                    "weekly_pct": None,
                    "weekly_text": "",
                    "weekly_reset": "",
                },
            )
            pct_val = _parse_pct_float(pct_txt)
            if "five hour" in w_low or "5h" in w_low:
                entry["five_hour_pct"] = pct_val
                entry["five_hour_text"] = pct_txt
                entry["five_hour_reset"] = reset_t
            elif "week" in w_low:
                entry["weekly_pct"] = pct_val
                entry["weekly_text"] = pct_txt
                entry["weekly_reset"] = reset_t

    return {
        "available": bool(groups_out),
        "updated_at": ts_str,
        "updated_ts": ts_num,
        "groups": groups_out,
        "error": "",
    }


def format_quota_summary_from_structured(quota_data: dict[str, Any] | None, agy_model: str = "") -> str:
    """将结构化双组额度字典格式化为与当前模型匹配的单行摘要，兼容既有 CLI 日志。"""
    if not isinstance(quota_data, dict) or not quota_data.get("available"):
        return ""
    groups = quota_data.get("groups")
    if not isinstance(groups, dict) or not groups:
        return ""
    want_3p = any(k in (agy_model or "").lower() for k in ("claude", "opus", "sonnet", "gpt"))
    preferred_key = "claude_gpt" if want_3p else "gemini"
    grp = groups.get(preferred_key) or next(iter(groups.values()), None)
    if not isinstance(grp, dict):
        return ""
    val_5h = str(grp.get("five_hour_text") or "")
    val_week = str(grp.get("weekly_text") or "")
    parts = [p for p in (f"5h={val_5h}" if val_5h else "", f"周={val_week}" if val_week else "") if p]
    if not parts:
        return ""
    label = str(grp.get("label") or ("Claude/GPT" if want_3p else "Gemini"))
    return f"{label}({', '.join(parts)})" if label else ", ".join(parts)


def parse_agy_quota_output(raw_text: str, agy_model: str = "") -> str:
    """解析 `agy usage --json`（或纯文本回退）输出，返回简洁剩余额度摘要；失败返回空串。"""
    return format_quota_summary_from_structured(parse_agy_quota_structured(raw_text), agy_model=agy_model)


def fetch_agy_quota_structured(agy_bin: str, *, timeout: int = 18) -> dict[str, Any]:
    """轻量调用 `agy usage --json` 查询双模型组结构化剩余额度；失败时容错返回 available=False。"""
    ts_str, ts_num = now_str(), time.time()
    if not agy_bin:
        return {"available": False, "updated_at": ts_str, "updated_ts": ts_num, "groups": {}, "error": "未找到 agy 可执行文件"}
    try:
        proc = _run_cmd([agy_bin, "usage", "--json"], timeout=min(max(1, timeout), 30))
        if proc.returncode != 0:
            err = ((proc.stderr or proc.stdout).strip().splitlines() or [f"exit={proc.returncode}"])[0]
            return {"available": False, "updated_at": ts_str, "updated_ts": ts_num, "groups": {}, "error": err[:160]}
        parsed = parse_agy_quota_structured(proc.stdout)
        if not parsed.get("available"):
            parsed = parse_agy_quota_structured(proc.stderr)
        if not parsed.get("available"):
            parsed["error"] = "额度输出未包含可识别分组"
        return parsed
    except Exception as exc:
        return {"available": False, "updated_at": ts_str, "updated_ts": ts_num, "groups": {}, "error": str(exc)[:160]}


def fetch_agy_quota_summary(agy_bin: str, agy_model: str = "", *, timeout: int = 18) -> str:
    """轻量调用 `agy usage --json` 查询当前账号剩余额度；超时或异常时静默返回空串。"""
    return format_quota_summary_from_structured(fetch_agy_quota_structured(agy_bin, timeout=timeout), agy_model=agy_model)


def _infer_model_group(base_id: str) -> str:
    low = base_id.lower()
    if "orchestrator" in low:
        return "Orchestrator"
    if low.startswith("gemini"):
        return "Gemini"
    if low.startswith("claude"):
        return "Claude"
    return "其他"


def _format_unknown_model_display_name(base_id: str) -> str:
    """将未知基础模型 ID 格式化为规范大小写展示名（如 gemini-5-nova -> Gemini 5 Nova, claude-opus-5-5 -> Claude Opus 5.5）。"""
    tokens = [tok for tok in re.split(r"[-_]+", base_id.strip()) if tok]
    if not tokens:
        return base_id
    acronyms = {"gpt": "GPT", "llm": "LLM", "ai": "AI", "xl": "XL"}
    out: list[str] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        low = tok.lower()
        # 合并连续两位短版本号（如 claude-opus-5-5 -> 5.5, gpt-5-2 -> 5.2）
        if tok.isdigit() and i + 1 < len(tokens) and tokens[i + 1].isdigit() and len(tok) <= 2 and len(tokens[i + 1]) <= 2:
            out.append(f"{tok}.{tokens[i + 1]}")
            i += 2
            continue
        if low in acronyms:
            out.append(acronyms[low])
        elif tok.isdigit() or re.match(r"^[a-z]\d+$", low):
            out.append(tok.upper() if low.startswith(("o", "v")) and len(tok) <= 3 else tok)
        else:
            out.append(tok[0].upper() + tok[1:])
        i += 1
    return " ".join(out)


def register_dynamic_models_catalog(items: list[dict[str, Any]]) -> None:
    """更新模块级动态模型索引，使 resolve_agy_model_config 可自动解析未来新模型及其强度变体。"""
    index: dict[str, dict[str, Any]] = {}
    for item in items:
        if not isinstance(item, dict):
            continue
        base_id = str(item.get("base_id") or "").strip().lower()
        val = str(item.get("value") or "").strip().lower()
        keys = {k for k in (base_id, val) if k}
        for al in item.get("aliases") or ():
            s = str(al).strip().lower()
            if s:
                keys.add(s)
        for k in keys:
            index[k] = item
    with _DYNAMIC_MODEL_LOCK:
        _DYNAMIC_MODEL_INDEX.clear()
        _DYNAMIC_MODEL_INDEX.update(index)


def build_fallback_models_catalog(error: str = "") -> dict[str, Any]:
    """构建内置静态预设模型目录（作为未安装 agy 或拉取失败时的安全兜底）。"""
    items: list[dict[str, Any]] = []
    for spec in _BUILTIN_MODEL_CATALOG_ORDER:
        effs = list(spec["supported_efforts"])
        base_id = str(spec["base_id"])
        raw_ids = [base_id] if spec["fixed"] else [f"{base_id}-{e}" for e in effs]
        items.append({
            "value": str(spec["value"]),
            "base_id": base_id,
            "display_name": str(spec["display_name"]),
            "group": str(spec["group"]),
            "supported_efforts": effs,
            "fixed": bool(spec["fixed"]),
            "raw_ids": raw_ids,
            "aliases": list(spec["aliases"]),
        })
    return {
        "source": "fallback",
        "updated_at": "",
        "updated_ts": 0.0,
        "error": error,
        "items": items,
    }


def parse_agy_models_output(raw_text: str) -> list[dict[str, Any]]:
    """解析 `agy models` 输出（支持 TSV/空格纯文本及未来 JSON 格式），按基础模型智能聚合变体。"""
    text = (raw_text or "").strip()
    if not text:
        return []

    raw_pairs: list[tuple[str, str]] = []
    # 1. 尝试 JSON 格式（兼容未来 CLI 扩展）
    if text.startswith(("{", "[")):
        try:
            payload = json.loads(text)
            candidates: list[Any] = []
            if isinstance(payload, list):
                candidates = payload
            elif isinstance(payload, dict):
                for key in ("models", "items", "data"):
                    sub = payload.get(key)
                    if isinstance(sub, list):
                        candidates = sub
                        break
                    if isinstance(sub, dict) and isinstance(sub.get("models"), list):
                        candidates = sub["models"]
                        break
            for entry in candidates:
                if isinstance(entry, str) and entry.strip():
                    raw_pairs.append((entry.strip(), ""))
                elif isinstance(entry, dict):
                    mid = str(entry.get("id") or entry.get("model") or entry.get("name") or "").strip()
                    lbl = str(entry.get("label") or entry.get("display_name") or entry.get("title") or "").strip()
                    if mid:
                        raw_pairs.append((mid, lbl))
        except ValueError:
            pass

    # 2. 解析标准 TSV / 文本行格式（忽略 Fetching/Usage/Flags/Error 等噪声行）
    if not raw_pairs:
        skip_prefixes = ("fetching ", "usage:", "flags:", "error:", "list available", "-h", "--help", "---")
        id_pat = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]{1,95}$")
        for line in text.splitlines():
            s = line.strip()
            if not s or s.lower().startswith(skip_prefixes):
                continue
            if "\t" in s:
                mid, lbl = s.split("\t", 1)
                mid, lbl = mid.strip(), lbl.strip()
            else:
                parts = s.split(None, 1)
                mid = parts[0].strip()
                lbl = parts[1].strip() if len(parts) > 1 else ""
            low_mid = mid.lower()
            if low_mid in ("id", "model", "models", "name") or not id_pat.match(mid):
                continue
            # 纯文本无 tab 且不含连字符/数字时跳过普通句子词
            if "\t" not in s and "-" not in mid and not any(ch.isdigit() for ch in mid):
                continue
            raw_pairs.append((mid, lbl))

    if not raw_pairs:
        return []

    # 3. 按基础模型聚合强度变体
    effort_suffix_re = re.compile(r"^(.*)-(xhigh|high|medium|low|max|none)$", re.IGNORECASE)
    grouped: dict[str, dict[str, Any]] = {}
    order_keys: list[str] = []
    seen_raw_ids: set[str] = set()

    for raw_id, _raw_label in raw_pairs:
        low_id = raw_id.lower()
        if low_id in seen_raw_ids:
            continue
        seen_raw_ids.add(low_id)

        m = effort_suffix_re.match(low_id)
        if m and m.group(1) and low_id not in AGY_FIXED_MODELS:
            base_id = m.group(1)
            eff = m.group(2).lower()
        else:
            base_id = low_id
            eff = ""

        if base_id not in grouped:
            grouped[base_id] = {"efforts": [], "raw_ids": [], "seen_fixed": False}
            order_keys.append(base_id)
        bucket = grouped[base_id]
        bucket["raw_ids"].append(raw_id)
        if eff:
            if eff not in bucket["efforts"]:
                bucket["efforts"].append(eff)
        else:
            bucket["seen_fixed"] = True

    effort_rank = {e: idx for idx, e in enumerate(_EFFORT_ORDER)}
    group_rank = {g: idx for idx, g in enumerate(_MODEL_GROUP_ORDER)}
    items: list[dict[str, Any]] = []

    for seq_idx, base_id in enumerate(order_keys):
        bucket = grouped[base_id]
        efforts = sorted(bucket["efforts"], key=lambda e: effort_rank.get(e, 99))
        fixed = len(efforts) == 0
        raw_ids = list(bucket["raw_ids"])
        builtin = _BUILTIN_MODEL_BY_BASE.get(base_id)
        if builtin is not None:
            value = str(builtin["value"])
            display_name = str(builtin["display_name"])
            group = str(builtin["group"])
            aliases = list(dict.fromkeys([*builtin["aliases"], base_id, value]))
        else:
            value = base_id
            display_name = _format_unknown_model_display_name(base_id)
            group = _infer_model_group(base_id)
            aliases = [base_id]

        items.append({
            "value": value,
            "base_id": base_id,
            "display_name": display_name,
            "group": group,
            "supported_efforts": efforts,
            "fixed": fixed,
            "raw_ids": raw_ids,
            "aliases": aliases,
            "_sort_key": (
                group_rank.get(group, 99),
                0 if base_id in _BUILTIN_MODEL_ORDER_INDEX else 1,
                _BUILTIN_MODEL_ORDER_INDEX.get(base_id, seq_idx),
                seq_idx,
            ),
        })

    items.sort(key=lambda x: x["_sort_key"])
    for item in items:
        item.pop("_sort_key", None)
    return items


def fetch_agy_models_catalog(agy_bin: str, *, timeout: int = 15) -> dict[str, Any]:
    """静默执行 `agy models` 拉取可用模型目录并聚合变体；失败时安全回退内置预设。"""
    ts_str, ts_num = now_str(), time.time()
    if not agy_bin:
        return build_fallback_models_catalog("未找到 agy 可执行文件")
    try:
        proc = _run_cmd([agy_bin, "models"], timeout=min(max(2, timeout), 30))
        combined = proc.stdout or ""
        if proc.returncode != 0:
            err = ((proc.stderr or proc.stdout).strip().splitlines() or [f"exit={proc.returncode}"])[0]
            return build_fallback_models_catalog(err[:160])
        items = parse_agy_models_output(combined)
        if not items and proc.stderr:
            items = parse_agy_models_output(proc.stderr)
        if not items:
            return build_fallback_models_catalog("agy models 未返回可识别的模型列表")
        register_dynamic_models_catalog(items)
        return {
            "source": "live",
            "updated_at": ts_str,
            "updated_ts": ts_num,
            "error": "",
            "items": items,
        }
    except Exception as exc:
        return build_fallback_models_catalog(str(exc)[:160])


_LOCKED_POINTS_RE = re.compile(
    r"(?:"
    r"[\"']?points_locked[\"']?\s*[:=]\s*"
    r"|锁定分值\s*[:=：]?\s*[`\*]*"
    r"|锁定积分\s*[:=：]?\s*[`\*]*"
    r"|(?:Quoted\s+points|Points)\s*:\s*"
    r")(\d+)",
    flags=re.IGNORECASE,
)


def _extract_locked_points_from_text(text: str) -> int | None:
    """从流式日志或 CLI 输出中提取保密直传锁定分值或平台返回积分。"""
    if not text:
        return None
    matches = _LOCKED_POINTS_RE.findall(text)
    if not matches:
        return None
    try:
        return int(matches[-1])
    except ValueError:
        return None


def stream_agy_output_to_log(
    lines_iter: Any,
    fh: Any,
    *,
    on_status_wait: Callable[[str], None] | None = None,
    on_locked_points: Callable[[int], None] | None = None,
    usage_out: dict[str, int] | None = None,
) -> None:
    """实时消费 agy stream-json（含合并 stderr），转为可读步骤日志并即时 flush 落盘。"""
    in_agent_text = False
    streamed_text_len = 0
    last_step_sig: dict[int, tuple[str, str]] = {}
    step_usages: dict[int, dict[str, int]] = {}
    result_usage: dict[str, int] = {}
    text_window = ""
    wait_signaled = False
    last_locked_pts: int | None = None
    wait_marker_re = re.compile(r"\[STATUS_WAIT_START\s*\|\s*([^\]\s|]+)\]")
    wait_cmd_re = re.compile(r"goldbach_cli\.py[^\n]*\bstatus\b[^\n]*--wait")
    wait_gap_re = re.compile(r"--gap\s+(L-[a-zA-Z0-9_-]+)")

    def _check_wait_signal(chunk: str) -> None:
        nonlocal text_window, wait_signaled, last_locked_pts
        if not chunk:
            return
        text_window = (text_window + chunk)[-1200:]
        if on_locked_points is not None:
            pts_hit = _extract_locked_points_from_text(text_window)
            if pts_hit is not None and pts_hit != last_locked_pts:
                last_locked_pts = pts_hit
                try:
                    on_locked_points(pts_hit)
                except Exception:
                    pass
        if wait_signaled or on_status_wait is None:
            return
        if m := wait_marker_re.search(text_window):
            wait_signaled = True
            on_status_wait(m.group(1).strip())
        elif wait_cmd_re.search(chunk):
            wait_signaled = True
            mg = wait_gap_re.search(chunk)
            on_status_wait(mg.group(1).strip() if mg else "")

    def _ensure_newline() -> None:
        nonlocal in_agent_text
        if in_agent_text:
            fh.write("\n")
            in_agent_text = False

    def _write_meta(tag: str, text: str) -> None:
        _ensure_newline()
        fh.write(f"[{now_str()}] [{tag}] {text}\n")
        fh.flush()

    for raw_line in lines_iter:
        stripped = raw_line.strip()
        if not stripped:
            continue
        if not stripped.startswith("{"):
            _write_meta("STDERR", stripped)
            _check_wait_signal(stripped)
            continue
        try:
            obj = json.loads(stripped)
        except ValueError:
            _write_meta("STDERR", stripped)
            continue
        if not isinstance(obj, dict):
            _write_meta("STDERR", stripped)
            continue

        ev = str(obj.get("event") or "")
        if ev == "init":
            init_obj = obj.get("init") if isinstance(obj.get("init"), dict) else {}
            model_part = f" model={init_obj['model']}" if init_obj.get("model") else ""
            _write_meta("INIT", f"conversation_id={obj.get('conversation_id') or ''}{model_part} cwd={init_obj.get('cwd') or ''}")
        elif ev == "step_update" and isinstance(step := obj.get("step_update"), dict):
            step_idx = int(step.get("step_index", -1) or -1)
            if step_u := _normalize_usage_dict(step.get("usage")):
                if step_u.get("total_tokens", 0) > 0 or step_u.get("input_tokens", 0) > 0 or step_u.get("output_tokens", 0) > 0:
                    step_usages[step_idx] = step_u
            step_type = str(step.get("step_type") or "")
            if step_type == "user_input":
                continue
            state = str(step.get("state") or "")
            text_delta = step.get("text_delta")
            if step_type == "agent_response":
                if isinstance(text_delta, str) and text_delta:
                    if not in_agent_text:
                        fh.write(f"[{now_str()}] ")
                    fh.write(text_delta)
                    streamed_text_len += len(text_delta)
                    in_agent_text = not text_delta.endswith("\n")
                    fh.flush()
                    _check_wait_signal(text_delta)
                elif state == "DONE":
                    _ensure_newline()
                    fh.flush()
                continue
            detail = _extract_step_detail(step) or (text_delta.strip().replace("\n", " ")[:180] if isinstance(text_delta, str) else "")
            if detail:
                _check_wait_signal(detail)
            sig = (state, detail)
            if last_step_sig.get(step_idx) == sig:
                continue
            last_step_sig[step_idx] = sig
            dur = step.get("duration_seconds")
            dur_str = f" {float(dur):.1f}s" if isinstance(dur, (int, float)) and state == "DONE" else ""
            tool_label = str(step.get("tool_name") or step_type or "step")
            _write_meta(f"STEP #{step_idx} {state}{dur_str}", f"{tool_label}{': ' + detail if detail else ''}")
        elif ev == "result":
            res = obj.get("result") if isinstance(obj.get("result"), dict) else {}
            if res_u := _normalize_usage_dict(res.get("usage")):
                result_usage = res_u
            resp = str(res.get("response") or "")
            if resp.strip() and streamed_text_len == 0:
                _ensure_newline()
                fh.write(resp if resp.endswith("\n") else resp + "\n")
                fh.flush()
            dur = res.get("duration_seconds")
            dur_str = f"{float(dur):.1f}s" if isinstance(dur, (int, float)) else "?"
            err = str(res.get("error") or "").strip()
            usage_part = f" usage={format_agy_token_usage(result_usage)}" if format_agy_token_usage(result_usage) else ""
            _write_meta("STREAM_RESULT", f"status={res.get('status') or ''} turns={res.get('num_turns')} duration={dur_str}{usage_part}{' error=' + err if err else ''}")
        else:
            _write_meta("EVENT", stripped[:240])

    if usage_out is not None:
        usage_out.clear()
        if result_usage.get("total_tokens", 0) > 0 or result_usage.get("input_tokens", 0) > 0 or result_usage.get("output_tokens", 0) > 0:
            usage_out.update(result_usage)
        elif step_usages:
            for k in _TOKEN_USAGE_KEYS:
                usage_out[k] = sum(u.get(k, 0) for u in step_usages.values())

    _ensure_newline()
    fh.flush()


def _format_platform_verdict(info: dict[str, Any], tid: str, elapsed_s: float, *, total_prefix: bool = False) -> tuple[str, str] | None:
    st_val = str(info.get("state") or "").lower()
    rel = str(info.get("release_reason") or "")
    t_label = f"{'总' if total_prefix else ''}耗时 {elapsed_s:.0f}s"
    if st_val == "accepted":
        return "ACCEPTED", f"{tid} 权威核验{'已' if total_prefix else ''}通过！锁定积分={info.get('points')}（{t_label}）"
    if st_val == "released" and rel == "superseded":
        return "SUPERSEDED", f"{tid} 已被更早提交抢先通过（{t_label}）"
    if st_val == "rejected":
        return "REJECTED", f"{tid} 核验未通过（reason={rel or 'rejected'}，{t_label}）"
    return None


def _is_rate_limit_text(text: str) -> bool:
    """识别平台 429 network_submission_limit 等提交频率限制特征。"""
    low = (text or "").lower()
    if "network_submission_limit" in low or "submit-direct failed (429)" in low:
        return True
    if "(429)" in low and any(k in low for k in ("submit", "limit", "rate", "too many")):
        return True
    return False


def preserve_rate_limited_proof(work_dir: Path, task_id: str) -> dict[str, str]:
    """在槽位释放前保全 429 限流任务的 Lean 成品：必要时自动本地 commit 并创建持久分支 resubmit/<task_id>（严禁 git push）。"""
    safe_branch = f"resubmit/{task_id}"
    with _GIT_WORKTREE_LOCK:
        if not (work_dir / ".git").exists():
            return {"branch_name": safe_branch, "commit_sha": "", "source_branch": ""}
        _cleanup_stale_index_lock(work_dir, stale_after_seconds=30.0)
        cur_br_proc = _run_cmd(["git", "-C", str(work_dir), "rev-parse", "--abbrev-ref", "HEAD"], timeout=15)
        source_branch = cur_br_proc.stdout.strip() if cur_br_proc.returncode == 0 else ""

        # 检查是否有未提交的 Lean 证明文件改动，若有则自动本地 add + commit 保底
        st_proc = _run_cmd(["git", "-C", str(work_dir), "status", "--porcelain", "--", "lean/Conjectures"], timeout=20)
        if st_proc.returncode == 0 and st_proc.stdout.strip():
            _run_cmd(["git", "-C", str(work_dir), "add", "--", "lean/Conjectures"], timeout=20)
            _run_cmd(
                ["git", "-C", str(work_dir), "commit", "-m", f"Preserve proof for {task_id} (429 retry)"],
                timeout=30,
            )

        sha_proc = _run_cmd(["git", "-C", str(work_dir), "rev-parse", "HEAD"], timeout=15)
        commit_sha = sha_proc.stdout.strip() if sha_proc.returncode == 0 else ""
        if commit_sha:
            # 创建/更新本地持久分支指向该 commit，防止槽位切走或 GC 回收
            _run_cmd(["git", "-C", str(WORK_DIR), "branch", "-f", safe_branch, commit_sha], timeout=20)
        return {
            "branch_name": safe_branch,
            "commit_sha": commit_sha,
            "source_branch": source_branch,
        }


def prepare_resubmit_worktree(commit_sha: str, branch_name: str = "") -> Path:
    """使用独立补交 worktree（resubmit-runner）检出指定成品 commit，绝不干扰任何活跃 slot-* worktree。"""
    target_ref = (commit_sha or branch_name).strip()
    if not target_ref:
        raise RuntimeError("待补交记录缺少有效 commit_sha 或 branch_name")
    with _GIT_WORKTREE_LOCK:
        WORKTREES_DIR.mkdir(parents=True, exist_ok=True)
        wt_dir = RESUBMIT_WORKTREE_DIR
        if (wt_dir / ".git").exists():
            _cleanup_stale_index_lock(wt_dir, stale_after_seconds=30.0)
        else:
            if wt_dir.exists():
                shutil.rmtree(wt_dir, ignore_errors=True)
            _run_cmd(["git", "-C", str(WORK_DIR), "worktree", "prune"], timeout=20)
            add_p = _run_cmd(
                ["git", "-C", str(WORK_DIR), "worktree", "add", "--detach", str(wt_dir), target_ref],
                timeout=90,
            )
            if add_p.returncode != 0:
                raise RuntimeError(f"创建独立补交 worktree 失败: {(add_p.stderr or add_p.stdout).strip()}")
        sw = _run_git_checkout_with_lock_recovery(
            wt_dir,
            ["git", "-C", str(wt_dir), "checkout", "--force", "-B", "resubmit/runner", target_ref],
            timeout=45,
        )
        if sw.returncode != 0:
            raise RuntimeError(f"检出待补交成品 {target_ref[:10]} 失败: {(sw.stderr or sw.stdout).strip()}")
        _run_cmd(["git", "-C", str(wt_dir), "clean", "-fd", "lean/Conjectures"], timeout=30)
        mask_windows_case_collisions(wt_dir)
        return wt_dir


def summarize_agy_outcome(
    problem: str,
    task_ids: list[str],
    rc: int,
    log_file: Path,
    site: str,
    elapsed_s: float,
    work_dir: Path = WORK_DIR,
    *,
    outcome_meta: dict[str, Any] | None = None,
    wait_timeout_seconds: int = DEFAULT_WAIT_TIMEOUT_SECONDS,
) -> tuple[str, str]:
    """解析 agy 最终完成状态，返回 (简短状态标签, 一行中文说明)。"""
    meta = outcome_meta or {}
    term_reason = meta.get("terminated_reason")
    submitted_gid = str(meta.get("submitted_gap_id") or (task_ids[0] if task_ids else ""))
    receipt_path = meta.get("receipt_path")

    # 0. 超时/抢占/手动终止/在途熔断时优先返回确定归类
    if term_reason == "manual_terminate":
        return "TERMINATED", f"{submitted_gid} 已由控制台手动终止（耗时 {elapsed_s:.0f}s）"
    if term_reason in ("inflight_closed", "inflight_preempted"):
        abort_tag = str(meta.get("inflight_abort_tag") or ("CLOSED" if term_reason == "inflight_closed" else "PREEMPTED")).upper()
        abort_detail = str(meta.get("inflight_abort_detail") or ("题目已关闭或通过" if abort_tag == "CLOSED" else "已被他人抢先提交"))
        return abort_tag, f"{submitted_gid} 在途熔断（{abort_detail}，已切断止损，耗时 {elapsed_s:.0f}s）"
    if term_reason in ("wait_timeout", "preempted"):
        if isinstance(receipt_path, Path) and isinstance(info := query_receipt_status_once(receipt_path, site), dict):
            if verdict := _format_platform_verdict(info, submitted_gid, elapsed_s, total_prefix=True):
                return verdict
        sid_part = f"，sid={str(meta.get('submission_id') or '')[:10]}" if meta.get("submission_id") else ""
        if term_reason == "preempted":
            return "PREEMPTED", f"{submitted_gid} 已保密直传{sid_part}（平台 CI 后台继续核验），因新题到来已主动让出槽位（耗时 {elapsed_s:.0f}s）"
        return "WAIT_TIMEOUT", f"{submitted_gid} 已保密直传{sid_part}（平台 CI 后台继续核验），status --wait 满 {wait_timeout_seconds}s 已自动释放槽位（总耗时 {elapsed_s:.0f}s）"

    try:
        log_text = log_file.read_text(encoding="utf-8", errors="replace")
    except OSError:
        log_text = ""

    if m_res := re.findall(r"\[RESULT:\s*([A-Z_]+)\s*\|\s*([^\]\n]+)\]", log_text):
        tag, detail = m_res[-1]
        norm_tag = tag.strip().upper()
        norm_detail = detail.strip()
        if norm_tag not in ("ACCEPTED", "SUPERSEDED", "REJECTED", "CLOSED") and (
            _is_rate_limit_text(norm_detail) or _is_rate_limit_text(log_text)
        ):
            return "RATE_LIMITED", f"{norm_detail}（触发 429 限流，已转入待补交槽，耗时 {elapsed_s:.0f}s）"
        return norm_tag, f"{norm_detail}（耗时 {elapsed_s:.0f}s）"

    low = log_text.lower()
    if any(k in low for k in ("submission", "submit", "accepted", "superseded")):
        for tid in task_ids[:3]:
            if tid in log_text:
                try:
                    st = run_goldbach_cli(["status", "--problem", problem, "--gap", tid, "--json"], site=site, timeout=15, cwd=work_dir)
                    if verdict := _format_platform_verdict(st, tid, elapsed_s):
                        return verdict
                except Exception:
                    pass

    summary = _extract_summary_line(log_text)
    if re.search(r"accepted\s*\(accepted\)|\[leck\]\s*accepted|权威核验（\*{0,2}accepted\*{0,2}）|最终状态.*accepted", low):
        pts_m = re.search(r"锁定积分[^\d]{0,8}(\d+)|points[_ ]?locked[^\d]{0,8}(\d+)", low)
        pts_str = f"（+{pts_m.group(1) or pts_m.group(2)} 分）" if pts_m else ""
        return "ACCEPTED", f"权威核验通过{pts_str}（耗时 {elapsed_s:.0f}s） | {summary}"
    if "superseded" in low:
        return "SUPERSEDED", f"已被更早提交抢先通过（耗时 {elapsed_s:.0f}s） | {summary}"
    if re.search(r"\brejected\b|核验失败|核验未通过", low):
        return "REJECTED", f"核验未通过（耗时 {elapsed_s:.0f}s） | {summary}"
    if "task_closed" in low or "409" in low or "已关闭" in log_text:
        return "CLOSED", f"任务已被抢先关闭 (409 task_closed，耗时 {elapsed_s:.0f}s) | {summary}"
    if _is_rate_limit_text(log_text):
        return "RATE_LIMITED", f"提交遭遇 429 限流（network_submission_limit，已转入待补交槽，耗时 {elapsed_s:.0f}s） | {summary}"
    if any(k in log_text for k in ("命中红线", "开放猜想", "已跳过", "跳过", "不可做")):
        return "SKIPPED", f"命中红线/主动跳过（耗时 {elapsed_s:.0f}s） | {summary}"
    if "no output produced" in low or "permission" in low:
        return "PERM_DENIED", f"权限/无头执行受阻（exit={rc}，耗时 {elapsed_s:.0f}s） | {summary}"
    if rc != 0:
        if "timeout" in low or "timed out" in low or elapsed_s >= 1490:
            return "TIMEOUT", f"执行超时中止（exit={rc}，耗时 {elapsed_s:.0f}s） | {summary}"
        return "ERROR", f"异常退出（exit={rc}，耗时 {elapsed_s:.0f}s） | {summary}"
    if not log_text.strip():
        return "EMPTY", f"无日志输出（exit={rc}，耗时 {elapsed_s:.0f}s）"
    return "DONE", f"已完成（exit={rc}，耗时 {elapsed_s:.0f}s） | {summary}"


def format_agy_model_label(agy_model: str, agy_effort: str = "", *, sep: str = "/") -> str:
    """统一格式化模型与思考强度展示；若 agy_model 已以 -{agy_effort} 结尾则不重复拼接。"""
    model = (agy_model or "").strip()
    effort = (agy_effort or "").strip()
    if not model:
        return "--"
    if not effort or model.lower().endswith(f"-{effort.lower()}"):
        return model
    return f"{model}{sep}{effort}"


def _extract_points_from_detail(detail: str, fallback: int | None = None) -> int | None:
    if detail:
        m = re.search(
            r"(?:points\s*=\s*|[\"']?points_locked[\"']?\s*[:=]\s*|锁定积分\s*[:=：]?\s*[`\*]*|锁定分值\s*[:=：]?\s*[`\*]*|\+)(\d+)",
            detail,
            flags=re.IGNORECASE,
        )
        if m:
            try:
                return int(m.group(1))
            except ValueError:
                pass
    return fallback


def launch_agy_worker(
    agy_bin: str,
    problem: str,
    task_ids: list[str],
    guard: AgyConcurrencyGuard,
    site: str,
    *,
    parallel_mode: bool = False,
    wait_timeout_seconds: int = DEFAULT_WAIT_TIMEOUT_SECONDS,
    agy_model: str = "gemini-4-neon-high",
    agy_effort: str = DEFAULT_AGY_EFFORT,
    submit_model: str = "gemini-4-neon",
    fastpass_difficulty_tag: str = "",
    allow_pending: bool = False,
    prepared_snapshot: dict[str, Any] | None = None,
    candidate_points: int | None = None,
    preferred_slot: int | None = None,
    on_slot_released: Callable[[int, str], None] | None = None,
    on_task_finished: Callable[[dict[str, Any]], None] | None = None,
    on_quota_updated: Callable[[dict[str, Any]], None] | None = None,
    on_rate_limited: Callable[[dict[str, Any]], None] | None = None,
    on_handoff_usage: Callable[[str, str, dict[str, int]], None] | None = None,
) -> bool:
    lead_id = task_ids[0]
    slot_idx = guard.try_acquire(f"{problem}:{lead_id}", preferred_slot=preferred_slot)
    if slot_idx is None:
        log(
            f"并发槽位已满或任务重复（当前活跃: {guard.active_task or '另一进程任务'}），"
            f"跳过自动启动 agy（[{problem}] {lead_id}），已改用剪贴板/提示通知。"
        )
        fallback_prompt = build_attack_prompt(
            task_ids, problem, site, work_dir=WORK_DIR, parallel_mode=parallel_mode,
            wait_timeout_seconds=wait_timeout_seconds, submit_model=submit_model,
            fastpass_difficulty_tag=fastpass_difficulty_tag, allow_pending=allow_pending,
            prepared_snapshot=prepared_snapshot,
        )
        log(f"抢题指令复制到剪贴板: {'成功' if copy_to_clipboard_windows(fallback_prompt) else '失败'}")
        return False

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    ts = datetime.now().strftime("%Y%m%d_%H%M%S")
    log_file = LOG_DIR / f"{lead_id}{f'_slot{slot_idx}' if parallel_mode else ''}_{ts}.log"

    def _run() -> None:
        work_dir = WORK_DIR
        prechecked_branch = ""
        run_usage: dict[str, int] = {}
        finish_summary: tuple[str, str, str, str, float, int | None] | None = None
        t_start = time.monotonic()
        try:
            started_wall_ts = time.time()
            if parallel_mode:
                prechecked_branch = f"proof/{lead_id}"
                work_dir = prepare_slot_worktree(slot_idx, branch_name=prechecked_branch)
            guard.register_runtime(
                slot_idx,
                problem=problem,
                task_ids=task_ids,
                work_dir=work_dir,
                started_wall_ts=started_wall_ts,
                log_file=log_file,
                agy_model=agy_model,
                agy_effort=agy_effort,
                fastpass_tag=fastpass_difficulty_tag,
                started_mono=t_start,
                candidate_points=candidate_points,
            )
            prompt = build_attack_prompt(
                task_ids, problem, site, work_dir=work_dir, parallel_mode=parallel_mode,
                wait_timeout_seconds=wait_timeout_seconds, submit_model=submit_model,
                fastpass_difficulty_tag=fastpass_difficulty_tag, allow_pending=allow_pending,
                prepared_snapshot=prepared_snapshot, prechecked_branch=prechecked_branch,
            )
            slot_desc = f" [槽位 #{slot_idx} | {work_dir.name}]" if parallel_mode else ""
            fast_desc = f" [{fastpass_difficulty_tag}直通]" if fastpass_difficulty_tag else ""
            log(f"启动 agy 自动攻关{slot_desc}{fast_desc} [{problem}] {lead_id} (model={format_agy_model_label(agy_model, agy_effort)})，日志输出至: {log_file}")

            def _on_stream_status_wait(gid: str) -> None:
                receipt = find_uploaded_submission_receipt(work_dir, set(task_ids), started_wall_ts)
                r_path = receipt["receipt_path"] if receipt else None
                guard.mark_status_waiting(
                    slot_idx,
                    gap_id=(receipt["gap_id"] if receipt else (gid or lead_id)),
                    submission_id=(receipt["submission_id"] if receipt else None),
                    receipt_path=r_path,
                    wait_started_wall_ts=(float(receipt["mtime"]) if receipt else None),
                    source="stream+receipt" if receipt else "stream",
                )
                # 若流式日志尚未捕获到锁定分值，异步轻查一次收据状态以校准平台实际锁定分
                if isinstance(r_path, Path) and guard.get_slot_outcome_meta(slot_idx).get("locked_points") is None:
                    def _sync_receipt_points() -> None:
                        info = query_receipt_status_once(r_path, site)
                        if isinstance(info, dict) and isinstance(info.get("points"), int):
                            guard.update_slot_points(slot_idx, int(info["points"]), source="status")

                    threading.Thread(target=_sync_receipt_points, daemon=True, name=f"sync-pts-{slot_idx}").start()

            def _on_stream_locked_points(pts: int) -> None:
                guard.update_slot_points(slot_idx, pts, source="submit")

            agy_cmd = [agy_bin, "--model", agy_model]
            if agy_effort:
                agy_cmd.extend(["--effort", agy_effort])
            agy_cmd.extend(["--dangerously-skip-permissions", "--output-format", "stream-json", "--print-timeout", "25m", "-p", prompt])

            with log_file.open("w", encoding="utf-8") as fh:
                proc = subprocess.Popen(
                    agy_cmd, cwd=str(SCRIPT_DIR), env=build_cli_env(site),
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    text=True, encoding="utf-8", errors="replace", bufsize=1,
                    **_hidden_subprocess_kwargs(),
                )
                guard.bind_process(slot_idx, proc, work_dir=work_dir)
                if proc.stdout is not None:
                    stream_agy_output_to_log(
                        proc.stdout,
                        fh,
                        on_status_wait=_on_stream_status_wait,
                        on_locked_points=_on_stream_locked_points,
                        usage_out=run_usage,
                    )
                rc = proc.wait()

            elapsed_s = time.monotonic() - t_start
            outcome_meta = guard.get_slot_outcome_meta(slot_idx)
            status_tag, detail = summarize_agy_outcome(
                problem, task_ids, rc, log_file, site, elapsed_s, work_dir=work_dir,
                outcome_meta=outcome_meta, wait_timeout_seconds=wait_timeout_seconds,
            )
            # 结算分值优先级：终态平台实得分 -> 槽位已校准锁定分 -> 终态收据查询 -> 列表预估分
            final_pts = _extract_points_from_detail(detail, None)
            if final_pts is None:
                locked_pts = outcome_meta.get("locked_points")
                if isinstance(locked_pts, int):
                    final_pts = locked_pts
            if final_pts is None and status_tag in ("ACCEPTED", "WAIT_TIMEOUT", "PREEMPTED"):
                rp = outcome_meta.get("receipt_path")
                if isinstance(rp, Path):
                    info_fin = query_receipt_status_once(rp, site)
                    if isinstance(info_fin, dict) and isinstance(info_fin.get("points"), int):
                        final_pts = int(info_fin["points"])
            if final_pts is None:
                final_pts = candidate_points
            elif isinstance(candidate_points, int) and final_pts != candidate_points and outcome_meta.get("locked_points") != final_pts:
                log(f"[分值校准] [{problem}] {lead_id} 结算分值校准：列表 {candidate_points} -> 实得/锁定 {final_pts}")

            # 429 限流保全：在释放 slot worktree 之前，自动保存本地成品分支/commit 并转入独立待补交槽
            if status_tag == "RATE_LIMITED" and on_rate_limited is not None:
                try:
                    preserved = preserve_rate_limited_proof(work_dir, lead_id)
                    on_rate_limited({
                        "problem": problem,
                        "task_id": lead_id,
                        "branch_name": preserved.get("branch_name") or prechecked_branch,
                        "commit_sha": preserved.get("commit_sha") or "",
                        "source_branch": preserved.get("source_branch") or prechecked_branch,
                        "submit_model": submit_model,
                        "agy_model": agy_model,
                        "agy_effort": agy_effort,
                        "points": final_pts,
                        "log_file": log_file.name,
                        "last_error": "429 network_submission_limit",
                    })
                except Exception as exc_rl:
                    log(f"[429补交] 保全 [{problem}] {lead_id} 成品异常（忽略）: {exc_rl}")
            finish_summary = (slot_desc, status_tag, detail, format_agy_token_usage(run_usage), elapsed_s, final_pts)
        except Exception as exc:
            elapsed_s = time.monotonic() - t_start
            err_msg = f"启动或运行 agy 失败（槽位 #{slot_idx} [{problem}] {lead_id}）: {exc}"
            log(err_msg)
            if not log_file.exists():
                try:
                    log_file.write_text(f"[{now_str()}] [ERROR] {err_msg}\n", encoding="utf-8")
                except OSError:
                    pass
            finish_summary = (f" [槽位 #{slot_idx}]" if parallel_mode else "", "ERROR", str(exc), "", elapsed_s, candidate_points)
        finally:
            # 优先毫秒级释放槽位，确保新题抢占与溢出接力零延迟；额度查询放在独立后台线程异步输出
            release_reason = guard.release(slot_idx, expected_task_id=f"{problem}:{lead_id}")
            in_tok = int(run_usage.get("input_tokens", 0) or 0)
            out_tok = int(run_usage.get("output_tokens", 0) or 0)
            think_tok = int(run_usage.get("thinking_tokens", 0) or 0)
            cache_tok = int(run_usage.get("cache_read_tokens", 0) or 0)
            total_tok = int(run_usage.get("total_tokens", 0) or 0) or (in_tok + out_tok)
            usage_payload = {
                "total": total_tok,
                "input": in_tok,
                "output": out_tok,
                "thinking": think_tok,
                "cache_read": cache_tok,
            }
            if release_reason == "handoff_bg_verify":
                # 已移交后台静默核验池：回填 Token 消耗，不重复写入历史战报，等待后台静默核验统一结算
                if on_handoff_usage is not None:
                    try:
                        on_handoff_usage(problem, lead_id, usage_payload)
                    except Exception:
                        pass
                log(
                    f"[后台核验] 槽位 #{slot_idx} [{problem}] {lead_id} 已完成让位释放（消耗={format_agy_token_usage(run_usage) or '0'}），"
                    f"后台静默核验继续跟踪最终裁决。"
                )
            elif finish_summary is not None:
                f_slot_desc, f_status_tag, f_detail, f_usage_str, f_elapsed_s, f_final_pts = finish_summary
                if on_task_finished is not None:
                    try:
                        on_task_finished({
                            "id": f"{ts}_{lead_id}_{slot_idx}",
                            "finished_at": now_str(),
                            "finished_ts": time.time(),
                            "problem": problem,
                            "task_id": lead_id,
                            "task_ids": list(task_ids),
                            "slot": slot_idx,
                            "agy_model": agy_model,
                            "agy_effort": agy_effort,
                            "submit_model": submit_model,
                            "status": f_status_tag,
                            "detail": f_detail,
                            "points": f_final_pts,
                            "elapsed_seconds": round(f_elapsed_s, 1),
                            "usage": usage_payload,
                            "log_file": log_file.name,
                        })
                    except Exception:
                        pass

                def _emit_finish_log() -> None:
                    quota_data = fetch_agy_quota_structured(agy_bin, timeout=18)
                    if on_quota_updated is not None and quota_data.get("available"):
                        try:
                            on_quota_updated(quota_data)
                        except Exception:
                            pass
                    quota_str = format_quota_summary_from_structured(quota_data, agy_model)
                    usage_part = f" | 本题消耗={f_usage_str}" if f_usage_str else ""
                    quota_part = f" | 剩余额度={quota_str}" if quota_str else ""
                    log(
                        f"agy 任务结束{f_slot_desc} [{problem}] {lead_id} | 状态={f_status_tag} | "
                        f"{f_detail}{usage_part}{quota_part}\n  日志: {log_file}"
                    )

                threading.Thread(target=_emit_finish_log, daemon=True, name=f"agy-quota-log-{slot_idx}").start()
            if on_slot_released is not None:
                try:
                    on_slot_released(slot_idx, release_reason)
                except Exception as exc:
                    log(f"[槽位回调] 槽位 #{slot_idx} 释放后续处理异常（忽略）: {exc}")

    threading.Thread(target=_run, daemon=True).start()
    return True


def start_wait_watchdog(
    guard: AgyConcurrencyGuard,
    wait_timeout_seconds: int | Callable[[], int],
    stop_event: threading.Event,
    poll_interval: float = 2.0,
) -> threading.Thread:
    """后台看门狗线程：每 2 秒巡检并执行 status --wait 超时自动释放。"""
    def _loop() -> None:
        while not stop_event.wait(poll_interval):
            try:
                cur_timeout = wait_timeout_seconds() if callable(wait_timeout_seconds) else int(wait_timeout_seconds)
                guard.enforce_wait_timeouts(cur_timeout)
            except Exception as exc:
                log(f"[等待看门狗] 巡检异常（忽略并继续）: {exc}")

    th = threading.Thread(target=_loop, daemon=True, name="status-wait-watchdog")
    th.start()
    return th


# ---------------------------------------------------------------------------
# CLI 参数解析与主监控循环
# ---------------------------------------------------------------------------

def parse_problems(args: argparse.Namespace) -> list[str]:
    raw = args.problem or args.problems or ""
    items = [p.strip() for p in raw.split(",") if p.strip()]
    return items or list(DEFAULT_PROBLEMS)


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="多研究台新题监控脚本（默认每 60 秒扫描全部 11 个有效研究台）。")
    parser.add_argument("--problems", default=",".join(DEFAULT_PROBLEMS), help="逗号分隔的研究台列表，默认全部 11 个有效研究台")
    parser.add_argument("--problem", default=None, help="（兼容旧参数）若指定则仅监控该单个研究台（也支持逗号分隔）")
    parser.add_argument("--mode", choices=("catalogue", "tasks"), default="catalogue", help="catalogue=官方推荐的缓存清单增量监控（可捕获全部新题）；tasks=直接拉取 tasks --compact")
    parser.add_argument("--limit", type=int, default=100, help="tasks 模式下的 --limit 参数，默认 100")
    parser.add_argument("--interval", type=int, default=60, help="轮询间隔（秒），默认 60")
    parser.add_argument("--max-points", type=int, default=450, help="筛选候选的实时积分上限（catalogue/tasks 均生效），默认 450")
    parser.add_argument("--workers", type=int, default=6, help="并发拉取研究台的线程数，默认 6")
    parser.add_argument("--parallel", action="store_true", help="显式开启多 agy 并行攻关模式（默认不开启；开启后为每个并行槽位自动创建独立 git worktree 避免分支冲突）")
    parser.add_argument("--max-parallel", type=int, default=2, help="开启 --parallel 时最多同时运行的 agy 数量（默认 2，建议 2~4）")
    parser.add_argument("--no-overflow", action="store_true", help="关闭并行满槽后的溢出接力队列（默认开启）")
    parser.add_argument("--overflow-max-size", type=int, default=0, help="溢出接力队列最多保留的排队题数（0~50，默认 0 表示不限）")
    parser.add_argument("--prewarm-interval", type=int, default=180, help="后台自动执行轻量 `git fetch --no-tags origin main` 预热的间隔（秒，默认 180；设为 0 关闭）")
    parser.add_argument("--lean-warmup-interval", type=int, default=DEFAULT_LEAN_WARMUP_INTERVAL, help="空闲时后台预热 lean.exe 与高频 Mathlib .olean 页缓存的间隔（秒，默认 300；设为 0 关闭）")
    parser.add_argument("--wait-timeout", type=int, default=DEFAULT_WAIT_TIMEOUT_SECONDS, help="提交后 status --wait 最多维持时间（秒，默认 600 即 10 分钟；设为 0 则仅保留新题抢占）")
    parser.add_argument("--agy-model", "--model", dest="agy_model", default=DEFAULT_AGY_MODEL, help="调用 agy 使用的模型（默认 neon，支持 neon/helium/carbon/hydrogen/opus/sonnet/orchestrator-neon/orchestrator 或 `agy models` 完整 ID）")
    parser.add_argument("--agy-effort", "--effort", dest="agy_effort", choices=VALID_AGY_EFFORTS, default=None, help="调用 agy 的思考强度（默认 high；支持 none/low/medium/high/xhigh/max）")
    parser.add_argument("--submit-model", default=None, help="可选：覆盖提交给 Goldbach 平台的 --model 归因 ID（默认自动匹配当前 agy 模型）")
    parser.add_argument("--site", default=DEFAULT_SITE, help=f"研究台 URL，默认 {DEFAULT_SITE}")
    parser.add_argument("--include-conjectures", action="store_true", help="不过滤 ID 中含 conjecture/open/frontier 的题目")
    parser.add_argument("--no-prefilter", action="store_true", help="禁用新增题的 prepare 自动预筛（恢复全量通知）")
    parser.add_argument("--allow-research", action="store_true", help="预筛时放行标注为研究级/前沿难题的题目")
    parser.add_argument("--allow-target", action="store_true", help="预筛时放行 role=target 的终极总目标")
    parser.add_argument("--allow-pending", action="store_true", help="允许攻关已有 pending_verifications > 0 的题目（默认严格跳过并熔断）")
    parser.add_argument("--notify-only", action="store_true", help="即使检测到 agy 也仅复制剪贴板并弹窗提醒")
    parser.add_argument("--no-popup", action="store_true", help="禁用 Windows 弹窗（仅提示音+日志+剪贴板）")
    parser.add_argument("--once", action="store_true", help="仅执行一轮检测后退出（用于初始化基线或测试）")
    parser.add_argument("--web", action="store_true", help="启动本地 Web 控制台模式（绑定 127.0.0.1，支持实时监控、配置与槽位控制）")
    parser.add_argument("--port", type=int, default=DEFAULT_WEB_PORT, help=f"本地 Web 控制台监听端口（配合 --web 使用，默认 {DEFAULT_WEB_PORT}）")
    parser.add_argument("--no-browser", action="store_true", help="配合 --web 使用：启动服务后不自动弹出浏览器窗口")
    return parser.parse_args(argv)


def poll_all_problems(
    problems: list[str],
    args: argparse.Namespace,
) -> tuple[dict[str, tuple[set[str], list[dict[str, Any]], set[str] | None]], dict[str, str]]:
    results: dict[str, tuple[set[str], list[dict[str, Any]], set[str] | None]] = {}
    errors: dict[str, str] = {}
    with ThreadPoolExecutor(max_workers=max(1, min(args.workers, len(problems)))) as pool:
        fut_map = {
            pool.submit(
                fetch_poll_snapshot,
                args.mode,
                prob,
                args.limit,
                args.max_points,
                args.include_conjectures,
                args.site,
                allow_pending=bool(getattr(args, "allow_pending", False)),
            ): prob
            for prob in problems
        }
        for fut in as_completed(fut_map):
            prob = fut_map[fut]
            try:
                results[prob] = fut.result()
            except Exception as exc:
                errors[prob] = str(exc)
    return results, errors


def default_engine_config() -> dict[str, Any]:
    return {
        "problems": list(DEFAULT_PROBLEMS),
        "mode": "catalogue",
        "limit": 100,
        "interval": 60,
        "max_points": 450,
        "workers": 6,
        "parallel": False,
        "max_parallel": 2,
        "overflow_enabled": True,
        "overflow_max_size": 0,
        "prewarm_interval": 180,
        "lean_warmup_interval": DEFAULT_LEAN_WARMUP_INTERVAL,
        "wait_timeout": DEFAULT_WAIT_TIMEOUT_SECONDS,
        "agy_model": DEFAULT_AGY_MODEL,
        "agy_effort": None,
        "submit_model": None,
        "site": DEFAULT_SITE,
        "include_conjectures": False,
        "no_prefilter": False,
        "allow_research": False,
        "allow_target": False,
        "allow_pending": False,
        "notify_only": False,
        "no_popup": False,
    }


def config_from_cli_args(args: argparse.Namespace) -> dict[str, Any]:
    cfg = default_engine_config()
    cfg.update({
        "problems": parse_problems(args),
        "mode": args.mode,
        "limit": args.limit,
        "interval": max(60, int(args.interval)),
        "max_points": int(args.max_points),
        "workers": max(1, int(args.workers)),
        "parallel": bool(args.parallel),
        "max_parallel": max(1, int(args.max_parallel)),
        "overflow_enabled": not bool(getattr(args, "no_overflow", False)),
        "overflow_max_size": max(0, min(50, int(getattr(args, "overflow_max_size", 0) or 0))),
        "prewarm_interval": max(0, int(args.prewarm_interval)),
        "lean_warmup_interval": max(0, int(args.lean_warmup_interval)),
        "wait_timeout": max(0, int(args.wait_timeout)),
        "agy_model": args.agy_model,
        "agy_effort": args.agy_effort,
        "submit_model": args.submit_model,
        "site": args.site,
        "include_conjectures": bool(args.include_conjectures),
        "no_prefilter": bool(args.no_prefilter),
        "allow_research": bool(args.allow_research),
        "allow_target": bool(args.allow_target),
        "allow_pending": bool(args.allow_pending),
        "notify_only": bool(args.notify_only),
        "no_popup": bool(args.no_popup),
    })
    return cfg


def load_web_config(path: Path = WEB_CONFIG_FILE) -> dict[str, Any]:
    base = default_engine_config()
    if not path.is_file():
        return base
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(raw, dict):
            validated, _, _ = validate_config_patch(base, {k: v for k, v in raw.items() if k in base})
            return validated
    except Exception as exc:
        log(f"警告：读取 Web 配置文件 {path.name} 失败，将使用默认配置（{exc}）")
    return base


_NEXT_TASK_CONFIG_KEYS = frozenset({"agy_model", "agy_effort", "submit_model"})


def _parse_bool_strict(key: str, val: Any) -> bool:
    if isinstance(val, bool):
        return val
    raise ValueError(f"配置项 {key} 必须为布尔值")


def _parse_int_range(key: str, val: Any, lo: int, hi: int | None = None) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"配置项 {key} 必须为整数")
    if val < lo or (hi is not None and val > hi):
        bound = f"{lo}~{hi}" if hi is not None else f">= {lo}"
        raise ValueError(f"配置项 {key} 超出允许范围（要求 {bound}）")
    return val


def validate_config_patch(
    current: dict[str, Any],
    partial: dict[str, Any],
) -> tuple[dict[str, Any], list[str], list[str]]:
    """校验局部配置更新，返回 (合并后的新配置, 立即生效字段列表, 下一题生效字段列表)。"""
    if not isinstance(partial, dict):
        raise ValueError("配置请求体必须为 JSON 对象")
    # 静默忽略已移除的历史 TTL 字段，确保旧配置平滑兼容
    deprecated_keys = {"overflow_ttl", "overflow_queue_ttl"}
    partial = {k: v for k, v in partial.items() if k not in deprecated_keys}
    allowed_keys = set(default_engine_config().keys())
    if unknown := sorted(set(partial.keys()) - allowed_keys):
        raise ValueError(f"包含未知配置项: {', '.join(unknown)}")

    merged = dict(current)
    for k, v in partial.items():
        if k == "problems":
            if isinstance(v, str):
                items = [p.strip() for p in v.split(",") if p.strip()]
            elif isinstance(v, list) and all(isinstance(x, str) for x in v):
                items = [x.strip() for x in v if x.strip()]
            else:
                raise ValueError("配置项 problems 必须为非空字符串数组或逗号分隔字符串")
            if not items:
                raise ValueError("至少需要勾选 1 个研究台")
            merged[k] = list(dict.fromkeys(items))
        elif k == "mode":
            if v not in ("catalogue", "tasks"):
                raise ValueError("配置项 mode 仅支持 catalogue 或 tasks")
            merged[k] = v
        elif k == "limit":
            merged[k] = _parse_int_range(k, v, 1, 500)
        elif k == "interval":
            merged[k] = _parse_int_range(k, v, 60, 86400)
        elif k == "max_points":
            merged[k] = _parse_int_range(k, v, 0, 100000)
        elif k == "workers":
            merged[k] = _parse_int_range(k, v, 1, 16)
        elif k == "max_parallel":
            merged[k] = _parse_int_range(k, v, 1, 8)
        elif k == "overflow_max_size":
            merged[k] = _parse_int_range(k, v, 0, 50)
        elif k in ("prewarm_interval", "lean_warmup_interval", "wait_timeout"):
            merged[k] = _parse_int_range(k, v, 0, 86400)
        elif k == "agy_model":
            if not isinstance(v, str) or not v.strip():
                raise ValueError("配置项 agy_model 必须为非空字符串")
            merged[k] = v.strip()
        elif k == "agy_effort":
            if v is None or (isinstance(v, str) and not v.strip()):
                merged[k] = None
            elif isinstance(v, str) and v.strip().lower() in VALID_AGY_EFFORTS:
                merged[k] = v.strip().lower()
            else:
                raise ValueError(f"配置项 agy_effort 仅支持 {', '.join(VALID_AGY_EFFORTS)} 或 null")
        elif k == "submit_model":
            if v is None or (isinstance(v, str) and not v.strip()):
                merged[k] = None
            elif isinstance(v, str):
                merged[k] = v.strip()
            else:
                raise ValueError("配置项 submit_model 必须为字符串或 null")
        elif k == "site":
            if not isinstance(v, str) or not v.strip().startswith(("http://", "https://")):
                raise ValueError("配置项 site 必须是以 http:// 或 https:// 开头的 URL")
            merged[k] = v.strip().rstrip("/")
        else:
            merged[k] = _parse_bool_strict(k, v)

    # 校验模型与思考强度组合是否有效
    resolve_agy_model_config(merged["agy_model"], merged["agy_effort"], merged["submit_model"])

    changed = [k for k in partial.keys() if merged.get(k) != current.get(k)]
    applied_now = [k for k in changed if k not in _NEXT_TASK_CONFIG_KEYS]
    next_task = [k for k in changed if k in _NEXT_TASK_CONFIG_KEYS]
    return merged, applied_now, next_task


def load_history_records(path: Path = HISTORY_FILE) -> list[dict[str, Any]]:
    if not path.is_file():
        return []
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        items = data.get("items") if isinstance(data, dict) else (data if isinstance(data, list) else [])
        if isinstance(items, list):
            return [x for x in items if isinstance(x, dict)][:MAX_HISTORY_ITEMS]
    except Exception:
        pass
    return []


def save_history_records(records: list[dict[str, Any]], path: Path = HISTORY_FILE) -> None:
    try:
        _atomic_write_json(path, {"updated_at": now_str(), "count": len(records), "items": records[:MAX_HISTORY_ITEMS]})
    except Exception as exc:
        log(f"警告：保存历史战报 {path.name} 失败: {exc}")


def load_rate_state(
    path: Path = RATE_STATE_FILE,
    *,
    history_records: list[dict[str, Any]] | None = None,
    window_seconds: int = RATE_LIMIT_WINDOW_SECONDS,
) -> tuple[list[float], list[dict[str, Any]]]:
    """加载近 60 分钟 ACCEPTED 时间戳与 429 待补交队列（重启自动清理过期记录并恢复中断的 submitting 状态）。"""
    now_ts = time.time()
    cutoff = now_ts - float(window_seconds)
    accepted_ts: list[float] = []
    resubmit_items: list[dict[str, Any]] = []
    loaded_file = False
    if path.is_file():
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                loaded_file = True
                for raw_t in data.get("accepted_timestamps") or []:
                    if isinstance(raw_t, (int, float)) and float(raw_t) > cutoff:
                        accepted_ts.append(float(raw_t))
                for raw_it in data.get("resubmit_queue") or []:
                    if isinstance(raw_it, dict) and raw_it.get("task_id"):
                        item = dict(raw_it)
                        if item.get("status") == "submitting":
                            item["status"] = "waiting"
                        resubmit_items.append(item)
        except Exception as exc:
            log(f"警告：读取限流补交状态 {path.name} 失败，将使用空状态（{exc}）")

    # 首次无状态文件时，从已有历史战报导入近 60 分钟内 ACCEPTED 记录，立即获得准确窗口计数
    if not loaded_file and history_records:
        for rec in history_records:
            if not isinstance(rec, dict):
                continue
            if str(rec.get("status") or "").upper() != "ACCEPTED":
                continue
            fts = rec.get("finished_ts")
            if isinstance(fts, (int, float)) and float(fts) > cutoff:
                accepted_ts.append(float(fts))

    accepted_ts.sort()
    return accepted_ts, resubmit_items


def save_rate_state(
    accepted_ts: list[float],
    resubmit_queue: list[dict[str, Any]],
    path: Path = RATE_STATE_FILE,
    *,
    window_seconds: int = RATE_LIMIT_WINDOW_SECONDS,
) -> None:
    try:
        cutoff = time.time() - float(window_seconds)
        fresh_ts = sorted(float(t) for t in accepted_ts if float(t) > cutoff)
        _atomic_write_json(path, {
            "updated_at": now_str(),
            "accepted_timestamps": fresh_ts,
            "resubmit_queue": resubmit_queue,
        })
    except Exception as exc:
        log(f"警告：保存限流补交状态 {path.name} 失败: {exc}")


def infer_workbench_from_task_id(
    task_id: str,
    known_desks: list[str] | tuple[str, ...] | None = None,
) -> str | None:
    """根据题目代号前缀自动推断所属研究台（按研究台名长度降序匹配，防前缀冲突）。"""
    tid = str(task_id or "").strip().lower()
    if not tid:
        return None
    desks = list(known_desks) if known_desks else list(DEFAULT_PROBLEMS)
    ordered = sorted({str(d).strip().lower() for d in desks if str(d).strip()}, key=len, reverse=True)
    for desk in ordered:
        for prefix in (f"l-{desk}-", f"t-{desk}-", f"c-{desk}-", f"{desk}-"):
            if tid.startswith(prefix):
                return desk
    return None


def load_overflow_queue(path: Path = OVERFLOW_QUEUE_FILE) -> list[dict[str, Any]]:
    """从本地持久化文件恢复溢出接力队列（文件缺失或损坏时安全降级为空列表，绝不阻断启动）。"""
    if not path.is_file():
        return []
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        raw_items = data.get("items") if isinstance(data, dict) else (data if isinstance(data, list) else None)
        if not isinstance(raw_items, list):
            log(f"警告：溢出接力队列持久化文件 {path.name} 格式异常，已降级为空队列。")
            return []
        now_ts = time.time()
        now_mono = time.monotonic()
        restored: list[dict[str, Any]] = []
        seen_keys: set[tuple[str, str]] = set()
        for raw in raw_items:
            if not isinstance(raw, dict):
                continue
            prob = str(raw.get("problem") or "").strip()
            item = raw.get("item")
            if not isinstance(item, dict):
                continue
            tid = str(item.get("id") or "").strip()
            if not prob or not tid:
                continue
            key = (prob, tid)
            if key in seen_keys:
                continue
            seen_keys.add(key)
            enq_ts = raw.get("enqueued_ts")
            if isinstance(enq_ts, (int, float)) and float(enq_ts) > 0:
                elapsed = max(0.0, now_ts - float(enq_ts))
                enq_mono = now_mono - elapsed
                ts_val = float(enq_ts)
            else:
                enq_mono = now_mono
                ts_val = now_ts
            restored.append({
                "problem": prob,
                "item": dict(item),
                "enqueued_mono": enq_mono,
                "enqueued_ts": ts_val,
                "enqueued_at": str(raw.get("enqueued_at") or now_str()),
            })
        return restored
    except Exception as exc:
        log(f"警告：读取溢出接力队列持久化文件 {path.name} 失败，已安全降级为空队列（{exc}）")
        return []


def save_overflow_queue(entries: list[dict[str, Any]], path: Path = OVERFLOW_QUEUE_FILE) -> None:
    """将溢出接力队列原子写入本地 JSON 文件（临时文件 + os.replace）。"""
    try:
        now_ts = time.time()
        now_mono = time.monotonic()
        serializable: list[dict[str, Any]] = []
        for e in entries:
            if not isinstance(e, dict):
                continue
            prob = str(e.get("problem") or "").strip()
            item = e.get("item")
            if not prob or not isinstance(item, dict) or not str(item.get("id") or "").strip():
                continue
            enq_ts = e.get("enqueued_ts")
            if not isinstance(enq_ts, (int, float)) or float(enq_ts) <= 0:
                enq_mono = float(e.get("enqueued_mono") or now_mono)
                enq_ts = max(0.0, now_ts - max(0.0, now_mono - enq_mono))
            serializable.append({
                "problem": prob,
                "item": item,
                "enqueued_at": str(e.get("enqueued_at") or now_str()),
                "enqueued_ts": round(float(enq_ts), 3),
            })
        _atomic_write_json(path, {
            "updated_at": now_str(),
            "count": len(serializable),
            "items": serializable,
        })
    except Exception as exc:
        log(f"警告：保存溢出接力队列 {path.name} 失败: {exc}")


class MonitorEngine:
    """线程安全的多研究台监控与调度核心引擎，同时服务于 CLI 模式与本地 Web 控制台模式。"""

    def __init__(
        self,
        config: dict[str, Any] | None = None,
        *,
        persist_config: bool = False,
        config_path: Path = WEB_CONFIG_FILE,
        history_path: Path = HISTORY_FILE,
        state_path: Path = STATE_FILE,
        lock_path: Path = LOCK_FILE,
        rate_state_path: Path = RATE_STATE_FILE,
        overflow_queue_path: Path = OVERFLOW_QUEUE_FILE,
        hourly_accept_limit: int = DEFAULT_HOURLY_ACCEPT_LIMIT,
    ) -> None:
        self._persist_config = persist_config
        self._config_path = config_path
        self._history_path = history_path
        self._state_path = state_path
        self._rate_state_path = rate_state_path
        self._overflow_queue_path = overflow_queue_path
        self._hourly_accept_limit = max(1, int(hourly_accept_limit))
        self._cfg_lock = threading.Lock()
        base = default_engine_config()
        if config:
            validated, _, _ = validate_config_patch(base, {k: v for k, v in config.items() if k in base})
            self._config = validated
        else:
            self._config = base
        self._model_cfg = resolve_agy_model_config(
            self._config["agy_model"], self._config["agy_effort"], self._config["submit_model"]
        )

        self.agy_bin = find_agy_executable()
        self.events = EventHub()
        self._started_wall = now_str()
        self._started_mono = time.monotonic()

        self._status_lock = threading.Lock()
        self._status = "stopped"  # stopped | running | paused | stopping
        self._scanning = False
        self._next_scan_mono: float | None = None
        self._manual_scan_requested = False

        self._stop_event = threading.Event()
        self._wake_event = threading.Event()
        self._watchdog_stop = threading.Event()
        self._poll_thread: threading.Thread | None = None
        self._watchdog_thread: threading.Thread | None = None

        self._overflow_lock = threading.Lock()
        self._overflow_queue: list[dict[str, Any]] = load_overflow_queue(self._overflow_queue_path)
        self._last_overflow_reconcile_mono: float = 0.0
        self._reconcile_lock = threading.Lock()
        self._patrol_stop = threading.Event()
        self._patrol_wake = threading.Event()
        self._patrol_thread: threading.Thread | None = None
        self._last_reconcile_mono: float = 0.0
        self._backlog_scan_lock = threading.Lock()
        self._backlog_scanning: bool = False
        self._dispatch_lock = threading.Lock()
        self._new_dispatch_active = 0
        self._deferred_released_slots: list[int] = []

        self._seen_lock = threading.Lock()
        self._seen_by_problem: dict[str, set[str]] = load_seen_state(self._state_path)
        self._desk_status: dict[str, dict[str, Any]] = {}
        self._last_scan: dict[str, Any] = {
            "scan_count": 0,
            "last_scan_at": "",
            "last_elapsed_seconds": None,
            "ok_desks": 0,
            "total_desks": len(self._config["problems"]),
            "last_triggered": 0,
            "last_skipped": 0,
            "last_non_candidates": 0,
        }

        self._log_lock = threading.Lock()
        self._log_buffer: deque[dict[str, Any]] = deque(maxlen=MAX_LOG_BUFFER)
        self._history_lock = threading.Lock()
        self._history: list[dict[str, Any]] = load_history_records(self._history_path)
        self._rate_lock = threading.Lock()
        self._accepted_timestamps, self._resubmit_queue = load_rate_state(
            self._rate_state_path, history_records=self._history
        )
        self._resubmit_stop = threading.Event()
        self._resubmit_wake = threading.Event()
        self._resubmit_thread: threading.Thread | None = None
        self._last_resubmit_verify_mono: float = 0.0
        self._last_published_rl_sig: tuple[int, int, int] | None = None
        self._quota_lock = threading.Lock()
        self._quota: dict[str, Any] = {
            "available": False,
            "updated_at": "",
            "updated_ts": 0.0,
            "groups": {},
            "error": "",
        }
        self._models_lock = threading.Lock()
        self._models: dict[str, Any] = build_fallback_models_catalog()
        self._update_lock = threading.Lock()
        self._update_applying = False
        self._update_info: dict[str, Any] = {
            "ok": False,
            "checked": False,
            "has_update": False,
            "current_version": APP_VERSION,
            "latest_version": "",
            "release_notes": "",
            "html_url": f"https://github.com/{resolve_github_repo()}/releases",
            "zip_url": "",
            "repo": resolve_github_repo(),
            "published_at": "",
            "checked_at": "",
            "checked_ts": 0.0,
            "error": "",
        }
        self._stats_lock = threading.Lock()
        self._session_stats: dict[str, Any] = {
            "started_at": self._started_wall,
            "total_runs": 0,
            "accepted": 0,
            "superseded": 0,
            "closed": 0,
            "skipped": 0,
            "rejected": 0,
            "preempted": 0,
            "wait_timeout": 0,
            "terminated": 0,
            "rate_limited": 0,
            "error": 0,
            "total_points": 0,
            "total_tokens": 0,
            "input_tokens": 0,
            "output_tokens": 0,
            "thinking_tokens": 0,
            "cache_read_tokens": 0,
        }

        self._handoff_lock = threading.Lock()
        self._bg_verify_lock = threading.Lock()
        self._bg_verifications: dict[tuple[str, str], dict[str, Any]] = {}
        self._bg_verify_stop = threading.Event()
        self._bg_verify_wake = threading.Event()
        self._bg_verify_thread: threading.Thread | None = None

        self.guard = AgyConcurrencyGuard(
            lock_path,
            max_slots=self._effective_slots(),
            on_state_change=self._on_guard_state_changed,
            on_slot_waiting=self._on_slot_entered_waiting,
        )
        self._log_listener_registered = False
        self._register_log_sink()

    def _register_log_sink(self) -> None:
        if not self._log_listener_registered:
            register_log_listener(self._handle_log_entry)
            self._log_listener_registered = True

    def _handle_log_entry(self, entry: dict[str, Any]) -> None:
        with self._log_lock:
            self._log_buffer.append(entry)
        self.events.publish("log", entry)

    def _on_guard_state_changed(self) -> None:
        self.events.publish("slot", {
            "slots": self.guard.get_slots_snapshot(self.get_wait_timeout()),
            "server_now": round(time.time(), 3),
        })

    def _effective_slots(self, cfg: dict[str, Any] | None = None) -> int:
        c = cfg if cfg is not None else self.get_config()
        return int(c["max_parallel"]) if c.get("parallel") else 1

    @property
    def status(self) -> str:
        with self._status_lock:
            return self._status

    def get_config(self) -> dict[str, Any]:
        with self._cfg_lock:
            c = dict(self._config)
            c["problems"] = list(self._config["problems"])
            return c

    def get_resolved_model(self) -> dict[str, str]:
        with self._cfg_lock:
            return dict(self._model_cfg)

    def get_wait_timeout(self) -> int:
        with self._cfg_lock:
            return int(self._config["wait_timeout"])

    def _cfg_namespace(self, cfg: dict[str, Any]) -> argparse.Namespace:
        return argparse.Namespace(**cfg)

    def log_startup_banner(self) -> None:
        cfg = self.get_config()
        mcfg = self.get_resolved_model()
        if mcfg["warning"]:
            log(f"提示：{mcfg['warning']}")
        effective_slots = self._effective_slots(cfg)
        parallel_desc = f"开启(最多 {effective_slots} 个，热槽位独立 worktree)" if cfg["parallel"] else "关闭(默认单任务)"
        prewarm_desc = f"每 {cfg['prewarm_interval']}s" if cfg["prewarm_interval"] > 0 else "关闭"
        lean_warmup_desc = f"每 {cfg['lean_warmup_interval']}s(空闲)" if cfg["lean_warmup_interval"] > 0 else "关闭"
        skip_pending_desc = "关闭(--allow-pending)" if cfg["allow_pending"] else "开启(预筛+report双层熔断)"
        wait_desc = f"{cfg['wait_timeout']}s(可被新题抢占)" if cfg["wait_timeout"] > 0 else "无上限(可被新题抢占)"
        probs = cfg["problems"]
        log(
            f"监控启动 | problems={len(probs)} ({','.join(probs)}) | mode={cfg['mode']} | "
            f"interval={cfg['interval']}s | max_points={cfg['max_points']} | prewarm={prewarm_desc} | "
            f"lean_warmup={lean_warmup_desc} | skip_pending={skip_pending_desc} | "
            f"wait_timeout={wait_desc} | parallel={parallel_desc} | "
            f"agy_model={mcfg['agy_model']}(effort={mcfg['agy_effort'] or 'default'}, submit={mcfg['submit_model']}) | "
            f"site={cfg['site']} | agy={'已找到: ' + self.agy_bin if self.agy_bin else '未安装（降级为剪贴板+弹窗）'}"
        )

    def _prepare_workspace_once(self) -> None:
        if (WORK_DIR / ".git").exists() and (masked := mask_windows_case_collisions(WORK_DIR)):
            log(f"[Windows兼容] 已在主仓库屏蔽 {masked} 个大小写冲突路径，避免 submit 误报脏工作区。")

    def _on_git_prewarm_ready(self) -> None:
        cfg = self.get_config()
        if cfg["parallel"]:
            prewarm_idle_slot_worktrees(self._effective_slots(cfg), self.guard)

    def _on_prewarm_done(self, _ok: bool) -> None:
        self.events.publish("state", {"prewarm": get_prewarm_status()})

    def _record_task_finished(self, record: dict[str, Any]) -> None:
        with self._history_lock:
            self._history.insert(0, record)
            del self._history[MAX_HISTORY_ITEMS:]
            snapshot = list(self._history)
        save_history_records(snapshot, self._history_path)

        tag = str(record.get("status") or "").upper()
        usage = record.get("usage") if isinstance(record.get("usage"), dict) else {}
        pts = record.get("points")
        with self._stats_lock:
            self._session_stats["total_runs"] += 1
            stat_key = {
                "ACCEPTED": "accepted",
                "SUPERSEDED": "superseded",
                "CLOSED": "closed",
                "SKIPPED": "skipped",
                "REJECTED": "rejected",
                "PREEMPTED": "preempted",
                "WAIT_TIMEOUT": "wait_timeout",
                "TERMINATED": "terminated",
                "RATE_LIMITED": "rate_limited",
            }.get(tag, "error")
            self._session_stats[stat_key] = int(self._session_stats.get(stat_key, 0)) + 1
            if tag == "ACCEPTED" and isinstance(pts, int) and pts > 0:
                self._session_stats["total_points"] += pts
            self._session_stats["total_tokens"] += int(usage.get("total") or 0)
            self._session_stats["input_tokens"] += int(usage.get("input") or 0)
            self._session_stats["output_tokens"] += int(usage.get("output") or 0)
            self._session_stats["thinking_tokens"] += int(usage.get("thinking") or 0)
            self._session_stats["cache_read_tokens"] += int(usage.get("cache_read") or 0)
            stats_copy = dict(self._session_stats)

        if tag == "ACCEPTED":
            fts = record.get("finished_ts")
            self._record_accept_timestamp(float(fts) if isinstance(fts, (int, float)) else time.time())
        self.events.publish("history", {"record": record, "stats": stats_copy})

    def _persist_rate_state_locked(self) -> None:
        if self._persist_config or self._rate_state_path != RATE_STATE_FILE:
            save_rate_state(self._accepted_timestamps, self._resubmit_queue, self._rate_state_path)

    def _prune_accepted_locked(self, now_ts: float | None = None) -> None:
        cur = time.time() if now_ts is None else float(now_ts)
        cutoff = cur - float(RATE_LIMIT_WINDOW_SECONDS)
        self._accepted_timestamps = sorted(t for t in self._accepted_timestamps if t > cutoff)

    def _record_accept_timestamp(self, ts: float | None = None) -> dict[str, Any]:
        val = time.time() if ts is None else float(ts)
        with self._rate_lock:
            self._accepted_timestamps.append(val)
            self._prune_accepted_locked()
            self._persist_rate_state_locked()
            rl_snap = self._build_rate_limit_snapshot_locked()
            self._last_published_rl_sig = (
                int(rl_snap["recent_accept_count"]),
                int(rl_snap["limit"]),
                int(rl_snap["next_available_in"]),
            )
        self.events.publish("state", {"rate_limit": rl_snap})
        return rl_snap

    def _build_rate_limit_snapshot_locked(self, now_ts: float | None = None) -> dict[str, Any]:
        cur = time.time() if now_ts is None else float(now_ts)
        self._prune_accepted_locked(cur)
        cnt = len(self._accepted_timestamps)
        lim = self._hourly_accept_limit
        if cnt >= lim and self._accepted_timestamps:
            # 第 (cnt - lim) 条记录滑出 60 分钟窗口后，计数将降至 lim - 1
            release_ts = self._accepted_timestamps[cnt - lim] + float(RATE_LIMIT_WINDOW_SECONDS)
            rem = max(0.0, release_ts - cur)
            next_in = int(rem) + (1 if rem > int(rem) else 0)
        else:
            next_in = 0
        return {
            "window_minutes": RATE_LIMIT_WINDOW_SECONDS // 60,
            "window_seconds": RATE_LIMIT_WINDOW_SECONDS,
            "limit": lim,
            "recent_accept_count": cnt,
            "accept_timestamps": [round(float(t), 3) for t in self._accepted_timestamps],
            "server_ts": round(cur, 3),
            "next_available_in": next_in,
            "next_slot_available_in": next_in,
        }

    def prune_rate_window_and_publish(self, now_ts: float | None = None) -> tuple[bool, dict[str, Any]]:
        """修剪 60 分钟滑动窗口过期时间戳；若计数或限流状态变化则持久化、广播 SSE 并按需唤醒补交。"""
        with self._rate_lock:
            prev_cnt = len(self._accepted_timestamps)
            prev_sig = self._last_published_rl_sig
            rl_snap = self._build_rate_limit_snapshot_locked(now_ts)
            cur_cnt = int(rl_snap["recent_accept_count"])
            cur_lim = int(rl_snap["limit"])
            cur_next = int(rl_snap["next_available_in"])
            pruned = cur_cnt < prev_cnt
            cur_sig = (cur_cnt, cur_lim, cur_next)
            should_publish = False
            if pruned:
                self._persist_rate_state_locked()
                should_publish = True
            elif prev_sig is None:
                self._last_published_rl_sig = cur_sig
            elif prev_sig[0] != cur_cnt or prev_sig[1] != cur_lim or (prev_sig[2] > 0) != (cur_next > 0):
                should_publish = True
            if should_publish:
                self._last_published_rl_sig = cur_sig
            should_wake_resubmit = bool(self._resubmit_queue) and cur_cnt < cur_lim and (pruned or (prev_sig is not None and prev_sig[0] >= cur_lim))
        if should_publish:
            self.events.publish("state", {"rate_limit": rl_snap})
        if should_wake_resubmit:
            self._resubmit_wake.set()
        return should_publish, rl_snap

    def get_rate_limit_snapshot(self, now_ts: float | None = None) -> dict[str, Any]:
        with self._rate_lock:
            snap = self._build_rate_limit_snapshot_locked(now_ts)
            if self._last_published_rl_sig is None:
                self._last_published_rl_sig = (
                    int(snap["recent_accept_count"]),
                    int(snap["limit"]),
                    int(snap["next_available_in"]),
                )
            return snap

    def _get_resubmit_snapshot(self, now_ts: float | None = None) -> list[dict[str, Any]]:
        cur = time.time() if now_ts is None else float(now_ts)
        rows: list[dict[str, Any]] = []
        with self._rate_lock:
            for e in self._resubmit_queue:
                next_ts = float(e.get("next_retry_ts") or 0.0)
                cd_rem = max(0.0, next_ts - cur)
                st = str(e.get("status") or "waiting")
                if st == "cooldown" and cd_rem <= 0.0:
                    st = "waiting"
                rows.append({
                    "problem": str(e.get("problem") or ""),
                    "task_id": str(e.get("task_id") or ""),
                    "branch_name": str(e.get("branch_name") or ""),
                    "commit_sha": str(e.get("commit_sha") or ""),
                    "submit_model": str(e.get("submit_model") or ""),
                    "agy_model": str(e.get("agy_model") or ""),
                    "agy_effort": str(e.get("agy_effort") or ""),
                    "points": e.get("points"),
                    "status": st,
                    "attempts": int(e.get("attempts") or 0),
                    "cooldown_remaining_seconds": round(cd_rem, 1),
                    "last_error": str(e.get("last_error") or ""),
                    "enqueued_at": str(e.get("enqueued_at") or ""),
                    "log_file": str(e.get("log_file") or ""),
                })
        return rows

    def enqueue_resubmit_task(self, info: dict[str, Any]) -> bool:
        """将 429 限流保全成品加入独立待补交槽（去重并持久化）。"""
        prob = str(info.get("problem") or "").strip()
        tid = str(info.get("task_id") or "").strip()
        if not prob or not tid:
            return False
        now_t = time.time()
        entry = {
            "problem": prob,
            "task_id": tid,
            "branch_name": str(info.get("branch_name") or f"resubmit/{tid}"),
            "commit_sha": str(info.get("commit_sha") or ""),
            "source_branch": str(info.get("source_branch") or ""),
            "submit_model": str(info.get("submit_model") or "gemini-4-neon"),
            "agy_model": str(info.get("agy_model") or ""),
            "agy_effort": str(info.get("agy_effort") or ""),
            "points": info.get("points"),
            "log_file": str(info.get("log_file") or ""),
            "status": "waiting",
            "attempts": int(info.get("attempts") or 0),
            "next_retry_ts": float(info.get("next_retry_ts") or 0.0),
            "last_error": str(info.get("last_error") or "429 network_submission_limit"),
            "enqueued_at": str(info.get("enqueued_at") or now_str()),
            "enqueued_ts": float(info.get("enqueued_ts") or now_t),
        }
        with self._rate_lock:
            existing_idx = next(
                (i for i, x in enumerate(self._resubmit_queue) if str(x.get("task_id")) == tid and str(x.get("problem")) == prob),
                None,
            )
            if existing_idx is not None:
                self._resubmit_queue[existing_idx].update({
                    k: v for k, v in entry.items() if k not in ("attempts", "enqueued_at", "enqueued_ts")
                })
            else:
                self._resubmit_queue.append(entry)
            self._persist_rate_state_locked()
            q_len = len(self._resubmit_queue)
            rl_snap = self._build_rate_limit_snapshot_locked()
        sha_disp = entry["commit_sha"][:10] if entry["commit_sha"] else entry["branch_name"]
        log(f"[429补交] 已保全 [{prob}] {tid}（成品={sha_disp}）并转入待补交槽（当前待补交 {q_len} 题），原槽位已释放。")
        self.events.publish("state", {
            "rate_limit": rl_snap,
            "resubmit_queue": self._get_resubmit_snapshot(),
        })
        self._ensure_resubmit_worker_started()
        self._resubmit_wake.set()
        return True

    def _update_quota_cache(self, quota_data: dict[str, Any]) -> dict[str, Any]:
        with self._quota_lock:
            new_groups = quota_data.get("groups") if isinstance(quota_data.get("groups"), dict) else {}
            if quota_data.get("available") and new_groups:
                merged = dict(quota_data)
                merged["error"] = ""
            elif self._quota.get("groups"):
                # 刷新失败或超时时保留上次有效额度数据，仅记录本次 error
                merged = dict(self._quota)
                merged["error"] = str(quota_data.get("error") or "额度刷新失败")
            else:
                merged = dict(quota_data)
            self._quota = merged
            quota_copy = dict(merged)
        self.events.publish("quota", quota_copy)
        return quota_copy

    def _common_worker_kw(self, cfg: dict[str, Any], mcfg: dict[str, str]) -> dict[str, Any]:
        return dict(
            wait_timeout_seconds=int(cfg["wait_timeout"]),
            agy_model=mcfg["agy_model"],
            agy_effort=mcfg["agy_effort"],
            submit_model=mcfg["submit_model"],
            allow_pending=bool(cfg["allow_pending"]),
            on_task_finished=self._record_task_finished,
            on_quota_updated=self._update_quota_cache,
            on_rate_limited=self.enqueue_resubmit_task,
            on_handoff_usage=self._update_bg_verify_usage,
        )

    def bg_verifying_task_keys(self) -> set[tuple[str, str]]:
        """返回正在后台静默核验池中的 (problem, task_id) 集合，用于扫描与入队自动去重防撞车。"""
        with self._bg_verify_lock:
            return set(self._bg_verifications.keys())

    def _get_bg_verifications_snapshot(self, now_ts: float | None = None) -> list[dict[str, Any]]:
        cur = time.time() if now_ts is None else float(now_ts)
        rows: list[dict[str, Any]] = []
        with self._bg_verify_lock:
            for item in self._bg_verifications.values():
                dl = float(item.get("deadline_wall_ts") or cur)
                rows.append({
                    "problem": str(item.get("problem") or ""),
                    "task_id": str(item.get("task_id") or ""),
                    "submission_id": str(item.get("submission_id") or ""),
                    "slot": int(item.get("slot") or 0),
                    "points": item.get("points"),
                    "remaining_seconds": round(max(0.0, dl - cur), 1),
                    "deadline_ts": round(dl, 3),
                    "handoff_at": str(item.get("handoff_at") or ""),
                })
        rows.sort(key=lambda x: x["remaining_seconds"])
        return rows

    def _update_bg_verify_usage(self, problem: str, task_id: str, usage: dict[str, int]) -> None:
        """原槽位让位退出时回填该题截至让位前的精确 Token 消耗，避免战绩统计丢失 Token。"""
        key = (str(problem or ""), str(task_id or ""))
        with self._bg_verify_lock:
            entry = self._bg_verifications.get(key)
            if entry is not None and isinstance(usage, dict):
                entry["usage"] = dict(usage)

    def _ensure_bg_verify_worker_started(self) -> None:
        if self._bg_verify_thread is None or not self._bg_verify_thread.is_alive():
            self._bg_verify_stop.clear()
            self._bg_verify_thread = threading.Thread(
                target=self._bg_verify_loop,
                daemon=True,
                name="bg-silent-verify-worker",
            )
            self._bg_verify_thread.start()

    def _run_bg_verify_tick(self, *, now_ts: float | None = None) -> int:
        """单次后台静默核验池轮询步进（可同步调用便于单元测试）；返回本轮结案题数。"""
        if self._bg_verify_stop.is_set() or self.status == "stopping":
            return 0
        with self._bg_verify_lock:
            keys = list(self._bg_verifications.keys())
        if not keys:
            return 0

        settled = 0
        for key in keys:
            if self._bg_verify_stop.is_set() or self.status == "stopping":
                break
            with self._bg_verify_lock:
                entry = self._bg_verifications.get(key)
                if entry is None:
                    continue
                receipt_state = dict(entry.get("receipt_state") or {})
                receipt_path = entry.get("receipt_path")
                site = str(entry.get("site") or DEFAULT_SITE)
                deadline_ts = float(entry.get("deadline_wall_ts") or 0.0)

            info: dict[str, Any] | None = None
            if receipt_state:
                info = query_receipt_state_once(receipt_state, site)
            elif isinstance(receipt_path, Path):
                info = query_receipt_status_once(receipt_path, site)

            cur_ts = time.time() if now_ts is None else float(now_ts)
            verdict_tag = ""
            verdict_detail = ""
            settled_pts: int | None = None

            if isinstance(info, dict):
                if isinstance(info.get("points"), int):
                    settled_pts = int(info["points"])
                    with self._bg_verify_lock:
                        if key in self._bg_verifications:
                            self._bg_verifications[key]["points"] = settled_pts
                            self._bg_verifications[key]["locked_points"] = settled_pts
                st_val = str(info.get("state") or "").strip().lower()
                rel = str(info.get("release_reason") or "").strip().lower()
                if st_val == "accepted":
                    verdict_tag = "ACCEPTED"
                    verdict_detail = f"后台静默核验通过！实得积分={settled_pts if settled_pts is not None else '?'}"
                elif st_val == "released" and rel == "superseded":
                    verdict_tag = "SUPERSEDED"
                    verdict_detail = "后台静默核验结果：已被更早提交抢先通过（superseded）"
                elif st_val in ("rejected", "expired", "error", "released"):
                    verdict_tag = "REJECTED"
                    verdict_detail = f"后台静默核验未通过（state={st_val}{f', reason={rel}' if rel else ''}）"

            if not verdict_tag and deadline_ts > 0 and cur_ts >= deadline_ts:
                verdict_tag = "WAIT_TIMEOUT"
                verdict_detail = "后台静默核验满 10 分钟窗口仍未出最终裁决，已结束跟踪（平台 CI 将继续处理）"

            if not verdict_tag:
                continue

            with self._bg_verify_lock:
                done_entry = self._bg_verifications.pop(key, None)
            if done_entry is None:
                continue

            prob = str(done_entry.get("problem") or "")
            tid = str(done_entry.get("task_id") or "")
            sid = str(done_entry.get("submission_id") or "")
            started_wall = float(done_entry.get("started_wall_ts") or cur_ts)
            total_elapsed = max(0.0, cur_ts - started_wall)
            final_pts = settled_pts if settled_pts is not None else done_entry.get("points")
            usage = done_entry.get("usage") if isinstance(done_entry.get("usage"), dict) else {}
            sid_part = f"，sid={sid[:10]}" if sid else ""
            full_detail = f"{tid} {verdict_detail}{sid_part}（总耗时 {total_elapsed:.0f}s）"

            log(f"[后台核验] [{prob}] {tid} 结算完成 | 状态={verdict_tag} | {full_detail}")
            self._record_task_finished({
                "id": f"bgverify_{int(cur_ts)}_{tid}_{done_entry.get('slot') or 0}",
                "finished_at": now_str(),
                "finished_ts": cur_ts,
                "problem": prob,
                "task_id": tid,
                "task_ids": [tid],
                "slot": int(done_entry.get("slot") or 0),
                "agy_model": str(done_entry.get("agy_model") or ""),
                "agy_effort": str(done_entry.get("agy_effort") or ""),
                "submit_model": str(done_entry.get("submit_model") or ""),
                "status": verdict_tag,
                "detail": full_detail,
                "points": final_pts,
                "elapsed_seconds": round(total_elapsed, 1),
                "usage": {
                    "total": int(usage.get("total") or 0),
                    "input": int(usage.get("input") or 0),
                    "output": int(usage.get("output") or 0),
                    "thinking": int(usage.get("thinking") or 0),
                    "cache_read": int(usage.get("cache_read") or 0),
                },
                "log_file": str(done_entry.get("log_file") or ""),
            })
            self.events.publish("state", {"bg_verifications": self._get_bg_verifications_snapshot(cur_ts)})
            settled += 1
        return settled

    def _bg_verify_loop(self) -> None:
        while not self._bg_verify_stop.is_set():
            try:
                self._run_bg_verify_tick()
            except Exception as exc:
                log(f"[后台核验] 后台静默核验轮询异常（忽略）: {exc}")
            self._bg_verify_wake.wait(timeout=DEFAULT_BG_VERIFY_POLL_INTERVAL)
            self._bg_verify_wake.clear()

    def _has_overflow_items(self) -> bool:
        with self._overflow_lock:
            return bool(self._overflow_queue)

    def handoff_waiting_slots_if_queued(
        self,
        *,
        preferred_slot: int | None = None,
        trigger: str = "",
        wait_release_s: float = 10.0,
    ) -> int:
        """双向自动让位核心：当队列非空且存在 status_waiting 槽位时，移交至后台静默核验池并释放槽位接力队首。"""
        if self._stop_event.is_set() or self.status == "stopping":
            return 0
        cfg = self.get_config()
        if not (cfg.get("overflow_enabled", True) and self.agy_bin and not cfg.get("notify_only")):
            return 0

        handed = 0
        with self._handoff_lock:
            target_slot = preferred_slot
            while not self._stop_event.is_set() and self.status != "stopping":
                if not self._has_overflow_items():
                    break
                slot_ctx = self.guard.pick_waiting_slot_for_handoff(preferred_slot=target_slot)
                target_slot = None  # 首轮后继续检查是否还有其他 status_waiting 槽位与余题
                if slot_ctx is None:
                    break

                slot_idx = int(slot_ctx.get("slot") or 0)
                prob = str(slot_ctx.get("problem") or "")
                gid = str(slot_ctx.get("target_gap_id") or "")
                sid = str(slot_ctx.get("submission_id") or "")
                r_path = slot_ctx.get("receipt_path")
                receipt_state: dict[str, Any] | None = None
                if isinstance(r_path, Path) and r_path.is_file():
                    try:
                        parsed = json.loads(r_path.read_text(encoding="utf-8", errors="replace"))
                        if isinstance(parsed, dict) and parsed.get("token"):
                            receipt_state = parsed
                    except (OSError, ValueError):
                        receipt_state = None
                # 兜底尝试从 work_dir 再搜一次刚落盘的收据
                if receipt_state is None and slot_ctx.get("work_dir"):
                    rec = find_uploaded_submission_receipt(
                        Path(slot_ctx["work_dir"]),
                        set(slot_ctx.get("task_ids") or ([gid] if gid else [])),
                        float(slot_ctx.get("started_wall_ts") or 0.0),
                    )
                    if rec is not None and isinstance(rec.get("receipt_path"), Path):
                        r_path = rec["receipt_path"]
                        sid = sid or str(rec.get("submission_id") or "")
                        gid = gid or str(rec.get("gap_id") or "")
                        try:
                            parsed = json.loads(r_path.read_text(encoding="utf-8", errors="replace"))
                            if isinstance(parsed, dict) and parsed.get("token"):
                                receipt_state = parsed
                        except (OSError, ValueError):
                            receipt_state = None

                # 若尚未拿到包含 token 的有效收据，暂不盲目中断，待收据落盘后由回调/2s看门狗瞬间触发
                if not prob or not gid or receipt_state is None:
                    break

                wait_timeout = int(cfg.get("wait_timeout") or 0)
                window_sec = float(wait_timeout if wait_timeout > 0 else DEFAULT_WAIT_TIMEOUT_SECONDS)
                wait_started_wall = float(slot_ctx.get("wait_started_wall_ts") or time.time())
                deadline_wall = wait_started_wall + window_sec
                lf = slot_ctx.get("log_file")
                log_name = lf.name if isinstance(lf, Path) else (Path(str(lf)).name if lf else "")
                pts_val = slot_ctx.get("locked_points") if isinstance(slot_ctx.get("locked_points"), int) else slot_ctx.get("candidate_points")

                key = (prob, gid)
                with self._bg_verify_lock:
                    self._bg_verifications[key] = {
                        "problem": prob,
                        "task_id": gid,
                        "submission_id": sid,
                        "receipt_state": receipt_state,
                        "receipt_path": r_path,
                        "site": str(cfg.get("site") or DEFAULT_SITE),
                        "slot": slot_idx,
                        "agy_model": str(slot_ctx.get("agy_model") or ""),
                        "agy_effort": str(slot_ctx.get("agy_effort") or ""),
                        "submit_model": str(cfg.get("submit_model") or self.get_resolved_model().get("submit_model") or ""),
                        "points": pts_val,
                        "listed_points": slot_ctx.get("listed_points"),
                        "locked_points": slot_ctx.get("locked_points"),
                        "started_wall_ts": float(slot_ctx.get("started_wall_ts") or time.time()),
                        "wait_started_wall_ts": wait_started_wall,
                        "deadline_wall_ts": deadline_wall,
                        "log_file": log_name,
                        "usage": {"total": 0, "input": 0, "output": 0, "thinking": 0, "cache_read": 0},
                        "handoff_at": now_str(),
                    }

                self._ensure_bg_verify_worker_started()
                self._bg_verify_wake.set()
                self.events.publish("state", {"bg_verifications": self._get_bg_verifications_snapshot()})

                rem_disp = max(0, int(deadline_wall - time.time()))
                sid_disp = f"，sid={sid[:10]}" if sid else ""
                trig_disp = f"触发={trigger}" if trigger else "排队非空"
                banner = (
                    f"[后台核验] 排队队列有待攻关新题（{trig_disp}），槽位 #{slot_idx} [{prob}] {gid}{sid_disp} "
                    f"自动让位并将剩余 {rem_disp}s 核验移交后台静默跟踪，立即切入队首新题！"
                )
                done_ev = self.guard.handoff_waiting_slot(slot_idx, banner=banner)
                if done_ev is None:
                    with self._bg_verify_lock:
                        self._bg_verifications.pop(key, None)
                    self.events.publish("state", {"bg_verifications": self._get_bg_verifications_snapshot()})
                    break
                if not done_ev.wait(timeout=wait_release_s):
                    log(f"[后台核验] 警告：槽位 #{slot_idx} 让位退出超过 {wait_release_s:.0f}s，强制释放槽位锁。")
                    self.guard.release(slot_idx)
                handed += 1
        return handed

    def _on_slot_entered_waiting(self, slot_idx: int) -> None:
        """方向 A：任意槽位进入 status_waiting 且队列非空时，立即异步移交后台静默核验并让位。"""
        if self._stop_event.is_set() or self.status == "stopping" or not self._has_overflow_items():
            return
        threading.Thread(
            target=self.handoff_waiting_slots_if_queued,
            kwargs={"preferred_slot": slot_idx, "trigger": "slot_waiting"},
            daemon=True,
            name=f"handoff-slot-{slot_idx}",
        ).start()

    def _trigger_handoff_if_waiting_async(self, trigger: str = "enqueue") -> None:
        """方向 B：新题入队后，若存在 status_waiting 槽位则立即异步触发让位与后台静默核验。"""
        if self._stop_event.is_set() or self.status == "stopping" or not self._has_overflow_items():
            return
        if self.guard.pick_waiting_slot_for_handoff() is None:
            return
        threading.Thread(
            target=self.handoff_waiting_slots_if_queued,
            kwargs={"trigger": trigger},
            daemon=True,
            name=f"handoff-{trigger}",
        ).start()

    def _persist_overflow_queue_locked(self) -> None:
        if self._persist_config or self._overflow_queue_path != OVERFLOW_QUEUE_FILE:
            save_overflow_queue(self._overflow_queue, self._overflow_queue_path)

    def _pop_next_overflow(self) -> dict[str, Any] | None:
        res: dict[str, Any] | None = None
        with self._overflow_lock:
            if self._overflow_queue:
                res = self._overflow_queue.pop(0)
                self._persist_overflow_queue_locked()
        if res is not None:
            self.events.publish("state", {"overflow_queue": self._get_overflow_snapshot()})
        return res

    @staticmethod
    def _fetch_overflow_desk_tasks(problem: str, site: str, limit: int) -> dict[str, dict[str, Any]] | None:
        """按研究台轻量查询开放任务池；网络或 CLI 异常时返回 None（绝不与空列表混淆）。"""
        try:
            data = run_goldbach_cli(
                ["tasks", "--problem", problem, "--compact", "--limit", str(max(1, limit))],
                site=site,
                timeout=20,
                cwd=WORK_DIR,
            )
        except Exception:
            return None
        tasks = data.get("tasks")
        if not isinstance(tasks, list):
            return None
        return {str(t["id"]): t for t in tasks if isinstance(t, dict) and t.get("id")}

    @staticmethod
    def _load_self_submitter_identities() -> set[str]:
        """尽力从环境变量与本地 CLI 认证缓存提取当前账号标识（用于防误判本人提交），失败静默返回空集。"""
        ids: set[str] = set()
        for env_key in ("GOLDBACH_USER", "GOLDBACH_HANDLE", "GOLDBACH_LOGIN", "GOLDBACH_USERNAME", "GITHUB_USER"):
            val = (os.environ.get(env_key) or "").strip().lower()
            if val:
                ids.add(val)
        home = Path.home()
        cand_files = [
            home / ".goldbach" / "auth.json",
            home / ".goldbach" / "credentials.json",
            home / ".goldbach" / "pass.json",
            home / ".config" / "goldbach" / "auth.json",
            CLI_SCRIPT.parent / ".goldbach_auth.json",
        ]
        for fp in cand_files:
            if not fp.is_file():
                continue
            try:
                data = json.loads(fp.read_text(encoding="utf-8", errors="replace"))
            except (OSError, ValueError):
                continue
            if not isinstance(data, dict):
                continue
            for container in (data, data.get("user"), data.get("contributor"), data.get("account")):
                if not isinstance(container, dict):
                    continue
                for key in ("login", "handle", "username", "user_id", "github_login", "email", "name"):
                    v = container.get(key)
                    if isinstance(v, str) and v.strip():
                        ids.add(v.strip().lower())
        return ids

    @staticmethod
    def _is_submitted_by_self(meta: dict[str, Any] | None, self_ids: set[str]) -> bool:
        """若平台元数据返回了提交者信息且全部属于本账号，则返回 True（不视为他人抢先）。"""
        if not isinstance(meta, dict) or not self_ids:
            return False
        submitters: list[str] = []
        for key in ("submitted_by", "submitter", "pending_submitter", "last_submitter", "author", "handle", "login"):
            v = meta.get(key)
            if isinstance(v, str) and v.strip():
                submitters.append(v.strip().lower())
            elif isinstance(v, dict):
                for subk in ("login", "handle", "username", "user_id", "name"):
                    sv = v.get(subk)
                    if isinstance(sv, str) and sv.strip():
                        submitters.append(sv.strip().lower())
        for list_key in ("pending_submitters", "submitters", "pending_verifications_detail", "pending_submissions"):
            arr = meta.get(list_key)
            if isinstance(arr, list):
                for el in arr:
                    if isinstance(el, str) and el.strip():
                        submitters.append(el.strip().lower())
                    elif isinstance(el, dict):
                        for subk in ("login", "handle", "username", "submitter", "submitted_by", "user_id", "author"):
                            sv = el.get(subk)
                            if isinstance(sv, str) and sv.strip():
                                submitters.append(sv.strip().lower())
        if not submitters:
            return False
        return all(s in self_ids for s in submitters)

    @staticmethod
    def _probe_overflow_single_task(
        problem: str,
        task_id: str,
        site: str,
        *,
        allow_pending: bool,
        self_ids: set[str] | None = None,
    ) -> tuple[str, str] | None:
        """对单题执行按需轻量 prepare 状态核查；需移出/切断时返回 (tag, reason)，有效或网络异常返回 None。"""
        try:
            data = run_goldbach_cli(
                ["prepare", task_id, "--problem", problem],
                site=site,
                timeout=20,
                cwd=WORK_DIR,
            )
        except Exception as exc:
            msg = str(exc)
            if "task_closed" in msg or "(409)" in msg:
                return ("CLOSED", "已通过或关闭（409 task_closed）")
            return None
        gap = data.get("gap") if isinstance(data.get("gap"), dict) else data
        if not isinstance(gap, dict):
            return None
        if gap.get("proved") is True:
            return ("CLOSED", "已通过或解决（proved）")
        status_str = str(gap.get("status") or "").strip().lower()
        if status_str in _CLOSED_TASK_STATUSES:
            return ("CLOSED", f"已通过或关闭（status={status_str}）")
        if not allow_pending:
            pv = _extract_pending_verifications(gap)
            if pv is not None and pv > 0:
                if self_ids and MonitorEngine._is_submitted_by_self(gap, self_ids):
                    return None
                return ("PREEMPTED", f"已有待核验提交 pending={pv}")
        return None

    def reconcile_overflow_queue(
        self,
        *,
        scan_results: dict[str, tuple[set[str], list[dict[str, Any]], set[str] | None]] | None = None,
        mode: str | None = None,
        live_tasks_cache: dict[str, dict[str, dict[str, Any]] | None] | None = None,
    ) -> list[tuple[str, str, str]]:
        """对非空溢出接力队列执行轻量状态核查并自动移出已失效题目（待命/暂停态同样生效，网络异常绝不误删）。"""
        if self._patrol_stop.is_set() or self.status == "stopping":
            return []

        now_mono = time.monotonic()
        with self._overflow_lock:
            if not self._overflow_queue:
                return []
            snapshot = [
                (
                    str(e.get("problem") or ""),
                    str((e.get("item") or {}).get("id") or ""),
                    float(e.get("enqueued_mono") or 0.0),
                )
                for e in self._overflow_queue
            ]

        self._last_overflow_reconcile_mono = now_mono
        cfg = self.get_config()
        eff_mode = mode or str(cfg.get("mode") or "catalogue")
        site = str(cfg.get("site") or DEFAULT_SITE)
        limit = int(cfg.get("limit") or 100)
        allow_pending = bool(cfg.get("allow_pending"))
        cache = live_tasks_cache if live_tasks_cache is not None else {}

        remove_reasons: dict[tuple[str, str], str] = {}
        need_live_by_prob: dict[str, list[str]] = {}

        # 第 1 层：优先复用本轮扫描快照，避免重复请求（不再按时间 TTL 淘汰活题）
        for prob, tid, _enq_mono in snapshot:
            if not prob or not tid:
                continue
            key = (prob, tid)

            if scan_results and prob in scan_results:
                all_ids, candidates, proved_ids = scan_results[prob]
                if eff_mode == "catalogue":
                    if proved_ids and tid in proved_ids:
                        remove_reasons[key] = "已通过或解决（proved）"
                        continue
                    if all_ids and tid not in all_ids:
                        remove_reasons[key] = "已通过或关闭（已从开放任务池消失）"
                        continue
                    need_live_by_prob.setdefault(prob, []).append(tid)
                    continue
                else:
                    cand_ids = {str(c.get("id")) for c in candidates if isinstance(c, dict) and c.get("id")}
                    if tid in cand_ids:
                        continue
                    if tid not in all_ids and len(all_ids) < limit:
                        remove_reasons[key] = "已通过或关闭（已从开放任务池消失）"
                        continue
                    need_live_by_prob.setdefault(prob, []).append(tid)
                    continue

            need_live_by_prob.setdefault(prob, []).append(tid)

        # 第 3 层：按研究台最多发 1 次轻量 tasks 核查（共享缓存避免与在途巡检重复请求）
        for prob, tids in need_live_by_prob.items():
            if self._patrol_stop.is_set() or self.status == "stopping":
                break
            if prob not in cache:
                cache[prob] = self._fetch_overflow_desk_tasks(prob, site, limit)
            tasks_map = cache[prob]
            if tasks_map is None:
                continue
            full_pool_returned = len(tasks_map) < limit
            for tid in tids:
                key = (prob, tid)
                if key in remove_reasons:
                    continue
                meta = tasks_map.get(tid)
                if meta is not None:
                    status_str = str(meta.get("status") or "").strip().lower()
                    if meta.get("proved") is True or status_str in _CLOSED_TASK_STATUSES:
                        remove_reasons[key] = f"已通过或关闭（status={status_str or 'proved'}）"
                        continue
                    if not allow_pending:
                        pv = _extract_pending_verifications(meta)
                        if pv is not None and pv > 0:
                            remove_reasons[key] = f"已有待核验提交 pending={pv}"
                            continue
                elif full_pool_returned:
                    remove_reasons[key] = "已通过或关闭（已从开放任务池消失）"
                else:
                    probe = self._probe_overflow_single_task(prob, tid, site, allow_pending=allow_pending)
                    if probe:
                        remove_reasons[key] = probe[1]

        if not remove_reasons:
            return []

        # 第 4 层：加锁安全移出（与槽位释放接力线程互斥）
        removed_items: list[tuple[str, str, str]] = []
        with self._overflow_lock:
            kept: list[dict[str, Any]] = []
            for entry in self._overflow_queue:
                ep = str(entry.get("problem") or "")
                etid = str((entry.get("item") or {}).get("id") or "")
                reason = remove_reasons.get((ep, etid))
                if reason:
                    removed_items.append((ep, etid, reason))
                else:
                    kept.append(entry)
            if removed_items:
                self._overflow_queue = kept
                self._persist_overflow_queue_locked()

        if removed_items:
            for prob, tid, reason in removed_items:
                log(f"[队列清理] 已自动移出 [{prob}] {tid}（原因：{reason}）")
            self.events.publish("state", {"overflow_queue": self._get_overflow_snapshot()})
        return removed_items

    def reconcile_active_working_slots(
        self,
        *,
        scan_results: dict[str, tuple[set[str], list[dict[str, Any]], set[str] | None]] | None = None,
        mode: str | None = None,
        live_tasks_cache: dict[str, dict[str, dict[str, Any]] | None] | None = None,
    ) -> list[tuple[int, str, str, str]]:
        """巡检处于 working 且尚未提交的本进程活跃槽位（待命/暂停态同样生效）；若已关闭或被他人抢先提交，立即切断止损。"""
        if self._patrol_stop.is_set() or self.status == "stopping":
            return []

        working_slots = self.guard.get_working_slots_for_patrol()
        if not working_slots:
            return []

        self._last_overflow_reconcile_mono = time.monotonic()
        cfg = self.get_config()
        eff_mode = mode or str(cfg.get("mode") or "catalogue")
        site = str(cfg.get("site") or DEFAULT_SITE)
        limit = int(cfg.get("limit") or 100)
        allow_pending = bool(cfg.get("allow_pending"))
        cache = live_tasks_cache if live_tasks_cache is not None else {}
        self_ids = self._load_self_submitter_identities()

        # slot_idx -> (problem, task_id, outcome_tag, reason_detail)
        abort_targets: dict[int, tuple[str, str, str, str]] = {}
        need_live_by_prob: dict[str, list[dict[str, Any]]] = {}

        # 第 1 层：优先复用本轮扫描结果（零额外网络请求）
        for s in working_slots:
            slot_idx = int(s["slot"])
            prob = str(s["problem"])
            tid = str(s["task_id"])
            if scan_results and prob in scan_results:
                all_ids, candidates, proved_ids = scan_results[prob]
                if eff_mode == "catalogue":
                    if proved_ids and tid in proved_ids:
                        abort_targets[slot_idx] = (prob, tid, "CLOSED", "题目已通过或解决（proved）")
                        continue
                    if all_ids and tid not in all_ids:
                        abort_targets[slot_idx] = (prob, tid, "CLOSED", "题目已关闭或已从开放池移除")
                        continue
                    need_live_by_prob.setdefault(prob, []).append(s)
                    continue
                else:
                    cand_ids = {str(c.get("id")) for c in candidates if isinstance(c, dict) and c.get("id")}
                    if tid in cand_ids:
                        continue
                    if tid not in all_ids and len(all_ids) < limit:
                        abort_targets[slot_idx] = (prob, tid, "CLOSED", "题目已关闭或已从开放池移除")
                        continue
                    need_live_by_prob.setdefault(prob, []).append(s)
                    continue
            need_live_by_prob.setdefault(prob, []).append(s)

        # 第 2 层：复用共享缓存按研究台最多发 1 次轻量 tasks 核查（网络异常绝不误杀）
        for prob, slist in need_live_by_prob.items():
            if self._patrol_stop.is_set() or self.status == "stopping":
                break
            if prob not in cache:
                cache[prob] = self._fetch_overflow_desk_tasks(prob, site, limit)
            tasks_map = cache[prob]
            if tasks_map is None:
                continue
            full_pool_returned = len(tasks_map) < limit
            for s in slist:
                slot_idx = int(s["slot"])
                tid = str(s["task_id"])
                if slot_idx in abort_targets:
                    continue
                meta = tasks_map.get(tid)
                if meta is not None:
                    status_str = str(meta.get("status") or "").strip().lower()
                    if meta.get("proved") is True or status_str in _CLOSED_TASK_STATUSES:
                        abort_targets[slot_idx] = (prob, tid, "CLOSED", f"题目已通过或关闭（status={status_str or 'proved'}）")
                        continue
                    if not allow_pending:
                        pv = _extract_pending_verifications(meta)
                        if pv is not None and pv > 0 and not self._is_submitted_by_self(meta, self_ids):
                            abort_targets[slot_idx] = (prob, tid, "PREEMPTED", f"已被他人抢先提交（pending={pv}）")
                            continue
                elif full_pool_returned:
                    abort_targets[slot_idx] = (prob, tid, "CLOSED", "题目已关闭或已从开放池移除")
                else:
                    probe = self._probe_overflow_single_task(
                        prob, tid, site, allow_pending=allow_pending, self_ids=self_ids
                    )
                    if probe:
                        abort_targets[slot_idx] = (prob, tid, probe[0], probe[1])

        aborted: list[tuple[int, str, str, str]] = []
        for slot_idx, (prob, tid, tag, detail) in abort_targets.items():
            banner = f"[在途熔断] 槽位 #{slot_idx} [{prob}] {tid} 尚未提交但{detail}，立即切断止损"
            if self.guard.abort_slot_inflight(
                slot_idx,
                outcome_tag=tag,
                reason_detail=detail,
                banner=banner,
            ):
                aborted.append((slot_idx, prob, tid, tag))
        return aborted

    def reconcile_resubmit_queue(
        self,
        *,
        scan_results: dict[str, tuple[set[str], list[dict[str, Any]], set[str] | None]] | None = None,
        mode: str | None = None,
        live_tasks_cache: dict[str, dict[str, dict[str, Any]] | None] | None = None,
    ) -> list[tuple[str, str, str]]:
        """异步定时核验待补交槽（即使处于 12/12 限流冷却期也照常执行）；已关闭或他人抢先提交则自动取消，网络异常绝不误删。"""
        if self._resubmit_stop.is_set() or self.status == "stopping":
            return []
        with self._rate_lock:
            snapshot = [
                (str(e.get("problem") or ""), str(e.get("task_id") or ""))
                for e in self._resubmit_queue
                if str(e.get("status") or "") != "submitting" and e.get("task_id")
            ]
        if not snapshot:
            return []

        self._last_resubmit_verify_mono = time.monotonic()
        cfg = self.get_config()
        eff_mode = mode or str(cfg.get("mode") or "catalogue")
        site = str(cfg.get("site") or DEFAULT_SITE)
        limit = int(cfg.get("limit") or 100)
        allow_pending = bool(cfg.get("allow_pending"))
        cache = live_tasks_cache if live_tasks_cache is not None else {}
        self_ids = self._load_self_submitter_identities()

        cancel_reasons: dict[tuple[str, str], str] = {}
        need_live_by_prob: dict[str, list[str]] = {}

        for prob, tid in snapshot:
            key = (prob, tid)
            if scan_results and prob in scan_results:
                all_ids, candidates, proved_ids = scan_results[prob]
                if eff_mode == "catalogue":
                    if proved_ids and tid in proved_ids:
                        cancel_reasons[key] = "题目已通过或解决（proved）"
                        continue
                    if all_ids and tid not in all_ids:
                        cancel_reasons[key] = "题目已关闭或已从开放池移除"
                        continue
                    need_live_by_prob.setdefault(prob, []).append(tid)
                    continue
                else:
                    cand_ids = {str(c.get("id")) for c in candidates if isinstance(c, dict) and c.get("id")}
                    if tid in cand_ids:
                        continue
                    if tid not in all_ids and len(all_ids) < limit:
                        cancel_reasons[key] = "题目已关闭或已从开放池移除"
                        continue
                    need_live_by_prob.setdefault(prob, []).append(tid)
                    continue
            need_live_by_prob.setdefault(prob, []).append(tid)

        for prob, tids in need_live_by_prob.items():
            if self._resubmit_stop.is_set() or self.status == "stopping":
                break
            if prob not in cache:
                cache[prob] = self._fetch_overflow_desk_tasks(prob, site, limit)
            tasks_map = cache[prob]
            if tasks_map is None:
                continue
            full_pool_returned = len(tasks_map) < limit
            for tid in tids:
                key = (prob, tid)
                if key in cancel_reasons:
                    continue
                meta = tasks_map.get(tid)
                if meta is not None:
                    st_str = str(meta.get("status") or "").strip().lower()
                    if meta.get("proved") is True or st_str in _CLOSED_TASK_STATUSES:
                        cancel_reasons[key] = f"题目已关闭（status={st_str or 'proved'}）"
                        continue
                    if not allow_pending:
                        pv = _extract_pending_verifications(meta)
                        if pv is not None and pv > 0 and not self._is_submitted_by_self(meta, self_ids):
                            cancel_reasons[key] = f"已有他人提交 pending={pv}"
                            continue
                elif full_pool_returned:
                    cancel_reasons[key] = "题目已关闭或已从开放池移除"
                else:
                    probe = self._probe_overflow_single_task(
                        prob, tid, site, allow_pending=allow_pending, self_ids=self_ids
                    )
                    if probe:
                        cancel_reasons[key] = probe[1]

        if not cancel_reasons:
            return []

        removed_items: list[tuple[str, str, str]] = []
        with self._rate_lock:
            kept: list[dict[str, Any]] = []
            for e in self._resubmit_queue:
                ep = str(e.get("problem") or "")
                etid = str(e.get("task_id") or "")
                # 正在执行补交的任务跳过清理避免竞态
                if str(e.get("status") or "") == "submitting":
                    kept.append(e)
                    continue
                reason = cancel_reasons.get((ep, etid))
                if reason:
                    removed_items.append((ep, etid, reason))
                else:
                    kept.append(e)
            if removed_items:
                self._resubmit_queue = kept
                self._persist_rate_state_locked()

        if removed_items:
            for prob, tid, reason in removed_items:
                log(f"[429补交] 定时核验自动取消 [{prob}] {tid}（原因：{reason}）")
            self.events.publish("state", {
                "rate_limit": self.get_rate_limit_snapshot(),
                "resubmit_queue": self._get_resubmit_snapshot(),
            })
        return removed_items

    def _execute_zero_token_submit(self, entry: dict[str, Any]) -> tuple[str, str, int | None]:
        """纯 Python + CLI 静默零 Token 补交（严禁调用 agy 或任何大模型，严禁 git push）。"""
        prob = str(entry.get("problem") or "")
        tid = str(entry.get("task_id") or "")
        commit_sha = str(entry.get("commit_sha") or "")
        branch_name = str(entry.get("branch_name") or "")
        submit_model = str(entry.get("submit_model") or self.get_resolved_model().get("submit_model") or "gemini-4-neon")
        cfg = self.get_config()
        site = str(cfg.get("site") or DEFAULT_SITE)
        wait_timeout = max(60, int(cfg.get("wait_timeout") or DEFAULT_WAIT_TIMEOUT_SECONDS))
        env = build_cli_env(site)

        wt_dir = prepare_resubmit_worktree(commit_sha, branch_name)
        started_ts = time.time()
        submit_cmd = [
            _cli_python_executable(),
            str(CLI_SCRIPT),
            "submit",
            "--problem", prob,
            "--gap", tid,
            "--model", submit_model,
            "--harness", "antigravity",
            "--harness-version", "unknown",
        ]
        sub_proc = _run_cmd(submit_cmd, timeout=90, cwd=wt_dir, env=env)
        combined = f"{sub_proc.stdout}\n{sub_proc.stderr}".strip()
        if sub_proc.returncode != 0:
            if _is_rate_limit_text(combined):
                return "RATE_LIMITED", "429 network_submission_limit", None
            low = combined.lower()
            if "task_closed" in low or "(409)" in low:
                return "CLOSED", "任务已被抢先关闭 (409 task_closed)", None
            first_err = next((ln.strip() for ln in (sub_proc.stderr or sub_proc.stdout).splitlines() if ln.strip()), f"exit={sub_proc.returncode}")
            return "ERROR", f"零 Token 补交失败：{first_err[:180]}", None

        # 上传成功，静默等待平台权威核验裁决（纯 CLI 轮询，0 Token）
        status_cmd = [
            _cli_python_executable(),
            str(CLI_SCRIPT),
            "status",
            "--problem", prob,
            "--gap", tid,
            "--wait",
        ]
        try:
            st_proc = _run_cmd(status_cmd, timeout=min(wait_timeout, 600), cwd=wt_dir, env=env)
            st_text = f"{st_proc.stdout}\n{st_proc.stderr}"
        except subprocess.TimeoutExpired:
            st_text = ""

        receipt = find_uploaded_submission_receipt(wt_dir, {tid}, started_ts - 5.0)
        if receipt and isinstance(info := query_receipt_status_once(receipt["receipt_path"], site), dict):
            verdict = _format_platform_verdict(info, tid, max(1.0, time.time() - started_ts))
            if verdict:
                pts_v = info.get("points") if isinstance(info.get("points"), int) else _extract_points_from_detail(verdict[1], entry.get("points"))
                return verdict[0], f"[零Token补交] {verdict[1]}", pts_v

        low_st = st_text.lower()
        if "accepted" in low_st:
            pts_m = re.search(r"points[_ ]?locked[^\d]{0,8}(\d+)|points[^\d]{0,8}(\d+)", low_st)
            pts_val = int(pts_m.group(1) or pts_m.group(2)) if pts_m else (entry.get("points") if isinstance(entry.get("points"), int) else None)
            return "ACCEPTED", f"[零Token补交] {tid} 权威核验通过！（points={pts_val or '?'}）", pts_val
        if "superseded" in low_st:
            return "SUPERSEDED", f"[零Token补交] {tid} 已被更早提交抢先通过", None
        if "rejected" in low_st:
            return "REJECTED", f"[零Token补交] {tid} 权威核验未通过", None
        return "WAIT_TIMEOUT", f"[零Token补交] {tid} 已保密直传至平台 CI 核验（等待超时已交由后台继续核验）", None

    def _attempt_resubmit_entry(self, task_id: str, *, force: bool = False) -> dict[str, Any]:
        """对指定待补交任务执行一次交前轻复核 + 零 Token 静默补交。"""
        tid_clean = str(task_id or "").strip()
        if not tid_clean:
            return {"ok": False, "error": "缺少 task_id"}

        entry: dict[str, Any] | None = None
        with self._rate_lock:
            for item in self._resubmit_queue:
                if str(item.get("task_id")) == tid_clean:
                    if str(item.get("status") or "") == "submitting":
                        return {"ok": False, "error": f"{tid_clean} 正在补交中，请稍候"}
                    if not force and float(item.get("next_retry_ts") or 0.0) > time.time():
                        return {"ok": False, "error": f"{tid_clean} 正处于 429 冷却期"}
                    item["status"] = "submitting"
                    entry = dict(item)
                    break
            if entry is None:
                return {"ok": False, "error": f"待补交槽中未找到题目 {tid_clean}"}
            self._persist_rate_state_locked()

        self.events.publish("state", {"resubmit_queue": self._get_resubmit_snapshot()})
        prob = str(entry.get("problem") or "")
        cfg = self.get_config()
        site = str(cfg.get("site") or DEFAULT_SITE)
        limit = int(cfg.get("limit") or 100)
        allow_pending = bool(cfg.get("allow_pending"))
        self_ids = self._load_self_submitter_identities()

        def _drop_entry(reason_log: str) -> None:
            with self._rate_lock:
                self._resubmit_queue = [
                    x for x in self._resubmit_queue
                    if not (str(x.get("problem")) == prob and str(x.get("task_id")) == tid_clean)
                ]
                self._persist_rate_state_locked()
            if reason_log:
                log(reason_log)
            self.events.publish("state", {
                "rate_limit": self.get_rate_limit_snapshot(),
                "resubmit_queue": self._get_resubmit_snapshot(),
            })

        # 1. 交前最终轻复核（确认题目仍开放且无他人抢先提交）
        tasks_map = self._fetch_overflow_desk_tasks(prob, site, limit)
        cancel_reason = ""
        if tasks_map is not None:
            meta = tasks_map.get(tid_clean)
            if meta is not None:
                st_str = str(meta.get("status") or "").strip().lower()
                if meta.get("proved") is True or st_str in _CLOSED_TASK_STATUSES:
                    cancel_reason = f"题目已关闭（status={st_str or 'proved'}）"
                elif not allow_pending:
                    pv = _extract_pending_verifications(meta)
                    if pv is not None and pv > 0 and not self._is_submitted_by_self(meta, self_ids):
                        cancel_reason = f"已有他人提交 pending={pv}"
            elif len(tasks_map) < limit:
                cancel_reason = "题目已关闭或已从开放池移除"
            else:
                probe = self._probe_overflow_single_task(prob, tid_clean, site, allow_pending=allow_pending, self_ids=self_ids)
                if probe:
                    cancel_reason = probe[1]

        if cancel_reason:
            _drop_entry(f"[429补交] 交前复核自动取消 [{prob}] {tid_clean}（原因：{cancel_reason}）")
            return {"ok": False, "removed": True, "error": f"题目已失效并自动取消：{cancel_reason}"}

        # 2. 执行零 Token 静默补交
        t0 = time.monotonic()
        log(f"[429补交] 开始零 Token 静默补交 [{prob}] {tid_clean}（成品={str(entry.get('commit_sha') or '')[:10] or entry.get('branch_name')}）...")
        try:
            status_tag, detail, pts_locked = self._execute_zero_token_submit(entry)
        except Exception as exc:
            status_tag, detail, pts_locked = "ERROR", f"零 Token 补交异常：{exc}", None
        elapsed_s = time.monotonic() - t0

        if status_tag == "RATE_LIMITED":
            next_ts = time.time() + float(DEFAULT_RESUBMIT_COOLDOWN_SECONDS)
            with self._rate_lock:
                for item in self._resubmit_queue:
                    if str(item.get("problem")) == prob and str(item.get("task_id")) == tid_clean:
                        item["status"] = "cooldown"
                        item["attempts"] = int(item.get("attempts") or 0) + 1
                        item["next_retry_ts"] = next_ts
                        item["last_error"] = detail
                        break
                self._persist_rate_state_locked()
            log(f"[429补交] [{prob}] {tid_clean} 补交仍受 429 限流，已进入 {DEFAULT_RESUBMIT_COOLDOWN_SECONDS}s 冷却等待。")
            self.events.publish("state", {
                "rate_limit": self.get_rate_limit_snapshot(),
                "resubmit_queue": self._get_resubmit_snapshot(),
            })
            return {"ok": False, "rate_limited": True, "error": f"仍受 429 限流，已进入 {DEFAULT_RESUBMIT_COOLDOWN_SECONDS}s 冷却"}

        # 已完成提交/核验或不可恢复错误：移出待补交槽、记入历史战报（0 Token），若 ACCEPTED 计入近 60 分钟窗口
        _drop_entry(f"[429补交] [{prob}] {tid_clean} 补交结束 | 状态={status_tag} | {detail}（耗时 {elapsed_s:.1f}s，0 Token）")
        now_wall = time.time()
        self._record_task_finished({
            "id": f"resubmit_{int(now_wall)}_{tid_clean}",
            "finished_at": now_str(),
            "finished_ts": now_wall,
            "problem": prob,
            "task_id": tid_clean,
            "task_ids": [tid_clean],
            "slot": 0,
            "agy_model": str(entry.get("agy_model") or ""),
            "agy_effort": str(entry.get("agy_effort") or ""),
            "submit_model": str(entry.get("submit_model") or ""),
            "status": status_tag,
            "detail": detail,
            "points": pts_locked if isinstance(pts_locked, int) else entry.get("points"),
            "elapsed_seconds": round(elapsed_s, 1),
            "usage": {"total": 0, "input": 0, "output": 0, "thinking": 0, "cache_read": 0},
            "log_file": str(entry.get("log_file") or ""),
        })
        return {"ok": status_tag in ("ACCEPTED", "WAIT_TIMEOUT"), "status": status_tag, "message": detail}

    def _run_resubmit_tick(self, *, now_ts: float | None = None) -> bool:
        """单次待补交巡检步进（可同步调用便于单元测试）：先按需定时核验清理，再在配额 < limit 时自动补交队首。"""
        if self._resubmit_stop.is_set() or self.status == "stopping":
            return False
        with self._rate_lock:
            has_items = bool(self._resubmit_queue)
        if not has_items:
            return False

        # 1. 即使在限流等待期，每 45s 也自动核验一次队列中是否有已关闭或他人抢先的题
        if (time.monotonic() - self._last_resubmit_verify_mono) >= DEFAULT_RESUBMIT_VERIFY_INTERVAL:
            self.reconcile_resubmit_queue()

        # 2. 检查近 60 分钟 ACCEPTED 滑动窗口配额
        rl = self.get_rate_limit_snapshot(now_ts)
        if rl["recent_accept_count"] >= rl["limit"]:
            return False

        cur = time.time() if now_ts is None else float(now_ts)
        candidate_tid = ""
        with self._rate_lock:
            for item in self._resubmit_queue:
                if str(item.get("status") or "") == "submitting":
                    continue
                if float(item.get("next_retry_ts") or 0.0) <= cur:
                    candidate_tid = str(item.get("task_id") or "")
                    break
        if not candidate_tid:
            return False
        self._attempt_resubmit_entry(candidate_tid, force=False)
        return True

    def _resubmit_loop(self) -> None:
        while not self._resubmit_stop.is_set():
            try:
                self._run_resubmit_tick()
            except Exception as exc:
                log(f"[429补交] 后台补交巡检异常（忽略）: {exc}")
            self._resubmit_wake.wait(timeout=DEFAULT_RESUBMIT_POLL_INTERVAL)
            self._resubmit_wake.clear()

    def _ensure_resubmit_worker_started(self) -> None:
        if self._resubmit_thread is None or not self._resubmit_thread.is_alive():
            self._resubmit_stop.clear()
            self._resubmit_thread = threading.Thread(
                target=self._resubmit_loop,
                daemon=True,
                name="resubmit-window-worker",
            )
            self._resubmit_thread.start()

    def resubmit_now(self, task_id: str) -> dict[str, Any]:
        """手动立即触发一次指定待补交任务的零 Token 补交（后台异步执行，不阻塞 HTTP）。"""
        tid_clean = str(task_id or "").strip()
        if not tid_clean:
            return {"ok": False, "error": "缺少必填字段 task_id"}
        if self._resubmit_stop.is_set() or self.status == "stopping":
            return {"ok": False, "error": "引擎正在关闭中，无法补交"}
        with self._rate_lock:
            target = next((x for x in self._resubmit_queue if str(x.get("task_id")) == tid_clean), None)
            if target is None:
                return {"ok": False, "error": f"待补交槽中未找到题目 {tid_clean}"}
            if str(target.get("status") or "") == "submitting":
                return {"ok": False, "error": f"{tid_clean} 正在补交中，请稍候"}
        self._register_log_sink()
        threading.Thread(
            target=self._attempt_resubmit_entry,
            args=(tid_clean,),
            kwargs={"force": True},
            daemon=True,
            name=f"resubmit-now-{tid_clean[:18]}",
        ).start()
        return {"ok": True, "task_id": tid_clean, "message": f"已触发 {tid_clean} 零 Token 立即补交"}

    def remove_resubmit_task(self, task_id: str) -> dict[str, Any]:
        """从待补交槽中手动移除指定任务。"""
        tid_clean = str(task_id or "").strip()
        if not tid_clean:
            return {"ok": False, "error": "缺少必填字段 task_id"}
        removed_prob = ""
        with self._rate_lock:
            kept: list[dict[str, Any]] = []
            for x in self._resubmit_queue:
                if str(x.get("task_id")) == tid_clean:
                    if str(x.get("status") or "") == "submitting":
                        return {"ok": False, "error": f"{tid_clean} 正在执行补交，请稍后再试"}
                    removed_prob = str(x.get("problem") or "")
                else:
                    kept.append(x)
            if not removed_prob:
                return {"ok": False, "error": f"待补交槽中未找到题目 {tid_clean}"}
            self._resubmit_queue = kept
            self._persist_rate_state_locked()
            q_len = len(self._resubmit_queue)
        log(f"[429补交] 已手动移出待补交任务 [{removed_prob}] {tid_clean}（剩余 {q_len} 题）。")
        rl_snap = self.get_rate_limit_snapshot()
        rs_snap = self._get_resubmit_snapshot()
        self.events.publish("state", {
            "rate_limit": rl_snap,
            "resubmit_queue": rs_snap,
        })
        return {
            "ok": True,
            "task_id": tid_clean,
            "queue_length": len(rs_snap),
            "rate_limit": rl_snap,
            "resubmit_queue": rs_snap,
            "message": f"已移出 {tid_clean}",
        }

    def _has_patrol_targets(self) -> bool:
        """判断当前是否存在需要后台状态巡检的目标（未提交 working 槽位 / 溢出排队 / 429 待补交）；全空时零开销。"""
        if self.guard.get_working_slots_for_patrol():
            return True
        with self._overflow_lock:
            if self._overflow_queue:
                return True
        with self._rate_lock:
            if self._resubmit_queue:
                return True
        return False

    def reconcile_pending_and_inflight(
        self,
        *,
        scan_results: dict[str, tuple[set[str], list[dict[str, Any]], set[str] | None]] | None = None,
        mode: str | None = None,
    ) -> None:
        """统一执行溢出队列清理、未提交在途题目巡检与 429 待补交核验，共享同一研究台快照缓存避免重复请求。"""
        with self._reconcile_lock:
            if self._patrol_stop.is_set() or self.status == "stopping":
                return
            shared_cache: dict[str, dict[str, dict[str, Any]] | None] = {}
            self.reconcile_overflow_queue(scan_results=scan_results, mode=mode, live_tasks_cache=shared_cache)
            self.reconcile_active_working_slots(scan_results=scan_results, mode=mode, live_tasks_cache=shared_cache)
            self.reconcile_resubmit_queue(scan_results=scan_results, mode=mode, live_tasks_cache=shared_cache)
            self._last_reconcile_mono = time.monotonic()

    def _run_background_patrol_tick(self, *, force: bool = False, now_ts: float | None = None) -> bool:
        """后台独立守护线程单次步进：每次先修剪 60 分钟滑动窗口，再按需巡检在途/排队/待补交。"""
        if self._patrol_stop.is_set() or self.status == "stopping":
            return False
        self.prune_rate_window_and_publish(now_ts=now_ts)
        if not self._has_patrol_targets():
            return False
        now_mono = time.monotonic()
        if not force and self._last_reconcile_mono > 0.0 and (now_mono - self._last_reconcile_mono) < DEFAULT_OVERFLOW_RECONCILE_INTERVAL:
            return False
        self.reconcile_pending_and_inflight()
        return True

    def _patrol_loop(self) -> None:
        while not self._patrol_stop.is_set():
            try:
                self._run_background_patrol_tick()
            except Exception as exc:
                log(f"[后台巡检] 独立巡检异常（忽略）: {exc}")
            self._patrol_wake.wait(timeout=DEFAULT_RATE_PRUNE_INTERVAL)
            self._patrol_wake.clear()

    def _ensure_patrol_worker_started(self) -> None:
        if self._patrol_thread is None or not self._patrol_thread.is_alive():
            self._patrol_stop.clear()
            self._patrol_thread = threading.Thread(
                target=self._patrol_loop,
                daemon=True,
                name="bg-patrol-and-rate-worker",
            )
            self._patrol_thread.start()

    def _defer_slot_locked(self, slot_idx: int) -> None:
        if slot_idx not in self._deferred_released_slots:
            self._deferred_released_slots.append(slot_idx)

    def _try_relay_one_from_overflow(
        self,
        *,
        released_slot: int = 0,
        scale_info: tuple[int, int] | None = None,
        allow_defer: bool = True,
    ) -> bool:
        """安全地从溢出接力队列拉取下一道仍有效的题目接入空闲槽位；成功启动返回 True。"""
        while not self._stop_event.is_set():
            cfg = self.get_config()
            if not (cfg.get("overflow_enabled", True) and self.agy_bin and not cfg["notify_only"]):
                return False
            if scale_info is not None and self.status != "running":
                return False
            with self._dispatch_lock:
                if self._new_dispatch_active > 0:
                    if allow_defer:
                        self._defer_slot_locked(released_slot)
                    return False
                if self.guard.free_slots <= 0:
                    return False
            entry = self._pop_next_overflow()
            if entry is None:
                return False
            cfg = self.get_config()
            if not cfg.get("overflow_enabled", True):
                return False
            if scale_info is not None and self.status != "running":
                with self._overflow_lock:
                    self._overflow_queue.insert(0, entry)
                    self._persist_overflow_queue_locked()
                self.events.publish("state", {"overflow_queue": self._get_overflow_snapshot()})
                return False
            mcfg = self.get_resolved_model()
            prob = str(entry["problem"])
            item = entry["item"]
            tid = str(item["id"])
            if (prob, tid) in self.bg_verifying_task_keys():
                log(f"[接力跳过] [{prob}] {tid} | 原因: 该题正在后台静默核验中")
                continue
            ok, reason, gap = prefilter_candidate(
                prob,
                tid,
                cfg["site"],
                allow_research=bool(cfg["allow_research"]),
                allow_target=bool(cfg["allow_target"]),
                allow_pending=bool(cfg["allow_pending"]),
                max_points=int(cfg["max_points"]),
                live_points=item.get("points") if isinstance(item.get("points"), int) else None,
            )
            if not ok:
                log(f"[接力跳过] [{prob}] {tid} | 原因: {reason}")
                continue
            snap = _build_prepare_snapshot(gap) if isinstance(gap, dict) else item.get("prepare_snapshot")
            fp_tag = (match_exact_fastpass_difficulty_tag(gap) or "") if isinstance(gap, dict) else str(item.get("fastpass_difficulty_tag") or "")
            pts = item.get("points") if isinstance(item.get("points"), int) else (gap.get("points_base") if isinstance(gap, dict) and isinstance(gap.get("points_base"), int) else None)
            with self._dispatch_lock:
                if (
                    self._new_dispatch_active > 0
                    or self.guard.free_slots <= 0
                    or self._stop_event.is_set()
                    or (scale_info is not None and self.status != "running")
                ):
                    if self.get_config().get("overflow_enabled", True):
                        with self._overflow_lock:
                            self._overflow_queue.insert(0, entry)
                            self._persist_overflow_queue_locked()
                        self.events.publish("state", {"overflow_queue": self._get_overflow_snapshot()})
                    if allow_defer and self._new_dispatch_active > 0:
                        self._defer_slot_locked(released_slot)
                    return False
                next_slot = self.guard.peek_next_free_slot()
                if scale_info is not None:
                    old_s, new_s = scale_info
                    target_slot_str = f"槽位 #{next_slot}" if next_slot else "新增槽位"
                    log(f"[接力补位] 槽位扩容（{old_s} -> {new_s}），自动拉取排队首题 [{prob}] {tid} 进入{target_slot_str}")
                else:
                    slot_label = f"槽位 #{released_slot}" if released_slot > 0 else "空闲槽位"
                    log(f"[接力补位] {slot_label} 已空出，自动接力待攻关队列新题 [{prob}] {tid}")
                if launch_agy_worker(
                    self.agy_bin,
                    prob,
                    [tid],
                    self.guard,
                    cfg["site"],
                    parallel_mode=bool(cfg["parallel"]),
                    fastpass_difficulty_tag=fp_tag,
                    prepared_snapshot=snap,
                    candidate_points=pts,
                    on_slot_released=self._on_slot_released,
                    **self._common_worker_kw(cfg, mcfg),
                ):
                    self.events.publish("state", {
                        "slots": self.guard.get_slots_snapshot(self.get_wait_timeout()),
                        "overflow_queue": self._get_overflow_snapshot(),
                    })
                    return True
        return False

    def _relay_and_prewarm_after_scale_up(self, old_slots: int, new_slots: int) -> None:
        """槽位扩容后的后台任务：运行中优先为新增槽位接力补位，再预热剩余空闲热槽位。"""
        max_fill = max(0, new_slots - old_slots)
        relayed = 0
        if max_fill > 0 and self.status == "running":
            for _ in range(max_fill):
                if self._stop_event.is_set() or self.status != "running" or self.guard.free_slots <= 0:
                    break
                if not self._try_relay_one_from_overflow(scale_info=(old_slots, new_slots), allow_defer=False):
                    break
                relayed += 1
        if self._stop_event.is_set() or self.status == "stopping":
            return
        prewarm_idle_slot_worktrees(new_slots, self.guard)
        if self._stop_event.is_set() or self.status == "stopping":
            return
        self.events.publish("state", {
            "prewarm": get_prewarm_status(),
            "slots": self.guard.get_slots_snapshot(self.get_wait_timeout()),
            "overflow_queue": self._get_overflow_snapshot(),
        })

    def _on_slot_released(self, released_slot: int, release_reason: str = "") -> None:
        # 因新题抢占或已被强制释放的槽位，跳过旧队列接力与空闲预热，直接留给触发抢占的新题
        if release_reason in ("preempted", "already_released"):
            return
        if self._stop_event.is_set():
            return
        cfg = self.get_config()
        if not (self.agy_bin and not cfg["notify_only"]):
            return
        effective_slots = self._effective_slots(cfg)
        # 用户手动终止的槽位跳过自动溢出接力，保留空闲以便用户手动挑题（仅执行空闲热槽位预热）
        if release_reason != "manual_terminate" and cfg.get("overflow_enabled", True):
            if self._try_relay_one_from_overflow(released_slot=released_slot, allow_defer=True):
                return
        if self._stop_event.is_set() or not cfg["parallel"]:
            return
        with self._dispatch_lock:
            if self._new_dispatch_active > 0:
                self._defer_slot_locked(released_slot)
                return
        trigger_idle_slots_prewarm_async(
            effective_slots,
            self.guard,
            only_slots=[released_slot] if released_slot > 0 else None,
        )

    def _resume_deferred_slots_async(self, slots: list[int]) -> None:
        def _runner() -> None:
            for s in slots:
                if self._stop_event.is_set() or self.guard.free_slots <= 0:
                    return
                self._on_slot_released(s, "post_dispatch")

        threading.Thread(target=_runner, daemon=True, name="overflow-resume").start()

    def _dispatch_passed(self, prob: str, passed: list[dict[str, Any]]) -> None:
        bg_keys = self.bg_verifying_task_keys()
        if bg_keys:
            passed = [c for c in passed if (prob, str(c.get("id") or "")) not in bg_keys]
            if not passed:
                return
        cfg = self.get_config()
        mcfg = self.get_resolved_model()
        effective_slots = self._effective_slots(cfg)
        common_kw = self._common_worker_kw(cfg, mcfg)
        new_ids = [c["id"] for c in passed]
        beep_alert()
        log(f"[{prob}] 预筛通过 {len(new_ids)} 道新候选引理：{', '.join(new_ids[:8])}")
        for c in passed[:8]:
            summary = (c.get("plain_zh") or "").replace("\n", " ")[:90]
            fp_label = str(c.get("fastpass_difficulty_tag") or "")
            log(
                f"  - [{prob}] {c['id']}{f' [{fp_label}直通]' if fp_label else ''} "
                f"(pts={c.get('points')}, role={c.get('role')}, rep={c.get('reported_users')}, pend={c.get('pending_verifications')})"
                + (f" | {summary}" if summary else "")
            )
        fp_map = {c["id"]: str(c.get("fastpass_difficulty_tag") or "") for c in passed}
        snap_map = {c["id"]: c.get("prepare_snapshot") for c in passed}
        pts_map = {c["id"]: c.get("points") if isinstance(c.get("points"), int) else None for c in passed}

        if self.agy_bin and not cfg["notify_only"]:
            if cfg["parallel"]:
                overflow_items: list[dict[str, Any]] = []
                did_preempt = False
                with self._dispatch_lock:
                    self._new_dispatch_active += 1
                try:
                    for c in passed:
                        tid = c["id"]
                        if self.guard.free_slots <= 0:
                            if not self.guard.preempt_waiting_slot(prob, tid):
                                overflow_items.append(c)
                                continue
                            did_preempt = True
                        with self._dispatch_lock:
                            launched = launch_agy_worker(
                                self.agy_bin,
                                prob,
                                [tid],
                                self.guard,
                                cfg["site"],
                                parallel_mode=True,
                                fastpass_difficulty_tag=fp_map.get(tid, ""),
                                prepared_snapshot=snap_map.get(tid),
                                candidate_points=pts_map.get(tid),
                                on_slot_released=self._on_slot_released,
                                **common_kw,
                            )
                        if not launched:
                            overflow_items.append(c)
                    if overflow_items:
                        overflow_ids = [c["id"] for c in overflow_items]
                        ov_enabled = bool(cfg.get("overflow_enabled", True))
                        ov_max = int(cfg.get("overflow_max_size", 0) or 0)
                        if not ov_enabled:
                            log(
                                f"[{prob}] 溢出接力已关闭，跳过余题入队（超出并行上限 {effective_slots} 的 {len(overflow_ids)} 题："
                                f"{', '.join(overflow_ids[:5])}）。"
                            )
                        else:
                            now_mono = time.monotonic()
                            now_ts = time.time()
                            enqueued_at = now_str()
                            enqueued_count = 0
                            skipped_by_cap = 0
                            with self._overflow_lock:
                                existing_keys = {(str(e["problem"]), str(e["item"]["id"])) for e in self._overflow_queue}
                                for c in overflow_items:
                                    key = (prob, str(c["id"]))
                                    if key in existing_keys:
                                        continue
                                    if ov_max > 0 and len(self._overflow_queue) >= ov_max:
                                        skipped_by_cap += 1
                                        continue
                                    self._overflow_queue.append({
                                        "problem": prob,
                                        "item": c,
                                        "enqueued_mono": now_mono,
                                        "enqueued_ts": now_ts,
                                        "enqueued_at": enqueued_at,
                                    })
                                    existing_keys.add(key)
                                    enqueued_count += 1
                                if enqueued_count > 0:
                                    self._persist_overflow_queue_locked()
                                q_len = len(self._overflow_queue)
                            self.events.publish("state", {"overflow_queue": self._get_overflow_snapshot()})
                            cap_note = f"；达到排队上限（{ov_max}），已略过其余 {skipped_by_cap} 题" if skipped_by_cap > 0 else ""
                            log(
                                f"[{prob}] 剩余 {len(overflow_ids)} 道新题超出并行上限（{effective_slots}）："
                                f"{', '.join(overflow_ids[:5])}，本次入队 {enqueued_count} 题（当前待接力 {q_len} 题{cap_note}）。"
                            )
                            if enqueued_count > 0:
                                self._trigger_handoff_if_waiting_async("scan_enqueue")
                        ov_tag = next((fp_map[i] for i in overflow_ids if fp_map.get(i)), "")
                        ov_prompt = build_attack_prompt(
                            overflow_ids, prob, cfg["site"], work_dir=WORK_DIR, parallel_mode=False,
                            wait_timeout_seconds=int(cfg["wait_timeout"]), submit_model=mcfg["submit_model"],
                            fastpass_difficulty_tag=ov_tag, allow_pending=bool(cfg["allow_pending"]),
                            prepared_snapshot=snap_map.get(overflow_ids[0]),
                        )
                        log(f"[{prob}] 超出上限题目的抢题指令复制到剪贴板: {'成功' if copy_to_clipboard_windows(ov_prompt) else '失败'}")
                finally:
                    with self._dispatch_lock:
                        self._new_dispatch_active -= 1
                        should_drain = self._new_dispatch_active == 0
                        pending_slots = list(self._deferred_released_slots) if should_drain else []
                        if should_drain:
                            self._deferred_released_slots.clear()
                    if should_drain and self.guard.free_slots > 0 and (pending_slots or did_preempt):
                        self._resume_deferred_slots_async(pending_slots or [0])
            else:
                if self.guard.free_slots <= 0:
                    self.guard.preempt_waiting_slot(prob, new_ids[0])
                launch_agy_worker(
                    self.agy_bin,
                    prob,
                    new_ids,
                    self.guard,
                    cfg["site"],
                    parallel_mode=False,
                    fastpass_difficulty_tag=fp_map.get(new_ids[0], ""),
                    prepared_snapshot=snap_map.get(new_ids[0]),
                    candidate_points=pts_map.get(new_ids[0]),
                    **common_kw,
                )
        else:
            any_tag = next((v for v in fp_map.values() if v), "")
            prompt = build_attack_prompt(
                new_ids, prob, cfg["site"], work_dir=WORK_DIR, parallel_mode=False,
                wait_timeout_seconds=int(cfg["wait_timeout"]), submit_model=mcfg["submit_model"],
                fastpass_difficulty_tag=any_tag, allow_pending=bool(cfg["allow_pending"]),
                prepared_snapshot=snap_map.get(new_ids[0]),
            )
            log(f"[{prob}] 已自动复制抢题指令到剪贴板: {'成功' if copy_to_clipboard_windows(prompt) else '失败'}")
            if not cfg["no_popup"]:
                popup_alert_async(
                    f"{prob} 发现 {len(new_ids)} 道新题",
                    f"研究台 [{prob}] 新候选引理：\n" + "\n".join(f"• {tid}" for tid in new_ids[:6]) + "\n\n抢题指令已自动复制到剪贴板，可直接粘贴给 Agent 开干！",
                )

    def run_single_scan(self) -> dict[str, Any]:
        """执行一轮全研究台并发扫描、增量更新基线、预筛并分发通过的新候选。"""
        cfg = self.get_config()
        ns = self._cfg_namespace(cfg)
        problems: list[str] = list(cfg["problems"])
        with self._status_lock:
            self._scanning = True
        self.events.publish("scan", {"scanning": True, "started_at": now_str()})

        t0 = time.monotonic()
        scan_summary: dict[str, Any] = {}
        try:
            results, errors = poll_all_problems(problems, ns)
            elapsed = time.monotonic() - t0
            scan_ts = now_str()
            for prob, err in errors.items():
                log(f"研究台 [{prob}] 检查异常（下一轮重试）: {err}")
                with self._seen_lock:
                    st = self._desk_status.setdefault(prob, {})
                    st.update(last_scan_at=scan_ts, last_elapsed_seconds=round(elapsed, 2), last_error=err)

            state_dirty = False
            initialized: list[str] = []
            triggered_count = prefilter_skipped_total = new_non_candidate_total = 0

            for prob in problems:
                if prob not in results:
                    continue
                all_ids, candidates, proved_ids = results[prob]
                with self._seen_lock:
                    if prob not in self._seen_by_problem:
                        self._seen_by_problem[prob] = set(all_ids)
                        state_dirty = True
                        initialized.append(f"{prob}={len(all_ids)}")
                        self._desk_status[prob] = {
                            "last_scan_at": scan_ts,
                            "last_elapsed_seconds": round(elapsed, 2),
                            "last_error": "",
                            "last_passed": 0,
                            "last_skipped": 0,
                        }
                        continue
                    seen = self._seen_by_problem[prob]
                    new_candidates = [c for c in candidates if c["id"] not in seen]
                    new_all = all_ids - seen
                    if new_all:
                        seen.update(new_all)
                        state_dirty = True

                desk_passed = desk_skipped = 0
                if new_candidates:
                    passed, skipped = prefilter_candidates_batch(prob, new_candidates, ns, proved_ids=proved_ids)
                    desk_skipped = len(skipped)
                    for stid, sreason in skipped:
                        prefilter_skipped_total += 1
                        log(f"[预筛跳过] [{prob}] {stid} | 原因: {sreason}")
                    if passed:
                        desk_passed = len(passed)
                        triggered_count += len(passed)
                        self._dispatch_passed(prob, passed)
                else:
                    new_non_candidate_total += len(new_all)

                with self._seen_lock:
                    self._desk_status[prob] = {
                        "last_scan_at": scan_ts,
                        "last_elapsed_seconds": round(elapsed, 2),
                        "last_error": "",
                        "last_passed": desk_passed,
                        "last_skipped": desk_skipped,
                    }

            if state_dirty:
                with self._seen_lock:
                    save_seen_state(self._state_path, self._seen_by_problem, cfg["mode"])

            # 本轮扫描末尾：复用本轮快照执行溢出队列清理与未提交在途题目巡检
            self.reconcile_pending_and_inflight(scan_results=results, mode=cfg["mode"])

            if initialized:
                log(f"已为 {len(initialized)} 个新研究台建立基线（耗时 {elapsed:.1f}s）：{', '.join(initialized)}")
            elif triggered_count == 0:
                with self._seen_lock:
                    total_seen = sum(len(v) for v in self._seen_by_problem.values())
                log(
                    f"本轮扫描 {len(results)}/{len(problems)} 个研究台完成（耗时 {elapsed:.1f}s）："
                    f"无有效新候选（累计基线 {total_seen} 题，预筛跳过 {prefilter_skipped_total} 题，新增非候选 {new_non_candidate_total} 题）。"
                )

            with self._seen_lock:
                self._last_scan["scan_count"] = int(self._last_scan.get("scan_count") or 0) + 1
                self._last_scan.update({
                    "last_scan_at": scan_ts,
                    "last_elapsed_seconds": round(elapsed, 2),
                    "ok_desks": len(results),
                    "total_desks": len(problems),
                    "last_triggered": triggered_count,
                    "last_skipped": prefilter_skipped_total,
                    "last_non_candidates": new_non_candidate_total,
                })
                scan_summary = dict(self._last_scan)
        except Exception as exc:
            log(f"本轮检查异常（将在下一轮重试）: {exc}")
            scan_summary = {"error": str(exc)}
        finally:
            with self._status_lock:
                self._scanning = False
            self.events.publish("scan", {"scanning": False, **scan_summary, "desks": self._get_desks_snapshot()})
        return scan_summary

    def _trigger_periodic_prewarms(self, initial: bool = False) -> None:
        cfg = self.get_config()
        if cfg["prewarm_interval"] > 0:
            age = 1.0 if initial else float(cfg["prewarm_interval"])
            trigger_git_prewarm_async(
                min_age_seconds=age,
                on_ready=self._on_git_prewarm_ready,
                on_done=self._on_prewarm_done,
            )
        elif initial and cfg["parallel"]:
            trigger_idle_slots_prewarm_async(self._effective_slots(cfg), self.guard)
        if cfg["lean_warmup_interval"] > 0:
            age = 1.0 if initial else float(cfg["lean_warmup_interval"])
            trigger_lean_warmup_async(
                min_age_seconds=age,
                is_busy_fn=self.guard.has_active_slots,
                on_done=self._on_prewarm_done,
            )

    def _ensure_watchdog_started(self) -> None:
        if self._watchdog_thread is None or not self._watchdog_thread.is_alive():
            self._watchdog_stop.clear()
            self._watchdog_thread = start_wait_watchdog(self.guard, self.get_wait_timeout, self._watchdog_stop)

    def _poll_loop(self) -> None:
        while not self._stop_event.is_set():
            with self._status_lock:
                cur_status = self._status
                manual = self._manual_scan_requested
                self._manual_scan_requested = False

            if cur_status == "paused" and not manual:
                with self._status_lock:
                    self._next_scan_mono = None
                self._wake_event.wait(timeout=1.0)
                self._wake_event.clear()
                continue

            self.run_single_scan()
            if self._stop_event.is_set():
                break
            self._trigger_periodic_prewarms(initial=False)

            interval_s = float(self.get_config()["interval"])
            deadline = time.monotonic() + interval_s
            with self._status_lock:
                self._next_scan_mono = deadline if self._status == "running" else None

            while not self._stop_event.is_set():
                if self._wake_event.is_set():
                    self._wake_event.clear()
                    break
                with self._status_lock:
                    if self._status == "paused":
                        self._next_scan_mono = None
                        break
                rem = deadline - time.monotonic()
                if rem <= 0:
                    break
                self._wake_event.wait(timeout=min(1.0, rem))

        with self._status_lock:
            self._next_scan_mono = None

    def prepare_standby(self, *, fetch_initial_quota: bool = True) -> dict[str, Any]:
        """Web 模式启动时的无副作用待命初始化：仅加载预热、模型目录与额度，不启动轮询、不拉取新题、不启动 agy。"""
        self._register_log_sink()
        self._prepare_workspace_once()
        self._ensure_patrol_worker_started()
        self._ensure_resubmit_worker_started()
        with self._overflow_lock:
            restored_ov = len(self._overflow_queue)
        if restored_ov > 0:
            log(f"[控制台] 已从本地恢复 {restored_ov} 道持久化排队题，后台独立巡检将自动核验状态。")
            self._patrol_wake.set()
            self._trigger_handoff_if_waiting_async("restore_queue")
        self._trigger_periodic_prewarms(initial=True)
        if self.agy_bin:
            threading.Thread(target=self.refresh_models, daemon=True, name="standby-models-fetch").start()
        if fetch_initial_quota and self.agy_bin:
            threading.Thread(target=self.refresh_quota, daemon=True, name="standby-quota-fetch").start()
        threading.Thread(target=self.check_for_updates, kwargs={"force": False}, daemon=True, name="standby-update-check").start()
        log("[控制台] 监控引擎已就绪待命（未自动轮询，点击「开始轮询」后将立即执行首轮扫描）。")
        self.events.publish("state", {"status": self.status, "prewarm": get_prewarm_status()})
        return {"ok": True, "status": self.status, "message": "已进入待命状态"}

    def start(self, *, fetch_initial_quota: bool = True) -> dict[str, Any]:
        """启动后台监控循环、2 秒看门狗与预热引擎（若处于暂停态则直接恢复）。"""
        with self._status_lock:
            if self._status == "paused" and self._poll_thread is not None and self._poll_thread.is_alive():
                self._status = "running"
                self._wake_event.set()
                log("[控制台] 监控已恢复运行。")
                self.events.publish("state", {"status": "running"})
                return {"ok": True, "status": "running", "message": "监控已恢复运行"}
            if self._status == "running" and self._poll_thread is not None and self._poll_thread.is_alive():
                return {"ok": True, "status": "running", "message": "监控已在运行中"}
            self._register_log_sink()
            self._stop_event.clear()
            self._wake_event.clear()
            self._status = "running"

        self.log_startup_banner()
        self._prepare_workspace_once()
        self._ensure_watchdog_started()
        self._ensure_patrol_worker_started()
        self._ensure_resubmit_worker_started()
        with self._overflow_lock:
            restored_ov = len(self._overflow_queue)
        if restored_ov > 0:
            log(f"[控制台] 已从本地恢复 {restored_ov} 道持久化排队题，后台独立巡检将自动核验状态。")
            self._patrol_wake.set()
            self._trigger_handoff_if_waiting_async("restore_queue")
        self._trigger_periodic_prewarms(initial=True)
        with self._quota_lock:
            quota_fresh = bool(self._quota.get("available")) and (time.time() - float(self._quota.get("updated_ts") or 0.0)) < 30.0
        if fetch_initial_quota and self.agy_bin and not quota_fresh:
            threading.Thread(target=self.refresh_quota, daemon=True, name="init-quota-fetch").start()
        with self._models_lock:
            models_live = self._models.get("source") == "live"
        if self.agy_bin and not models_live:
            threading.Thread(target=self.refresh_models, daemon=True, name="init-models-fetch").start()
        with self._update_lock:
            upd_checked = bool(self._update_info.get("checked"))
        if not upd_checked:
            threading.Thread(target=self.check_for_updates, kwargs={"force": False}, daemon=True, name="init-update-check").start()

        self._poll_thread = threading.Thread(target=self._poll_loop, daemon=True, name="monitor-poll-loop")
        self._poll_thread.start()
        self.events.publish("state", {"status": "running"})
        return {"ok": True, "status": "running", "message": "监控已启动"}

    def pause(self) -> dict[str, Any]:
        """暂停新一轮轮询扫描（保留当前活跃攻关槽位与 2 秒等待看门狗）。"""
        with self._status_lock:
            if self._status == "stopped":
                return {"ok": False, "status": "stopped", "message": "引擎尚未启动"}
            if self._status == "paused":
                return {"ok": True, "status": "paused", "message": "监控已处于暂停状态"}
            self._status = "paused"
            self._next_scan_mono = None
            self._wake_event.set()
        log("[控制台] 监控轮询已暂停（正在运行中的攻关槽位与等待看门狗保持运行）。")
        self.events.publish("state", {"status": "paused"})
        return {"ok": True, "status": "paused", "message": "已暂停新一轮扫描"}

    def resume(self) -> dict[str, Any]:
        """从暂停态恢复监控并立即唤醒扫描。"""
        with self._status_lock:
            if self._status == "stopped":
                return self.start()
            self._status = "running"
            self._wake_event.set()
        log("[控制台] 监控轮询已恢复，即将执行新一轮扫描。")
        self.events.publish("state", {"status": "running"})
        return {"ok": True, "status": "running", "message": "监控已恢复"}

    def scan_now(self) -> dict[str, Any]:
        """立即唤醒后台监控线程执行一轮扫描（暂停态下也可单次手动触发）。"""
        with self._status_lock:
            if self._status == "stopped" or self._poll_thread is None or not self._poll_thread.is_alive():
                return {"ok": False, "status": self._status, "message": "监控引擎未启动，请先启动监控"}
            if self._scanning:
                return {"ok": True, "status": self._status, "message": "当前正在执行扫描，请稍候"}
            self._manual_scan_requested = True
            self._wake_event.set()
        log("[控制台] 收到手动触发信号，立即执行新一轮全研究台扫描...")
        return {"ok": True, "status": self.status, "message": "已触发立即扫描"}

    def shutdown(self) -> dict[str, Any]:
        """安全停止监控循环、独立后台巡检、后台静默核验、看门狗并级联清理全部 agy 进程树与残留 status --wait 进程。"""
        self._patrol_stop.set()
        self._patrol_wake.set()
        self._resubmit_stop.set()
        self._resubmit_wake.set()
        self._bg_verify_stop.set()
        self._bg_verify_wake.set()
        with self._status_lock:
            was_stopped = self._status == "stopped"
            self._status = "stopping"
            self._next_scan_mono = None
        if not was_stopped:
            self.events.publish("state", {"status": "stopping"})
        self._stop_event.set()
        self._wake_event.set()
        self._watchdog_stop.set()
        self.guard.terminate_active()
        if self._poll_thread is not None and self._poll_thread.is_alive() and threading.current_thread() is not self._poll_thread:
            self._poll_thread.join(timeout=3.0)
        with self._status_lock:
            self._status = "stopped"
        self.events.publish("state", {"status": "stopped"})
        if self._log_listener_registered:
            unregister_log_listener(self._handle_log_entry)
            self._log_listener_registered = False
        return {"ok": True, "status": "stopped", "message": "监控引擎已安全关闭"}

    def trigger_git_prewarm(self) -> dict[str, Any]:
        started = trigger_git_prewarm_async(
            min_age_seconds=0.01,
            on_ready=self._on_git_prewarm_ready,
            on_done=self._on_prewarm_done,
            log_unchanged=True,
        )
        if started:
            log("[控制台] 已触发后台 Git 预热与热槽位同步。")
            self.events.publish("state", {"prewarm": get_prewarm_status()})
            return {"ok": True, "message": "已触发后台 Git 预热"}
        return {"ok": False, "message": "Git 预热正在进行中或主仓库未初始化"}

    def trigger_lean_warmup(self) -> dict[str, Any]:
        if self.guard.has_active_slots():
            return {"ok": False, "message": "当前有活跃槽位正在攻关，已跳过 Lean 预热以避免争抢磁盘 IO"}
        started = trigger_lean_warmup_async(
            min_age_seconds=0.01,
            is_busy_fn=self.guard.has_active_slots,
            on_done=self._on_prewarm_done,
            log_always=True,
        )
        if started:
            log("[控制台] 已触发后台 Lean / Mathlib 页缓存预热。")
            self.events.publish("state", {"prewarm": get_prewarm_status()})
            return {"ok": True, "message": "已触发后台 Lean 页缓存预热"}
        return {"ok": False, "message": "Lean 预热正在进行中或 fast_check.py 不可用"}

    def refresh_quota(self) -> dict[str, Any]:
        quota_data = fetch_agy_quota_structured(self.agy_bin or "", timeout=18)
        return self._update_quota_cache(quota_data)

    def refresh_models(self) -> dict[str, Any]:
        """静默拉取 `agy models` 并更新内存模型目录，随后通过 SSE 广播最新模型列表。"""
        catalog = fetch_agy_models_catalog(self.agy_bin or "", timeout=15)
        with self._models_lock:
            self._models = catalog
            models_copy = {
                **catalog,
                "items": [dict(it) for it in (catalog.get("items") or [])],
            }
        # 同步重算当前配置对应的 resolved_model（使动态新模型即时生效）
        with self._cfg_lock:
            try:
                self._model_cfg = resolve_agy_model_config(
                    self._config["agy_model"], self._config["agy_effort"], self._config["submit_model"]
                )
            except ValueError:
                pass
            mcfg_copy = dict(self._model_cfg)
        if models_copy.get("source") == "live":
            log(f"[控制台] 已从 agy models 同步 {len(models_copy['items'])} 个可用模型。")
        elif models_copy.get("error"):
            log(f"[控制台] 同步 agy models 失败，已使用内置预设：{models_copy['error']}")
        self.events.publish("models", models_copy)
        self.events.publish("state", {"resolved_model": mcfg_copy, "models": models_copy})
        return models_copy

    def get_update_info_snapshot(self) -> dict[str, Any]:
        with self._update_lock:
            return dict(self._update_info)

    def check_for_updates(self, *, force: bool = False) -> dict[str, Any]:
        """检查 GitHub 最新 Release（带缓存与断网降级，发现新版本时广播至 SSE）。"""
        now_t = time.time()
        with self._update_lock:
            if (
                not force
                and self._update_info.get("ok")
                and (now_t - float(self._update_info.get("checked_ts") or 0.0)) < UPDATE_CHECK_CACHE_SECONDS
            ):
                return dict(self._update_info)
        res = check_github_latest_release(current_version=APP_VERSION, timeout=8)
        with self._update_lock:
            self._update_info = dict(res)
            snap = dict(self._update_info)
        if snap.get("has_update"):
            log(f"[版本更新] 发现新版本 v{snap.get('latest_version')}（当前 v{snap.get('current_version')}），可在顶栏一键更新。")
        self.events.publish("state", {"update_info": snap})
        return snap

    def has_busy_slots_for_update(self) -> list[dict[str, Any]]:
        """防误杀护栏：返回当前处于攻关/核验等待/终止中/外部占用的槽位列表。"""
        slots = self.guard.get_slots_snapshot(self.get_wait_timeout())
        return [
            s for s in slots
            if str(s.get("phase") or "") in ("working", "status_waiting", "terminating", "external")
        ]

    def apply_update_and_restart(
        self,
        *,
        port: int = DEFAULT_WEB_PORT,
        request_shutdown_fn: Callable[[], None] | None = None,
        zip_url: str | None = None,
        target_version: str | None = None,
        download_timeout: int = 45,
    ) -> dict[str, Any]:
        """下载最新 Release Zip，校验完整性并按白名单备份覆盖核心文件，随后静默重启本控制台。"""
        busy = self.has_busy_slots_for_update()
        if busy:
            busy_desc = "、".join(f"槽位 #{s.get('slot')}" for s in busy)
            return {
                "ok": False,
                "busy": True,
                "error": f"当前有任务正在攻关或核验中（{busy_desc}），请等待完成后再更新",
            }
        with self._update_lock:
            if self._update_applying:
                return {"ok": False, "busy": True, "error": "热更新正在进行中，请稍候..."}
            self._update_applying = True

        staging_dir: Path | None = None
        try:
            eff_url = str(zip_url or "").strip()
            eff_ver = str(target_version or "").strip()
            if not eff_url:
                info = self.check_for_updates(force=True)
                if not info.get("ok"):
                    return {"ok": False, "error": info.get("error") or "无法获取最新 Release 信息"}
                eff_url = str(info.get("zip_url") or "").strip()
                eff_ver = eff_ver or str(info.get("latest_version") or "")
            if not eff_url:
                return {"ok": False, "error": "最新 Release 未提供可下载的压缩包地址"}

            staging_dir = Path(tempfile.mkdtemp(prefix="goldbach_watch_update_"))
            zip_path = staging_dir / "release.zip"
            log(f"[版本更新] 正在下载更新包（v{eff_ver or 'latest'}）...")
            req = urllib.request.Request(
                eff_url,
                headers={"User-Agent": f"Goldbach-Watch-Console/{APP_VERSION}"},
                method="GET",
            )
            with urllib.request.urlopen(req, timeout=max(10, int(download_timeout))) as resp:
                zip_bytes = resp.read()
            if not zip_bytes:
                raise ValueError("下载到的更新包为空")
            zip_path.write_bytes(zip_bytes)

            staged = extract_whitelisted_update_zip(zip_path, staging_dir)
            log(f"[版本更新] 更新包完整性校验通过（将仅更新 {len(staged)} 个白名单核心文件），正在执行无感自重启...")
            _spawn_silent_updater_and_restart(
                staging_dir=staging_dir,
                target_dir=SCRIPT_DIR,
                backup_dir=UPDATE_BACKUP_DIR,
                old_pid=os.getpid(),
                port=port,
            )
            if request_shutdown_fn is not None:
                threading.Timer(0.25, request_shutdown_fn).start()
            return {
                "ok": True,
                "restarting": True,
                "target_version": eff_ver,
                "updated_files": sorted(staged.keys()),
                "message": "更新包已校验就绪，正在后台无感替换并重启控制台...",
            }
        except Exception as exc:
            if staging_dir is not None:
                shutil.rmtree(staging_dir, ignore_errors=True)
            with self._update_lock:
                self._update_applying = False
            msg = _truncate_error_summary(f"热更新失败：{exc}", 180)
            log(f"[版本更新] {msg}")
            return {"ok": False, "error": msg}

    def terminate_slot(self, slot_idx: int) -> dict[str, Any]:
        if slot_idx < 1:
            return {"ok": False, "slot": slot_idx, "message": "无效槽位编号"}
        ok = self.guard.terminate_slot(slot_idx, reason="manual_terminate")
        if ok:
            return {"ok": True, "slot": slot_idx, "message": f"已下发槽位 #{slot_idx} 终止指令"}
        return {"ok": False, "slot": slot_idx, "message": f"槽位 #{slot_idx} 当前无本进程活跃任务或已在终止中"}

    def remove_overflow(self, problem: str, task_id: str) -> dict[str, Any]:
        removed = False
        with self._overflow_lock:
            before = len(self._overflow_queue)
            self._overflow_queue = [
                e for e in self._overflow_queue
                if not (str(e.get("problem")) == problem and str(e.get("item", {}).get("id")) == task_id)
            ]
            removed = len(self._overflow_queue) < before
            if removed:
                self._persist_overflow_queue_locked()
            ov_snap = self._build_overflow_snapshot_locked()
        q_len = len(ov_snap)
        if removed:
            log(f"[控制台] 已从接力队列移除 [{problem}] {task_id}（剩余 {q_len} 题）。")
            self.events.publish("state", {"overflow_queue": ov_snap})
        return {
            "ok": removed,
            "queue_length": q_len,
            "overflow_queue": ov_snap,
            "message": "已移除" if removed else "队列中未找到该题目",
        }

    def prioritize_overflow(self, problem: str, task_id: str) -> dict[str, Any]:
        moved = False
        with self._overflow_lock:
            idx = next(
                (i for i, e in enumerate(self._overflow_queue)
                 if str(e.get("problem")) == problem and str(e.get("item", {}).get("id")) == task_id),
                None,
            )
            if idx is not None:
                entry = self._overflow_queue.pop(idx)
                self._overflow_queue.insert(0, entry)
                moved = True
                self._persist_overflow_queue_locked()
            ov_snap = self._build_overflow_snapshot_locked()
        q_len = len(ov_snap)
        if moved:
            log(f"[控制台] 已将 [{problem}] {task_id} 置顶至接力队列首位。")
            self.events.publish("state", {"overflow_queue": ov_snap})
        return {
            "ok": moved,
            "queue_length": q_len,
            "overflow_queue": ov_snap,
            "message": "已置顶" if moved else "队列中未找到该题目",
        }

    def dispatch_queued_task(
        self,
        task_id: str,
        *,
        slot_idx: int | None = None,
        workbench: str | None = None,
    ) -> dict[str, Any]:
        """手动将溢出接力队列中的指定题目派发到指定空闲槽位（允许在待命/暂停态主动点名启动单题）。"""
        tid_clean = str(task_id or "").strip()
        wb_clean = str(workbench or "").strip()
        if not tid_clean:
            return {"ok": False, "error": "缺少必填字段 task_id"}
        if self._stop_event.is_set() or self.status == "stopping":
            return {"ok": False, "error": "引擎正在关闭中，无法派发任务"}
        if not self.agy_bin:
            return {"ok": False, "error": "未检测到 agy 可执行文件，无法启动攻关"}
        self._register_log_sink()
        self._prepare_workspace_once()
        self._ensure_watchdog_started()
        self._ensure_patrol_worker_started()

        cfg = self.get_config()
        mcfg = self.get_resolved_model()
        eff_slots = self._effective_slots(cfg)
        if slot_idx is not None:
            if isinstance(slot_idx, bool) or not isinstance(slot_idx, int) or slot_idx < 1 or slot_idx > eff_slots:
                return {"ok": False, "error": f"目标槽位 #{slot_idx} 超出当前生效槽位范围（1~{eff_slots}）"}
            if self.guard.is_slot_active(slot_idx):
                return {"ok": False, "error": f"槽位 #{slot_idx} 当前正忙碌，请选择其他空闲槽位或先终止该槽位"}
            target_slot = slot_idx
        else:
            target_slot = self.guard.peek_next_free_slot()
            if target_slot is None:
                return {"ok": False, "error": "当前无空闲槽位，可先扩容或终止其他槽位"}

        # 加锁查找排队项（先只读，复核后再原子移除，避免复核失败或槽位瞬时忙导致丢题）
        with self._overflow_lock:
            matched_entry = next(
                (
                    dict(e)
                    for e in self._overflow_queue
                    if str((e.get("item") or {}).get("id") or "") == tid_clean
                    and (not wb_clean or str(e.get("problem") or "") == wb_clean)
                ),
                None,
            )
        if matched_entry is None:
            return {"ok": False, "error": f"接力队列中未找到题目 {tid_clean}"}

        prob = str(matched_entry.get("problem") or wb_clean)
        item = matched_entry.get("item") if isinstance(matched_entry.get("item"), dict) else {"id": tid_clean}
        site = str(cfg.get("site") or DEFAULT_SITE)
        limit = int(cfg.get("limit") or 100)
        allow_pending = bool(cfg.get("allow_pending"))

        def _drop_invalid_from_queue(invalid_reason: str) -> dict[str, Any]:
            with self._overflow_lock:
                self._overflow_queue = [
                    e for e in self._overflow_queue
                    if not (str(e.get("problem") or "") == prob and str((e.get("item") or {}).get("id") or "") == tid_clean)
                ]
                self._persist_overflow_queue_locked()
            log(f"[队列清理] 手动派发复核未通过，已移出 [{prob}] {tid_clean}（原因：{invalid_reason}）")
            self.events.publish("state", {"overflow_queue": self._get_overflow_snapshot()})
            return {"ok": False, "removed": True, "error": f"题目已失效并从队列移出：{invalid_reason}"}

        # 轻量状态复核：先查实时 tasks 元数据（获取 pending_verifications 与开放状态）
        live_meta: dict[str, Any] | None = None
        tasks_map = self._fetch_overflow_desk_tasks(prob, site, limit)
        if tasks_map is not None:
            live_meta = tasks_map.get(tid_clean)
            if live_meta is not None:
                st_str = str(live_meta.get("status") or "").strip().lower()
                if live_meta.get("proved") is True or st_str in _CLOSED_TASK_STATUSES:
                    return _drop_invalid_from_queue(f"已通过或关闭（status={st_str or 'proved'}）")
                if not allow_pending:
                    pv = _extract_pending_verifications(live_meta)
                    if pv is not None and pv > 0:
                        return _drop_invalid_from_queue(f"已有待核验提交 pending={pv}")
            elif len(tasks_map) < limit:
                return _drop_invalid_from_queue("已通过或关闭（已从开放任务池消失）")

        # 复用 prefilter_candidate 复核冻结命题（保留队列已选资格，仅拦截关闭/pending 熔断）
        ok_pre, reason_pre, gap = prefilter_candidate(
            prob,
            tid_clean,
            site,
            allow_research=True,
            allow_target=True,
            allow_pending=allow_pending,
            max_points=None,
            live_points=item.get("points") if isinstance(item.get("points"), int) else None,
            live_meta=live_meta,
        )
        if not ok_pre:
            if any(k in reason_pre for k in ("409", "task_closed", "已关闭", "pending_verifications", "待核验", "proved")):
                return _drop_invalid_from_queue(reason_pre)
            # 若仅是临时网络异常且本地已有缓存快照，仍允许继续派发；否则明确报错不丢题
            if not item.get("prepare_snapshot"):
                return {"ok": False, "error": f"复核题目状态失败，请稍后重试：{reason_pre}"}

        snap = _build_prepare_snapshot(gap) if isinstance(gap, dict) else item.get("prepare_snapshot")
        fp_tag = (match_exact_fastpass_difficulty_tag(gap) or "") if isinstance(gap, dict) else str(item.get("fastpass_difficulty_tag") or "")
        pts = item.get("points") if isinstance(item.get("points"), int) else (gap.get("points_base") if isinstance(gap, dict) and isinstance(gap.get("points_base"), int) else None)

        # 确保待命/暂停态手动派发单题也具备日志监听器与看门狗保护
        self._register_log_sink()
        self._prepare_workspace_once()
        self._ensure_watchdog_started()

        with self._dispatch_lock:
            eff_now = self._effective_slots(self.get_config())
            if slot_idx is not None:
                if slot_idx > eff_now or self.guard.is_slot_active(slot_idx):
                    return {"ok": False, "error": f"槽位 #{slot_idx} 刚刚已被占用，请选择其他空闲槽位"}
                chosen_slot = slot_idx
            else:
                chosen_slot = self.guard.peek_next_free_slot()
                if chosen_slot is None:
                    return {"ok": False, "error": "当前已无空闲槽位"}

            removed_entry: dict[str, Any] | None = None
            removed_pos: int | None = None
            with self._overflow_lock:
                for i, e in enumerate(self._overflow_queue):
                    if str(e.get("problem") or "") == prob and str((e.get("item") or {}).get("id") or "") == tid_clean:
                        removed_entry = self._overflow_queue.pop(i)
                        removed_pos = i
                        self._persist_overflow_queue_locked()
                        break
            if removed_entry is None:
                return {"ok": False, "error": f"题目 {tid_clean} 已不在接力队列中（可能已被其他槽位接力或移除）"}

            launched = launch_agy_worker(
                self.agy_bin,
                prob,
                [tid_clean],
                self.guard,
                site,
                parallel_mode=bool(cfg["parallel"]),
                fastpass_difficulty_tag=fp_tag,
                prepared_snapshot=snap,
                candidate_points=pts,
                preferred_slot=chosen_slot,
                on_slot_released=self._on_slot_released,
                **self._common_worker_kw(cfg, mcfg),
            )
            if not launched:
                with self._overflow_lock:
                    insert_at = min(removed_pos if removed_pos is not None else 0, len(self._overflow_queue))
                    self._overflow_queue.insert(insert_at, removed_entry)
                    self._persist_overflow_queue_locked()
                return {"ok": False, "error": f"槽位 #{chosen_slot} 抢占失败（可能已被占用或该题正在运行中）"}

        log(f"[手动派发] 已将排队任务 [{prob}] {tid_clean} 派发至槽位 #{chosen_slot}")
        slots_snap = self.guard.get_slots_snapshot(self.get_wait_timeout())
        ov_snap = self._get_overflow_snapshot()
        self.events.publish("state", {"slots": slots_snap, "overflow_queue": ov_snap})
        return {
            "ok": True,
            "slot_idx": chosen_slot,
            "problem": prob,
            "workbench": prob,
            "task_id": tid_clean,
            "slots": slots_snap,
            "overflow_queue": ov_snap,
            "message": f"已派发至槽位 #{chosen_slot}",
        }

    def add_manual_task_by_id(
        self,
        task_id: str,
        workbench: str | None = None,
    ) -> dict[str, Any]:
        """按题目代号零 Token 校验开放/待核验状态后手动加入溢出接力队列并原子落盘。"""
        tid_clean = str(task_id or "").strip()
        if not tid_clean:
            return {"ok": False, "error": "请输入题目代号（例如 L-goldbach-...）"}
        if self._stop_event.is_set() or self.status == "stopping":
            return {"ok": False, "error": "引擎正在关闭中，无法加入排队"}

        cfg = self.get_config()
        if not bool(cfg.get("overflow_enabled", True)):
            return {"ok": False, "error": "溢出接力队列已关闭，请先在设置中开启后再手动入队"}

        known_desks = list(dict.fromkeys([*DEFAULT_PROBLEMS, *(cfg.get("problems") or [])]))
        wb_raw = str(workbench or "").strip().lower()
        if wb_raw and wb_raw != "auto":
            prob = wb_raw
        else:
            inferred = infer_workbench_from_task_id(tid_clean, known_desks)
            if not inferred:
                return {"ok": False, "error": f"无法根据题号 {tid_clean} 自动识别研究台，请手动选择所属研究台"}
            prob = inferred

        # 前置去重与上限检查（避免无谓网络请求）
        if (prob, tid_clean) in self.guard.active_task_keys():
            return {"ok": False, "error": f"[{prob}] {tid_clean} 当前已在活跃槽位攻关中，无需重复入队"}
        if (prob, tid_clean) in self.bg_verifying_task_keys():
            return {"ok": False, "error": f"[{prob}] {tid_clean} 正在后台静默核验中，无需重复入队"}
        ov_max = int(cfg.get("overflow_max_size", 0) or 0)
        with self._overflow_lock:
            if any(str(e.get("problem") or "") == prob and str((e.get("item") or {}).get("id") or "") == tid_clean for e in self._overflow_queue):
                return {"ok": False, "error": f"[{prob}] {tid_clean} 已在溢出接力队列中"}
            if ov_max > 0 and len(self._overflow_queue) >= ov_max:
                return {"ok": False, "error": f"溢出接力队列已达上限（{ov_max} 题），请先移出其他题目或调大上限"}

        site = str(cfg.get("site") or DEFAULT_SITE)
        limit = int(cfg.get("limit") or 100)
        allow_pending = bool(cfg.get("allow_pending"))

        # 1. 无黑框零 Token 拉取单题详情（prepare），核查存在性与关闭状态
        try:
            prep_data = run_goldbach_cli(["prepare", tid_clean, "--problem", prob], site=site, timeout=25, cwd=WORK_DIR)
        except Exception as exc:
            err_text = str(exc)
            low = err_text.lower()
            if "409" in low or "task_closed" in low or "already proved" in low:
                return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 已关闭或已通过（409 task_closed），未入队"}
            if "404" in low or "not found" in low:
                return {"ok": False, "error": f"未在研究台 [{prob}] 找到题目 {tid_clean}，请核对题号与研究台"}
            return {"ok": False, "error": f"核验题目 [{prob}] {tid_clean} 失败：{_truncate_error_summary(err_text, 140)}"}

        gap_detail = prep_data.get("gap") if isinstance(prep_data.get("gap"), dict) else (prep_data if isinstance(prep_data, dict) else None)
        if not isinstance(gap_detail, dict):
            return {"ok": False, "error": f"未在研究台 [{prob}] 获取到有效题目详情：{tid_clean}"}

        st_detail = str(gap_detail.get("status") or "").strip().lower()
        if gap_detail.get("proved") is True or st_detail in _CLOSED_TASK_STATUSES:
            return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 已通过或已关闭（status={st_detail or 'proved'}），未入队"}

        # 2. 轻量补充实时列表元数据（核实实时积分与 pending_verifications）
        live_meta: dict[str, Any] | None = None
        tasks_map = self._fetch_overflow_desk_tasks(prob, site, limit)
        if tasks_map is not None:
            live_meta = tasks_map.get(tid_clean)
            if live_meta is not None:
                st_live = str(live_meta.get("status") or "").strip().lower()
                if live_meta.get("proved") is True or st_live in _CLOSED_TASK_STATUSES:
                    return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 已通过或已关闭（status={st_live or 'proved'}），未入队"}
            elif len(tasks_map) < limit:
                return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 已不在开放任务池中（可能已关闭），未入队"}

        pv = _extract_pending_verifications(gap_detail, live_meta)
        if not allow_pending and pv is not None and pv > 0:
            return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 已有待核验提交（pending={pv}），已按防撞车规则拦截"}

        # 3. 严查前置依赖是否全部证完（即使命中困难/中等直通也一律拦截）
        manual_proved_ids: set[str] | None = None
        if _extract_dep_ids(gap_detail, live_meta):
            lm_ready = str((live_meta or {}).get("readiness") or gap_detail.get("readiness") or "").strip().lower()
            if lm_ready != "ready":
                manual_proved_ids = fetch_catalogue_proved_ids(prob, site)
        if dep_err := check_unproved_dependencies(gap_detail, live_meta, proved_ids=manual_proved_ids):
            return {"ok": False, "error": f"该题前置依赖尚未证完（{dep_err}），暂不可入队"}

        tpl = str(prep_data.get("template") or "") if isinstance(prep_data, dict) else ""
        snap = _build_prepare_snapshot(gap_detail, template=tpl)
        fp_tag = match_exact_fastpass_difficulty_tag(gap_detail) or match_exact_zh_difficulty_tag(gap_detail) or ""
        pts = (
            live_meta.get("points") if isinstance(live_meta, dict) and isinstance(live_meta.get("points"), int) else (
                gap_detail.get("points") if isinstance(gap_detail.get("points"), int) else (
                    gap_detail.get("points_base") if isinstance(gap_detail.get("points_base"), int) else None
                )
            )
        )
        rep = self._extract_reported_users(live_meta)
        if rep is None:
            rep = self._extract_reported_users(gap_detail)

        item = {
            "id": tid_clean,
            "points": pts,
            "role": str(gap_detail.get("role") or (live_meta.get("role") if isinstance(live_meta, dict) else "") or ""),
            "reported_users": rep,
            "pending_verifications": pv,
            "plain_zh": snap.get("plain_zh") or "",
            "fastpass_difficulty_tag": fp_tag,
            "prepare_snapshot": snap,
        }

        now_mono = time.monotonic()
        now_ts = time.time()
        enq_at = now_str()
        with self._overflow_lock:
            if (prob, tid_clean) in self.guard.active_task_keys():
                return {"ok": False, "error": f"[{prob}] {tid_clean} 刚刚已进入活跃槽位攻关"}
            if any(str(e.get("problem") or "") == prob and str((e.get("item") or {}).get("id") or "") == tid_clean for e in self._overflow_queue):
                return {"ok": False, "error": f"[{prob}] {tid_clean} 已在溢出接力队列中"}
            if ov_max > 0 and len(self._overflow_queue) >= ov_max:
                return {"ok": False, "error": f"溢出接力队列已达上限（{ov_max} 题）"}
            self._overflow_queue.append({
                "problem": prob,
                "item": item,
                "enqueued_mono": now_mono,
                "enqueued_ts": now_ts,
                "enqueued_at": enq_at,
            })
            self._persist_overflow_queue_locked()
            ov_snap = self._build_overflow_snapshot_locked()

        self._register_log_sink()
        self._ensure_patrol_worker_started()
        pts_note = f"，{pts} 分" if isinstance(pts, int) else ""
        tag_note = f"，{fp_tag}" if fp_tag else ""
        log(f"[手动入队] 已将 [{prob}] {tid_clean} 加入溢出接力队列（当前待补位 {len(ov_snap)} 题{pts_note}{tag_note}）。")
        self.events.publish("state", {"overflow_queue": ov_snap})
        self._trigger_handoff_if_waiting_async("manual_enqueue")
        added_view = next((x for x in ov_snap if x.get("problem") == prob and x.get("task_id") == tid_clean), None)
        return {
            "ok": True,
            "task": added_view or {"problem": prob, "task_id": tid_clean, "points": pts, "fastpass_tag": fp_tag},
            "queue_length": len(ov_snap),
            "overflow_queue": ov_snap,
            "message": f"已将 [{prob}] {tid_clean} 加入排队",
        }

    @staticmethod
    def _extract_reported_users(meta: dict[str, Any] | None) -> int | None:
        if not isinstance(meta, dict):
            return None
        val = meta.get("reported_users")
        if isinstance(val, bool):
            return None
        if isinstance(val, int):
            return val
        if isinstance(val, str) and val.strip().isdigit():
            return int(val.strip())
        return None

    @staticmethod
    def _fetch_backlog_open_tasks(problem: str, site: str, max_limit: int = 5000) -> dict[str, dict[str, Any]] | None:
        """全量分页拉取研究台所有 ready 开放题（避免 tasks 默认按积分降序被 limit=100 截断漏掉低分题）。"""
        try:
            data = run_goldbach_cli(
                ["tasks", "--problem", problem, "--compact", "--ready-only", "--limit", str(max(200, max_limit))],
                site=site,
                timeout=45,
                cwd=WORK_DIR,
            )
        except Exception:
            return None
        tasks = data.get("tasks")
        if not isinstance(tasks, list):
            return None
        return {str(t["id"]): t for t in tasks if isinstance(t, dict) and t.get("id")}

    @staticmethod
    def _fetch_backlog_v3_difficulty_tasks(problem: str, site: str) -> dict[str, dict[str, Any]]:
        """用 v3 tasks -q 服务端检索补齐带中文难度标签的全部分值段开放题（不限积分）。"""
        found: dict[str, dict[str, Any]] = {}
        for q_tag in FASTPASS_DIFFICULTY_EXACT_TAGS:
            try:
                data = run_goldbach_cli(
                    ["v3", "tasks", "--desk", problem, "--status", "open", "--ready", "--limit", "200", "-q", q_tag, "--json"],
                    site=site,
                    timeout=20,
                    cwd=WORK_DIR,
                )
            except Exception:
                continue
            for t in (data.get("tasks") or []):
                if isinstance(t, dict) and t.get("id"):
                    found[str(t["id"])] = t
        return found

    @staticmethod
    def _fetch_backlog_task_detail(problem: str, task_id: str, site: str) -> dict[str, Any] | None:
        """无窗口拉取单题 prepare 详情（含中文题面与模板快照），失败或已关闭返回 None。"""
        try:
            data = run_goldbach_cli(
                ["prepare", task_id, "--problem", problem],
                site=site,
                timeout=25,
                cwd=WORK_DIR,
            )
        except Exception:
            return None
        gap = data.get("gap") if isinstance(data.get("gap"), dict) else data
        if not isinstance(gap, dict):
            return None
        out = dict(gap)
        if isinstance(tpl := data.get("template"), str) and tpl.strip():
            out["_prepare_template"] = tpl
        return out

    def _run_backlog_scan_and_dispatch(self, *, dry_run: bool = False) -> dict[str, Any]:
        """执行存量开放题检索（不限积分，全量拉取 + 前置依赖全部已证完硬约束 + 中文题面 难度：简单/中等/困难），自动入槽并把余题转入接力队列。"""
        t0 = time.monotonic()
        cfg = self.get_config()
        mcfg = self.get_resolved_model()
        problems: list[str] = list(cfg["problems"])
        site = str(cfg.get("site") or DEFAULT_SITE)
        allow_pending = bool(cfg.get("allow_pending"))
        include_conjectures = bool(cfg.get("include_conjectures"))
        ov_enabled = bool(cfg.get("overflow_enabled", True))
        ov_max = int(cfg.get("overflow_max_size", 0) or 0)
        workers = max(1, min(int(cfg.get("workers") or 6), 8))

        log(
            f"[存量扫荡] 开始全量扫描 {len(problems)} 个已启用研究台的存量开放题"
            f"（匹配中文题面：难度：简单 / 难度：中等 / 难度：困难，严查前置依赖已证完，不限积分）..."
        )

        # 收集当前活跃槽位、后台静默核验池与排队区已有题目，严格去重（绝不触碰 self._seen_by_problem 基线）
        existing_keys: set[tuple[str, str]] = set(self.guard.active_task_keys()) | self.bg_verifying_task_keys()
        with self._overflow_lock:
            for e in self._overflow_queue:
                ep = str(e.get("problem") or "")
                etid = str((e.get("item") or {}).get("id") or "")
                if ep and etid:
                    existing_keys.add((ep, etid))

        # 1. 并发全量拉取各已启用研究台的 ready 开放任务池并做轻量粗筛
        coarse_candidates: list[tuple[str, dict[str, Any]]] = []
        ok_desks = 0
        total_open_fetched = 0
        dep_skipped_count = 0
        dep_skip_lock = threading.Lock()
        proved_cache_lock = threading.Lock()
        desk_proved_cache: dict[str, set[str] | None] = {}

        def _get_desk_proved_ids(prob: str) -> set[str] | None:
            with proved_cache_lock:
                if prob in desk_proved_cache:
                    return desk_proved_cache[prob]
            pids = fetch_catalogue_proved_ids(prob, site)
            with proved_cache_lock:
                desk_proved_cache[prob] = pids
            return pids

        with ThreadPoolExecutor(max_workers=min(workers, max(1, len(problems)))) as pool:
            fut_map = {
                pool.submit(self._fetch_backlog_open_tasks, prob, site, 5000): prob
                for prob in problems
            }
            for fut in as_completed(fut_map):
                prob = fut_map[fut]
                if self._stop_event.is_set() or self.status == "stopping":
                    break
                try:
                    tmap = fut.result()
                except Exception:
                    tmap = None
                if tmap is None:
                    log(f"[存量扫荡] 研究台 [{prob}] 拉取开放任务池失败，已跳过该台。")
                    continue
                ok_desks += 1
                total_open_fetched += len(tmap)
                desk_items: list[dict[str, Any]] = []
                for tid, meta in tmap.items():
                    if (prob, tid) in existing_keys:
                        continue
                    if not isinstance(meta, dict):
                        continue
                    st_str = str(meta.get("status") or "open").strip().lower()
                    if meta.get("proved") is True or st_str in _CLOSED_TASK_STATUSES or (st_str and st_str != "open"):
                        continue
                    if meta.get("hard_flag") or meta.get("challenge_only"):
                        continue
                    if not is_candidate_id(tid, include_conjectures=include_conjectures):
                        continue
                    if check_unproved_dependencies(meta, meta) is not None:
                        dep_skipped_count += 1
                        continue
                    if not allow_pending:
                        pv = _extract_pending_verifications(meta)
                        if pv is not None and pv > 0:
                            continue
                    rep = self._extract_reported_users(meta)
                    if rep is not None and rep > 0:
                        continue
                    desk_items.append(meta)
                # 优先检查积分较低的粗筛候选；对大池研究台同步用服务端 v3 -q 补齐所有分值段含中文难度标签的开放题
                desk_items.sort(key=lambda m: (m.get("points") if isinstance(m.get("points"), int) else 999999, str(m.get("id") or "")))
                selected_by_id: dict[str, dict[str, Any]] = {str(m["id"]): m for m in desk_items[:40]}
                if len(desk_items) > 40:
                    for tid, v3_meta in self._fetch_backlog_v3_difficulty_tasks(prob, site).items():
                        if (prob, tid) in existing_keys:
                            continue
                        if v3_meta.get("hard_flag") or v3_meta.get("challenge_only"):
                            continue
                        if not is_candidate_id(tid, include_conjectures=include_conjectures):
                            continue
                        base_meta = tmap.get(tid) if isinstance(tmap.get(tid), dict) else {}
                        merged_meta = {**base_meta, **v3_meta}
                        st_v3 = str(merged_meta.get("status") or "open").strip().lower()
                        if merged_meta.get("proved") is True or st_v3 in _CLOSED_TASK_STATUSES or (st_v3 and st_v3 != "open"):
                            continue
                        if check_unproved_dependencies(merged_meta, merged_meta) is not None:
                            dep_skipped_count += 1
                            continue
                        if not allow_pending:
                            pv = _extract_pending_verifications(merged_meta)
                            if pv is not None and pv > 0:
                                continue
                        rep = self._extract_reported_users(merged_meta)
                        if rep is not None and rep > 0:
                            continue
                        selected_by_id[tid] = merged_meta
                for meta in selected_by_id.values():
                    coarse_candidates.append((prob, meta))

        coarse_count = len(coarse_candidates)

        # 2. 对粗筛候选精确检查中文题面难度标签 + 前置依赖全部已证完硬条件（不限积分）
        def _inspect_candidate(prob: str, meta: dict[str, Any]) -> tuple[str, dict[str, Any]] | None:
            nonlocal dep_skipped_count
            if self._stop_event.is_set() or self.status == "stopping":
                return None
            tid = str(meta.get("id") or "").strip()
            if not tid:
                return None
            gap_detail: dict[str, Any] | None = None
            has_inline_zh = bool(
                (isinstance(meta.get("plain_statement"), dict) and meta["plain_statement"].get("zh"))
                or (isinstance(meta.get("plain_statement"), str) and meta.get("plain_statement"))
                or meta.get("plain_zh")
            )
            if has_inline_zh:
                fp_tag = match_exact_zh_difficulty_tag(meta)
                if not fp_tag:
                    return None
                gap_detail = dict(meta) if dry_run else (self._fetch_backlog_task_detail(prob, tid, site) or dict(meta))
            else:
                gap_detail = self._fetch_backlog_task_detail(prob, tid, site)
                if gap_detail is None:
                    return None
                fp_tag = match_exact_zh_difficulty_tag(gap_detail)
                if not fp_tag:
                    return None

            # 结合详情再次确认开放、无人做、无待核验与前置依赖全部已证完
            st_detail = str(gap_detail.get("status") or meta.get("status") or "").strip().lower()
            if gap_detail.get("proved") is True or st_detail in _CLOSED_TASK_STATUSES:
                return None
            proved_ids_for_dep: set[str] | None = None
            if _extract_dep_ids(gap_detail, meta):
                proved_ids_for_dep = _get_desk_proved_ids(prob)
            if check_unproved_dependencies(gap_detail, meta, proved_ids=proved_ids_for_dep) is not None:
                with dep_skip_lock:
                    dep_skipped_count += 1
                return None
            if not allow_pending:
                pv = _extract_pending_verifications(gap_detail, meta)
                if pv is not None and pv > 0:
                    return None
            rep = self._extract_reported_users(gap_detail)
            if rep is None:
                rep = self._extract_reported_users(meta)
            if rep is not None and rep > 0:
                return None
            pts = meta.get("points") if isinstance(meta.get("points"), int) and not isinstance(meta.get("points"), bool) else (
                gap_detail.get("points") if isinstance(gap_detail.get("points"), int) and not isinstance(gap_detail.get("points"), bool) else (
                    gap_detail.get("points_base") if isinstance(gap_detail.get("points_base"), int) and not isinstance(gap_detail.get("points_base"), bool) else None
                )
            )

            snap = _build_prepare_snapshot(gap_detail, template=str(gap_detail.get("_prepare_template") or ""))
            item = {
                "id": tid,
                "points": pts,
                "role": str(gap_detail.get("role") or meta.get("role") or ""),
                "reported_users": rep,
                "pending_verifications": _extract_pending_verifications(gap_detail, meta),
                "statement_chars": meta.get("statement_chars"),
                "plain_zh": snap.get("plain_zh") or "",
                "fastpass_difficulty_tag": fp_tag,
                "prepare_snapshot": snap,
            }
            return (prob, item)

        matched: list[tuple[str, dict[str, Any]]] = []
        if coarse_candidates and not (self._stop_event.is_set() or self.status == "stopping"):
            with ThreadPoolExecutor(max_workers=min(workers, len(coarse_candidates))) as pool:
                futs = [pool.submit(_inspect_candidate, prob, meta) for prob, meta in coarse_candidates]
                for fut in as_completed(futs):
                    try:
                        res_item = fut.result()
                    except Exception:
                        res_item = None
                    if res_item is not None:
                        matched.append(res_item)

        matched.sort(key=lambda pair: _candidate_sort_key(pair[1]))

        # 3. 按既有优先级依次入槽启动攻关，满槽余题无缝转入溢出接力队列（dry_run 时仅返回命中清单）
        dispatched_count = 0
        queued_count = 0
        skipped_overflow = 0
        if not dry_run and matched and not (self._stop_event.is_set() or self.status == "stopping"):
            self._register_log_sink()
            self._prepare_workspace_once()
            self._ensure_watchdog_started()
            self._ensure_patrol_worker_started()

            overflow_candidates: list[tuple[str, dict[str, Any]]] = []
            common_kw = self._common_worker_kw(cfg, mcfg)
            can_launch = bool(self.agy_bin and not cfg.get("notify_only"))

            with self._dispatch_lock:
                self._new_dispatch_active += 1
            try:
                for prob, item in matched:
                    if self._stop_event.is_set() or self.status == "stopping":
                        break
                    tid = str(item["id"])
                    if (prob, tid) in self.guard.active_task_keys():
                        continue
                    launched = False
                    if can_launch and self.guard.free_slots > 0:
                        with self._dispatch_lock:
                            if self.guard.free_slots > 0:
                                launched = launch_agy_worker(
                                    self.agy_bin or "",
                                    prob,
                                    [tid],
                                    self.guard,
                                    site,
                                    parallel_mode=bool(cfg["parallel"]),
                                    fastpass_difficulty_tag=str(item.get("fastpass_difficulty_tag") or ""),
                                    prepared_snapshot=item.get("prepare_snapshot"),
                                    candidate_points=item.get("points") if isinstance(item.get("points"), int) else None,
                                    on_slot_released=self._on_slot_released,
                                    **common_kw,
                                )
                    if launched:
                        dispatched_count += 1
                    else:
                        overflow_candidates.append((prob, item))

                if overflow_candidates:
                    if not ov_enabled:
                        skipped_overflow = len(overflow_candidates)
                    else:
                        now_mono = time.monotonic()
                        now_ts = time.time()
                        enq_at = now_str()
                        active_now = self.guard.active_task_keys()
                        with self._overflow_lock:
                            q_keys = {(str(e["problem"]), str(e["item"]["id"])) for e in self._overflow_queue}
                            for prob, item in overflow_candidates:
                                key = (prob, str(item["id"]))
                                if key in q_keys or key in active_now:
                                    continue
                                if ov_max > 0 and len(self._overflow_queue) >= ov_max:
                                    skipped_overflow += 1
                                    continue
                                self._overflow_queue.append({
                                    "problem": prob,
                                    "item": item,
                                    "enqueued_mono": now_mono,
                                    "enqueued_ts": now_ts,
                                    "enqueued_at": enq_at,
                                })
                                q_keys.add(key)
                                queued_count += 1
                            if queued_count > 0:
                                self._persist_overflow_queue_locked()
            finally:
                with self._dispatch_lock:
                    self._new_dispatch_active = max(0, self._new_dispatch_active - 1)
            if queued_count > 0:
                self._trigger_handoff_if_waiting_async("backlog_enqueue")

        elapsed = time.monotonic() - t0
        extra_note = ""
        if skipped_overflow > 0:
            if not ov_enabled:
                extra_note = f"，溢出接力已关闭故略过其余 {skipped_overflow} 题"
            else:
                extra_note = f"，达到排队上限（{ov_max}）略过其余 {skipped_overflow} 题"
        dep_note = f"（因前置依赖未证完过滤 {dep_skipped_count} 题）" if dep_skipped_count > 0 else ""
        log(
            f"[存量扫荡] 扫描完成（{ok_desks}/{len(problems)} 台，耗时 {elapsed:.1f}s）："
            f"拉取开放题 {total_open_fetched} 道 -> 粗筛候选 {coarse_count} 道 -> 匹配中文难度命中 {len(matched)} 题{dep_note}，"
            f"已派发 {dispatched_count} 题进入槽位攻关，{queued_count} 题加入溢出接力队列{extra_note}。"
        )
        return {
            "ok": True,
            "ok_desks": ok_desks,
            "total_desks": len(problems),
            "open_fetched": total_open_fetched,
            "coarse_candidates": coarse_count,
            "matched": len(matched),
            "matched_items": [
                {"problem": p, "id": it["id"], "points": it.get("points"), "tag": it.get("fastpass_difficulty_tag")}
                for p, it in matched
            ],
            "dispatched": dispatched_count,
            "queued": queued_count,
            "skipped": skipped_overflow,
            "elapsed_seconds": round(elapsed, 2),
        }

    def scan_and_dispatch_open_tasks(self) -> dict[str, Any]:
        """后台异步触发一键扫描存量开放题并自动派发攻关（防重入、不阻塞 HTTP、不污染增量基线）。"""
        if self._stop_event.is_set() or self.status == "stopping":
            return {"ok": False, "message": "引擎正在关闭中，无法执行存量扫描"}
        with self._backlog_scan_lock:
            if self._backlog_scanning:
                return {"ok": False, "busy": True, "message": "存量开放题扫描正在进行中，请稍候..."}
            self._backlog_scanning = True

        self.events.publish("state", {"backlog_scanning": True})

        def _worker() -> None:
            try:
                self._run_backlog_scan_and_dispatch()
            except Exception as exc:
                log(f"[存量扫荡] 扫描执行异常：{exc}")
            finally:
                with self._backlog_scan_lock:
                    self._backlog_scanning = False
                self.events.publish("state", {
                    "backlog_scanning": False,
                    "slots": self.guard.get_slots_snapshot(self.get_wait_timeout()),
                    "overflow_queue": self._get_overflow_snapshot(),
                })

        threading.Thread(target=_worker, daemon=True, name="backlog-scan-dispatch").start()
        return {"ok": True, "message": "已开始扫描存量开放题..."}

    def update_config(self, partial: dict[str, Any]) -> dict[str, Any]:
        with self._cfg_lock:
            merged, applied_now, next_task = validate_config_patch(self._config, partial)
            mcfg = resolve_agy_model_config(merged["agy_model"], merged["agy_effort"], merged["submit_model"])
            old_parallel = bool(self._config.get("parallel"))
            old_slots = self._effective_slots(self._config)
            new_slots = self._effective_slots(merged)
            if new_slots < old_slots:
                busy_above = self.guard.active_slot_indices_above(new_slots)
                if busy_above:
                    busy_text = "、".join(f"#{i}" for i in busy_above)
                    raise ValueError(f"槽位 {busy_text} 正在运行中，请等待完成或先手动终止后再减少槽位")
            self._config = merged
            self._model_cfg = mcfg
            cfg_copy = dict(merged)
            cfg_copy["problems"] = list(merged["problems"])
            mcfg_copy = dict(mcfg)

        self.guard.set_max_slots(new_slots)

        if self._persist_config:
            _atomic_write_json(self._config_path, cfg_copy)

        ov_enabled = bool(cfg_copy.get("overflow_enabled", True))
        ov_max = int(cfg_copy.get("overflow_max_size", 0) or 0)
        cleared_ov = 0
        trimmed_ov = 0
        with self._overflow_lock:
            if not ov_enabled and self._overflow_queue:
                cleared_ov = len(self._overflow_queue)
                self._overflow_queue.clear()
                self._persist_overflow_queue_locked()
            elif ov_enabled and ov_max > 0 and len(self._overflow_queue) > ov_max:
                trimmed_ov = len(self._overflow_queue) - ov_max
                self._overflow_queue = self._overflow_queue[:ov_max]
                self._persist_overflow_queue_locked()
        if cleared_ov > 0:
            log(f"[控制台] 溢出接力已关闭，已清空当前队列中的 {cleared_ov} 道排队题。")
        elif trimmed_ov > 0:
            log(f"[控制台] 溢出排队上限已调整为 {ov_max}，已裁切队尾多余的 {trimmed_ov} 道排队题。")

        if applied_now or next_task:
            log(
                f"[控制台] 配置已更新 | 立即生效={applied_now or '无'} | 下一题生效={next_task or '无'}"
                + (f" | 提示={mcfg_copy['warning']}" if mcfg_copy["warning"] else "")
            )
        slots_snapshot = self.guard.get_slots_snapshot(int(cfg_copy["wait_timeout"]))
        overflow_snapshot = self._get_overflow_snapshot()
        self.events.publish("state", {
            "config": cfg_copy,
            "resolved_model": mcfg_copy,
            "desks": self._get_desks_snapshot(),
            "slots": slots_snapshot,
            "overflow_queue": overflow_snapshot,
        })

        # 槽位扩容或开启并行后：后台守护线程优先接力排队首题，再预热剩余空闲热槽位（不阻塞 HTTP 返回）
        if (
            cfg_copy["parallel"]
            and (not old_parallel or new_slots > old_slots)
            and not self._stop_event.is_set()
            and self.status != "stopping"
        ):
            threading.Thread(
                target=self._relay_and_prewarm_after_scale_up,
                args=(old_slots, new_slots),
                daemon=True,
                name=f"slot-scale-relay-{old_slots}-to-{new_slots}",
            ).start()
        return {
            "ok": True,
            "config": cfg_copy,
            "resolved_model": mcfg_copy,
            "slots": slots_snapshot,
            "overflow_queue": overflow_snapshot,
            "applied_immediately": applied_now,
            "applies_next_task": next_task,
            "warning": mcfg_copy["warning"],
        }

    def _get_desks_snapshot(self) -> list[dict[str, Any]]:
        cfg = self.get_config()
        enabled_set = set(cfg["problems"])
        ordered = list(DEFAULT_PROBLEMS) + [p for p in cfg["problems"] if p not in DEFAULT_PROBLEMS]
        rows: list[dict[str, Any]] = []
        with self._seen_lock:
            for prob in ordered:
                st = self._desk_status.get(prob) or {}
                rows.append({
                    "problem": prob,
                    "enabled": prob in enabled_set,
                    "seen_count": len(self._seen_by_problem.get(prob) or ()),
                    "last_scan_at": str(st.get("last_scan_at") or ""),
                    "last_elapsed_seconds": st.get("last_elapsed_seconds"),
                    "last_error": str(st.get("last_error") or ""),
                    "last_passed": int(st.get("last_passed") or 0),
                    "last_skipped": int(st.get("last_skipped") or 0),
                })
        return rows

    def _build_overflow_snapshot_locked(self) -> list[dict[str, Any]]:
        now_mono = time.monotonic()
        now_wall = time.time()
        rows: list[dict[str, Any]] = []
        for e in self._overflow_queue:
            enq_mono = float(e.get("enqueued_mono") or now_mono)
            queued_sec = max(0.0, now_mono - enq_mono)
            enq_ts = e.get("enqueued_ts")
            if not isinstance(enq_ts, (int, float)) or float(enq_ts) <= 0:
                enq_ts = now_wall - queued_sec
            item = e.get("item") or {}
            rows.append({
                "problem": str(e.get("problem") or ""),
                "task_id": str(item.get("id") or ""),
                "points": item.get("points"),
                "role": str(item.get("role") or ""),
                "fastpass_tag": str(item.get("fastpass_difficulty_tag") or ""),
                "plain_zh": str(item.get("plain_zh") or "")[:120],
                "enqueued_at": str(e.get("enqueued_at") or ""),
                "enqueued_ts": round(float(enq_ts), 3),
                "queued_seconds": round(queued_sec, 1),
            })
        return rows

    def _get_overflow_snapshot(self) -> list[dict[str, Any]]:
        with self._overflow_lock:
            return self._build_overflow_snapshot_locked()

    def get_state_snapshot(self, *, log_limit: int = 200) -> dict[str, Any]:
        cfg = self.get_config()
        mcfg = self.get_resolved_model()
        with self._status_lock:
            status = self._status
            scanning = self._scanning
            next_mono = self._next_scan_mono
        next_in = round(max(0.0, next_mono - time.monotonic()), 1) if isinstance(next_mono, (int, float)) else None
        with self._seen_lock:
            scan_info = dict(self._last_scan)
            total_seen = sum(len(v) for v in self._seen_by_problem.values())
        scan_info.update({
            "scanning": scanning,
            "next_scan_in_seconds": next_in,
            "total_seen": total_seen,
        })
        with self._quota_lock:
            quota_copy = dict(self._quota)
        with self._models_lock:
            models_copy = {
                **self._models,
                "items": [dict(it) for it in (self._models.get("items") or [])],
            }
        with self._stats_lock:
            stats_copy = dict(self._session_stats)
        with self._log_lock:
            logs_list = list(self._log_buffer)[-max(1, log_limit):]
        with self._history_lock:
            history_list = list(self._history)
        with self._backlog_scan_lock:
            backlog_scanning = self._backlog_scanning
        return {
            "app_version": APP_VERSION,
            "server_now": round(time.time(), 3),
            "update_info": self.get_update_info_snapshot(),
            "status": status,
            "backlog_scanning": backlog_scanning,
            "pid": os.getpid(),
            "started_at": self._started_wall,
            "uptime_seconds": round(max(0.0, time.monotonic() - self._started_mono), 1),
            "agy_bin": self.agy_bin or "",
            "agy_available": bool(self.agy_bin),
            "config": cfg,
            "resolved_model": mcfg,
            "models": models_copy,
            "desks": self._get_desks_snapshot(),
            "scan": scan_info,
            "slots": self.guard.get_slots_snapshot(int(cfg["wait_timeout"])),
            "bg_verifications": self._get_bg_verifications_snapshot(),
            "overflow_queue": self._get_overflow_snapshot(),
            "rate_limit": self.get_rate_limit_snapshot(),
            "resubmit_queue": self._get_resubmit_snapshot(),
            "prewarm": get_prewarm_status(),
            "quota": quota_copy,
            "stats": stats_copy,
            "logs": logs_list,
            "history": history_list,
        }

    def run_once(self) -> int:
        self.log_startup_banner()
        self._prepare_workspace_once()
        self.run_single_scan()
        self.shutdown()
        return 0

    def run_cli_forever(self) -> int:
        self.log_startup_banner()
        self._prepare_workspace_once()
        self._ensure_watchdog_started()
        self._ensure_patrol_worker_started()
        self._ensure_resubmit_worker_started()
        with self._overflow_lock:
            restored_ov = len(self._overflow_queue)
        if restored_ov > 0:
            log(f"[控制台] 已从本地恢复 {restored_ov} 道持久化排队题，后台独立巡检将自动核验状态。")
            self._patrol_wake.set()
            self._trigger_handoff_if_waiting_async("restore_queue")
        self._trigger_periodic_prewarms(initial=True)
        with self._status_lock:
            self._status = "running"
        try:
            while True:
                self.run_single_scan()
                self._trigger_periodic_prewarms(initial=False)
                time.sleep(self.get_config()["interval"])
        except KeyboardInterrupt:
            log("收到中断信号，正在清理并退出...")
            self.shutdown()
            return 0


def main() -> int:
    args = parse_args()
    if args.web:
        if str(SCRIPT_DIR) not in sys.path:
            sys.path.insert(0, str(SCRIPT_DIR))
        try:
            import web_server
        except ImportError as exc:
            log(f"错误：未找到同级 Web 服务模块 web_server.py: {exc}")
            return 1
        return web_server.run_web_server(
            port=args.port,
            open_browser=not args.no_browser,
            cli_args=args,
        )

    if not CLI_SCRIPT.is_file():
        log(f"错误：未找到官方 CLI 脚本 {CLI_SCRIPT}")
        return 1
    if args.interval < 60:
        log("警告：为遵守平台频率规范，已将轮询间隔下限修正为 60 秒。")
        args.interval = 60
    if args.max_parallel < 1:
        log("警告：--max-parallel 至少为 1，已自动修正为 1。")
        args.max_parallel = 1
    if args.parallel and args.max_parallel > 8:
        log("警告：同时运行超过 8 个 agy 会占用极高 CPU/内存，请留意机器负载。")
    if not args.parallel and "--max-parallel" in sys.argv:
        log("提示：检测到 --max-parallel 但未传 --parallel，当前仍保持默认单 agy 模式（如需并行请同时加上 --parallel）。")

    try:
        cfg = config_from_cli_args(args)
        engine = MonitorEngine(cfg, persist_config=False)
    except ValueError as exc:
        log(f"错误：{exc}")
        return 1

    if args.once:
        return engine.run_once()
    return engine.run_cli_forever()


if __name__ == "__main__":
    raise SystemExit(main())
