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
from collections import OrderedDict, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
import ctypes
from datetime import datetime
from email.utils import parsedate_to_datetime
import errno
import gzip
import hashlib
import http.client
import json
import os
from pathlib import Path
import queue
import re
import shutil
import signal
import ssl
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Callable, Iterator
import urllib.error
from urllib.parse import quote, urlparse
import urllib.request
import zipfile

if os.name == "nt":
    import msvcrt
else:
    import fcntl

try:
    import winsound
except ImportError:
    winsound = None  # type: ignore[assignment]


SCRIPT_DIR = Path(__file__).resolve().parent
CLI_SCRIPT = SCRIPT_DIR / "goldbach-proofs-cli" / "goldbach_cli.py"
FAST_CHECK_SCRIPT = SCRIPT_DIR / "fast_check.py"
WORK_DIR = SCRIPT_DIR / "goldbach-work"
MAIN_GRH_BUILD_LIB_DIR = WORK_DIR / "lean" / ".lake" / "build" / "lib" / "lean"
MAIN_GRH_OLEAN_PATH = MAIN_GRH_BUILD_LIB_DIR / "Main.olean"
WORKTREES_DIR = SCRIPT_DIR / "goldbach-worktrees"
STATE_FILE = SCRIPT_DIR / ".watch_tasks_seen.json"
LOCK_FILE = SCRIPT_DIR / ".watch_tasks_agy.lock"
WEB_CONFIG_FILE = SCRIPT_DIR / ".watch_tasks_web_config.json"
HISTORY_FILE = SCRIPT_DIR / ".watch_tasks_history.json"
STATS_ARCHIVE_FILE = SCRIPT_DIR / ".watch_tasks_stats_archive.json"
PENDING_RECEIPTS_FILE = SCRIPT_DIR / ".watch_tasks_pending_receipts.json"
RULE_SENTINEL_FILE = SCRIPT_DIR / ".watch_tasks_rule_sentinel.json"
RATE_STATE_FILE = SCRIPT_DIR / ".watch_tasks_rate_state.json"
OVERFLOW_QUEUE_FILE = SCRIPT_DIR / ".watch_tasks_overflow_queue.json"
LOG_DIR = SCRIPT_DIR / "watch_tasks_logs"
RESUBMIT_WORKTREE_DIR = WORKTREES_DIR / "resubmit-runner"
UPDATE_BACKUP_DIR = SCRIPT_DIR / ".update_backup"

APP_VERSION = "2.1.3"
DEFAULT_GITHUB_REPO = "SeraphinaXaihi/goldbach-watch-console"
GITHUB_REPO = (os.environ.get("GOLDBACH_WATCH_GITHUB_REPO") or DEFAULT_GITHUB_REPO).strip() or DEFAULT_GITHUB_REPO
UPDATE_WHITELIST_FILES: tuple[str, ...] = (
    "watch_tasks.py",
    "web_server.py",
    "dashboard.html",
    "fast_check.py",
    "启动控制台.vbs",
    "console_icon.ico",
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
PENDING_RECEIPT_MAX_AGE_SECONDS = 12 * 3600.0  # WAIT_TIMEOUT 收据最长持续追踪 12 小时后归档
PENDING_RECEIPT_MAX_PER_TICK = 3            # 单轮最多查询 3 条到期收据，严格节流防 429
PENDING_RECEIPT_MAX_ITEMS = 128             # 待追回收据持久化上限，防长期运行内存增长
RULE_SENTINEL_INTERVAL_SECONDS = 1800.0     # 平台规则变动哨兵低频巡检周期（30 分钟）
THROTTLE_ALERT_THRESHOLD = 3                # 连续触发 3 次及以上 429 或慢排队退避时触发限流预警
THROTTLE_ALERT_COOLDOWN_SECONDS = 900.0     # 同类限流预警最小间隔（15 分钟防刷屏）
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

# 方案 A（0-token 研究级判定）与轻量观察池常量
DEFAULT_RESEARCH_MAX_DIM_L = 22
RESEARCH_DIFFICULTY_TAG_LABEL = "难度：研究级"
_ZH_RESEARCH_DIFFICULTY_RE = re.compile(
    r"(?:难度\s*[：:]\s*研究级|【\s*难度\s*[：:]\s*研究(?:级)?\s*】|难度为研究级|difficulty\s*:\s*research(?:-level)?)",
    re.IGNORECASE,
)
_UNSOLVABLE_RESEARCH_PHRASES: tuple[str, ...] = (
    "核心缺口",
    "方法征集",
    "研究猜想",
    "新猜想",
    "开放猜想",
    "奇异级数",
    "l-函数零点",
    "l函数零点",
    "零点二阶矩",
    "单侧攻关",
    "无条件证明",
)
_LARGE_EVEN_ASYMPTOTIC_MARKERS: tuple[str, ...] = (
    "充分大偶数",
    "充分大整数",
    "sufficiently large even",
    "sufficiently large integer",
)
_PRIME_ANALYTIC_MARKERS: tuple[str, ...] = (
    "素数",
    "prime",
    "哥德巴赫",
    "goldbach",
    "vonmangoldt",
    "奇异级数",
    "狄利克雷",
    "dirichlet",
    "圆法",
    "筛法",
    "次弧",
    "minor arc",
    "major arc",
)

# 轻量有界解锁/回流观察池常量（严禁破坏 0.3s 扫台与 10 req/min 限流）
WATCH_POOL_MAX_ENTRIES = 128
WATCH_POOL_ENTRY_TTL_SECONDS = 6 * 3600.0
WATCH_POOL_AWAITING_FALLBACK_INTERVAL = 300.0
WATCH_POOL_MAX_RECHECKS_PER_ROUND = 2

# 预筛前沿/不可行拦截规则表：(仅无前置依赖时生效, 关键词集合, 跳过原因)
# 注：“【难度：研究级】”已由下方方案 A 精细规则接管，不再无差别一刀切拦截
_RESEARCH_KEYWORD_RULES: tuple[tuple[bool, tuple[str, ...], str], ...] = (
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
    safe_msg = sanitize_github_text(str(msg))
    ts = now_str()
    if sys.stdout is not None:
        try:
            print(f"[{ts}] {safe_msg}", flush=True)
        except Exception:
            pass
    with _LOG_LISTENERS_LOCK:
        _LOG_SEQ += 1
        entry = {"id": _LOG_SEQ, "ts": ts, "level": _infer_log_level(safe_msg), "message": safe_msg}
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


def find_main_grh_lib_dir(main_repo_dir: Path | None = None) -> Path | None:
    """探测主仓库已预编译的 GRH 只读 build 目录（优先顶层 .lake/build，兼容官方 dep-lib 的 Migrated/grh_show_term build）。"""
    repo_dir = main_repo_dir if main_repo_dir is not None else WORK_DIR
    for cand in (
        repo_dir / "lean" / ".lake" / "build" / "lib" / "lean",
        repo_dir / "lean" / "Migrated" / "lsernau" / "grh-lean" / "grh_show_term" / ".lake" / "build" / "lib" / "lean",
    ):
        if (cand / "Main.olean").is_file():
            return cand
    return None


def is_main_grh_prebuilt(main_repo_dir: Path | None = None) -> bool:
    """检查主仓库是否已预编译 GRH 共享库 Main.olean（零副作用 stat）。"""
    return find_main_grh_lib_dir(main_repo_dir=main_repo_dir) is not None


def build_agy_lean_path(
    slot_work_dir: Path,
    *,
    main_repo_dir: Path | None = None,
    base_lean_path: str = "",
) -> str:
    """构造透传给 agy 子进程的 LEAN_PATH：槽位路径在前，主仓顶层 Conjectures 缓存与主仓 GRH 只读路径依次在后。"""
    repo_root = main_repo_dir if main_repo_dir is not None else WORK_DIR
    main_top_lib = repo_root / "lean" / ".lake" / "build" / "lib" / "lean"
    main_grh_lib = find_main_grh_lib_dir(main_repo_dir=repo_root)
    if not main_top_lib.is_dir() and main_grh_lib is None:
        return base_lean_path

    slot_lean_dir = slot_work_dir / "lean"
    slot_pkg_root = slot_lean_dir / ".lake" / "packages"
    slot_lib = slot_lean_dir / ".lake" / "build" / "lib" / "lean"

    tail_norms: set[str] = set()
    for p in (main_top_lib, main_grh_lib):
        if p is not None:
            try:
                tail_norms.add(os.path.normcase(str(p.resolve())))
            except OSError:
                tail_norms.add(os.path.normcase(str(p)))

    entries: list[str] = []
    seen: set[str] = set()

    def _add(p: str | Path) -> None:
        raw = str(p).strip()
        if not raw:
            return
        try:
            key = os.path.normcase(str(Path(raw).resolve()))
        except OSError:
            key = os.path.normcase(raw)
        if key not in seen:
            seen.add(key)
            entries.append(raw)

    if base_lean_path:
        for part in base_lean_path.split(os.pathsep):
            raw = part.strip()
            if not raw:
                continue
            try:
                part_key = os.path.normcase(str(Path(raw).resolve()))
            except OSError:
                part_key = os.path.normcase(raw)
            # 先跳过与主仓相同的旧项，确保槽位路径永远排在主仓只读路径之前
            if part_key not in tail_norms:
                _add(raw)

    if slot_pkg_root.is_dir():
        for child in sorted(slot_pkg_root.iterdir()):
            lib_dir = child / ".lake" / "build" / "lib" / "lean"
            if lib_dir.is_dir():
                _add(lib_dir)
    _add(slot_lib)
    if main_top_lib.is_dir():
        _add(main_top_lib)
    if main_grh_lib is not None:
        _add(main_grh_lib)
    return os.pathsep.join(entries)


def build_cli_env(
    site: str,
    *,
    work_dir: Path | None = None,
    main_repo_dir: Path | None = None,
) -> dict[str, str]:
    env = os.environ.copy()
    env["GOLDBACH_SITE"] = site.rstrip("/")
    if work_dir is not None:
        lean_path = build_agy_lean_path(
            work_dir,
            main_repo_dir=main_repo_dir,
            base_lean_path=env.get("LEAN_PATH", ""),
        )
        if lean_path:
            env["LEAN_PATH"] = lean_path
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


def _kill_proc_tree_fast(proc: subprocess.Popen[Any] | None) -> None:
    """跨平台强杀子进程及其整棵子进程树（Windows 使用无黑框 taskkill /T /F 并兜底 proc.kill()）。"""
    if proc is None:
        return
    try:
        if proc.poll() is not None:
            return
    except Exception:
        pass
    pid = getattr(proc, "pid", None)
    if os.name == "nt" and pid:
        try:
            subprocess.run(
                ["taskkill", "/PID", str(pid), "/T", "/F"],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=8,
                **_hidden_subprocess_kwargs(),
            )
        except Exception:
            pass
    elif os.name != "nt" and pid:
        try:
            os.killpg(pid, signal.SIGKILL)
        except Exception:
            pass
    try:
        if proc.poll() is None:
            proc.kill()
    except Exception:
        pass
    try:
        proc.wait(timeout=3.0)
    except Exception:
        pass


def _run_cmd(
    cmd: list[str],
    *,
    timeout: int = 30,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    """统一封装外部子进程调用：UTF-8 捕获、DEVNULL 输入、Windows 无黑框，且超时时强杀整棵子进程树防孤儿泄漏。"""
    kwargs: dict[str, Any] = dict(_hidden_subprocess_kwargs())
    if os.name != "nt":
        kwargs["start_new_session"] = True
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
        **kwargs,
    )
    try:
        stdout, stderr = proc.communicate(timeout=timeout)
        return subprocess.CompletedProcess(cmd, proc.returncode, stdout or "", stderr or "")
    except subprocess.TimeoutExpired:
        _kill_proc_tree_fast(proc)
        try:
            proc.communicate(timeout=2.0)
        except Exception:
            pass
        raise
    except BaseException:
        _kill_proc_tree_fast(proc)
        raise


def _atomic_write_json(path: Path, payload: dict[str, Any] | list[Any], *, compact: bool = False) -> None:
    """线程/跨进程安全原子 JSON 写盘：唯一临时文件 + Windows 瞬时锁重试 + 异常清理。"""
    path.parent.mkdir(parents=True, exist_ok=True)
    text = (
        json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + "\n"
        if compact
        else json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
    )
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(text)
        last_err: OSError | None = None
        for attempt in range(6):
            try:
                os.replace(tmp_path, path)
                last_err = None
                break
            except PermissionError as exc:
                last_err = exc
                time.sleep(0.03 * (attempt + 1))
        if last_err is not None:
            raise last_err
    finally:
        try:
            if tmp_path.exists():
                tmp_path.unlink(missing_ok=True)
        except OSError:
            pass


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


_WIN32_KERNEL32_LOCK = threading.Lock()
_WIN32_KERNEL32_READY = False
_WIN32_KERNEL32: Any = None
_RECEIPT_POLL_ENV_LOCK = threading.Lock()


def _get_win32_kernel32() -> Any:
    global _WIN32_KERNEL32_READY, _WIN32_KERNEL32
    if _WIN32_KERNEL32_READY:
        return _WIN32_KERNEL32
    with _WIN32_KERNEL32_LOCK:
        if _WIN32_KERNEL32_READY:
            return _WIN32_KERNEL32
        from ctypes import wintypes
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        k32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
        k32.OpenProcess.restype = wintypes.HANDLE
        k32.GetExitCodeProcess.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
        k32.GetExitCodeProcess.restype = wintypes.BOOL
        k32.CloseHandle.argtypes = [wintypes.HANDLE]
        k32.CloseHandle.restype = wintypes.BOOL
        _WIN32_KERNEL32 = k32
        _WIN32_KERNEL32_READY = True
        return k32


def is_pid_alive(pid: int) -> bool:
    """64 位安全进程存活探测（校验 GetExitCodeProcess == STILL_ACTIVE，杜绝僵尸句柄误判存活与句柄截断）。"""
    if pid <= 0:
        return False
    if os.name == "nt":
        PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
        SYNCHRONIZE = 0x00100000
        STILL_ACTIVE = 259
        ERROR_ACCESS_DENIED = 5
        try:
            k32 = _get_win32_kernel32()
            ctypes.set_last_error(0)
            handle = k32.OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION | SYNCHRONIZE, False, int(pid))
            if not handle:
                return ctypes.get_last_error() == ERROR_ACCESS_DENIED
            try:
                exit_code = ctypes.c_ulong(0)
                if k32.GetExitCodeProcess(handle, ctypes.byref(exit_code)):
                    return int(exit_code.value) == STILL_ACTIVE
                return True
            finally:
                k32.CloseHandle(handle)
        except Exception:
            return False
    try:
        os.kill(pid, 0)
        return True
    except PermissionError:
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
    """精准清理指定题号残留的 `goldbach_cli.py status ... --wait` 后台 Python 进程（正则词边界，防止前缀误杀并行槽位）。"""
    if not task_id or os.name != "nt":
        return 0
    ps_script = (
        "$ErrorActionPreference='SilentlyContinue'; "
        "$tid=$env:TARGET_TID; "
        "if (-not $tid) { exit 0 }; "
        "$pat='(?:^|[\\s=\"''])' + [regex]::Escape($tid) + '(?:$|[\\s\"''])'; "
        "Get-CimInstance Win32_Process | Where-Object { "
        "$_.ProcessId -ne $PID -and $_.Name -match '^(python|py)' "
        "-and $_.CommandLine -and $_.CommandLine -like '*goldbach_cli.py*' "
        "-and $_.CommandLine -like '*status*' -and $_.CommandLine -like '*--wait*' "
        "-and ($_.CommandLine -match $pat) "
        "} | ForEach-Object { $_.ProcessId }"
    )
    env = os.environ.copy()
    env["TARGET_TID"] = str(task_id)
    try:
        proc = _run_cmd(["powershell", "-NoProfile", "-Command", ps_script], timeout=10, env=env)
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
    """使用官方 CLI 的 poll_status 对内存收据字典做一次零 Token 即时状态查询（加互斥锁保护进程环境变量）。"""
    if not isinstance(state, dict) or not state.get("token"):
        return None
    try:
        with _RECEIPT_POLL_ENV_LOCK:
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
    except (Exception, SystemExit):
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
        self._mutex_path = lock_path.with_name(lock_path.name + ".mutex")
        self._max_slots = max(1, max_slots)
        self._on_state_change = on_state_change
        self._on_slot_waiting = on_slot_waiting
        self._thread_lock = threading.Lock()
        self._slots: dict[int, dict[str, Any]] = {}
        self._procs: dict[int, subprocess.Popen[str]] = {}
        self._runtime: dict[int, dict[str, Any]] = {}
        self._done_events: dict[int, threading.Event] = {}
        self._ext_cache_sig: tuple[int, int] | None = None
        self._ext_cache_ts: float = 0.0
        self._ext_cache_items: list[dict[str, Any]] = []

    @contextmanager
    def _cross_process_lock(self, timeout: float = 5.0) -> Iterator[None]:
        """OS 级跨进程互斥文件锁，消除双 watch_tasks 进程并发抢占同一槽位的 TOCTOU 竞态。"""
        self._mutex_path.parent.mkdir(parents=True, exist_ok=True)
        open_flags = os.O_CREAT | os.O_RDWR | getattr(os, "O_BINARY", 0)
        fd = -1
        locked = False
        try:
            fd = os.open(str(self._mutex_path), open_flags)
            deadline = time.monotonic() + max(0.5, float(timeout))
            while True:
                try:
                    os.lseek(fd, 0, os.SEEK_SET)
                    if os.name == "nt":
                        msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
                    else:
                        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    locked = True
                    break
                except OSError:
                    if time.monotonic() >= deadline:
                        break
                    time.sleep(0.03)
            yield
        except OSError:
            yield
        finally:
            if locked and fd >= 0:
                try:
                    os.lseek(fd, 0, os.SEEK_SET)
                    if os.name == "nt":
                        msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)
                    else:
                        fcntl.flock(fd, fcntl.LOCK_UN)
                except OSError:
                    pass
            if fd >= 0:
                try:
                    os.close(fd)
                except OSError:
                    pass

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
        nm = max(1, int(new_max))
        with self._thread_lock:
            self._max_slots = nm
            self._flush_lock_locked()
        with _GIT_WORKTREE_LOCK:
            for k in [idx for idx in _SLOT_READY_SHA if idx > nm]:
                _SLOT_READY_SHA.pop(k, None)
            for k in [idx for idx in _SLOT_MASKED_SHA if idx > nm]:
                _SLOT_MASKED_SHA.pop(k, None)
        self._notify_change()

    def try_set_max_slots(self, new_max: int) -> tuple[bool, list[int]]:
        """原子校验高编号活跃槽位并更新槽位上限，防止缩容 TOCTOU 竞态。"""
        nm = max(1, int(new_max))
        with self._thread_lock:
            busy = {idx for idx in self._slots if idx > nm}
            for item in self._read_external_active(force=True):
                s_idx = int(item.get("slot", 0) or 0)
                if s_idx > nm:
                    busy.add(s_idx)
            if busy:
                return False, sorted(busy)
            self._max_slots = nm
            self._flush_lock_locked()
        with _GIT_WORKTREE_LOCK:
            for k in [idx for idx in _SLOT_READY_SHA if idx > nm]:
                _SLOT_READY_SHA.pop(k, None)
            for k in [idx for idx in _SLOT_MASKED_SHA if idx > nm]:
                _SLOT_MASKED_SHA.pop(k, None)
        self._notify_change()
        return True, []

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
                _kill_proc_tree_fast(proc)
            except Exception as exc:
                log(f"结束槽位 #{slot_idx} agy 进程树失败（PID={proc.pid}）: {exc}")
        if target_gap:
            killed = kill_orphan_status_wait_processes(target_gap)
            if killed and log_orphans:
                log(f"已额外清理槽位 #{slot_idx}（{target_gap}）残留的 {killed} 个 status --wait 子进程。")

    def _read_external_active(self, *, force: bool = False) -> list[dict[str, Any]]:
        try:
            st = self._lock_path.stat()
            sig = (int(st.st_mtime_ns), int(st.st_size))
        except OSError:
            self._ext_cache_sig = None
            self._ext_cache_items = []
            return []
        now_m = time.monotonic()
        if not force and self._ext_cache_sig == sig and (now_m - self._ext_cache_ts) < 1.5:
            return [dict(x) for x in self._ext_cache_items]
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
        alive_ext = [
            item
            for item in items
            if int(item.get("pid", 0) or 0) != my_pid
            and (is_pid_alive(int(item.get("pid", 0) or 0)) or is_pid_alive(int(item.get("agy_pid", 0) or 0)))
        ]
        self._ext_cache_sig = sig
        self._ext_cache_ts = now_m
        self._ext_cache_items = [dict(x) for x in alive_ext]
        return alive_ext

    def _flush_lock_locked(self) -> None:
        with self._cross_process_lock():
            combined = self._read_external_active(force=True) + [dict(v) for v in self._slots.values()]
            if not combined:
                self._lock_path.unlink(missing_ok=True)
                self._ext_cache_sig = None
                self._ext_cache_items = []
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
        """为 task_id 申请空闲槽位编号（1..max_slots）；加跨进程文件锁保证多进程无 TOCTOU 竞态。"""
        with self._thread_lock:
            with self._cross_process_lock():
                all_active = self._read_external_active(force=True) + list(self._slots.values())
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
                    "expected_points": None,
                    "raw_points": None,
                    "multiplier": None,
                    "terminated_reason": None,
                    "terminating": False,
                }
                self._done_events[slot_idx] = threading.Event()
                combined = [i for i in all_active if int(i.get("pid", 0) or 0) != os.getpid()] + [dict(v) for v in self._slots.values()]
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
        expected_points: int | None = None,
        raw_points: int | None = None,
        multiplier: float | None = None,
    ) -> None:
        with self._thread_lock:
            if (rt := self._runtime.get(slot_idx)) is not None:
                eff_raw = raw_points if isinstance(raw_points, int) else candidate_points
                eff_pts = expected_points if isinstance(expected_points, int) else candidate_points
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
                    candidate_points=eff_pts,
                    listed_points=eff_raw,
                    expected_points=expected_points if isinstance(expected_points, int) else None,
                    raw_points=eff_raw,
                    multiplier=float(multiplier) if isinstance(multiplier, (int, float)) and not isinstance(multiplier, bool) else None,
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

    def is_slot_stopping_or_gone(self, slot_idx: int, expected_task_id: str | None = None) -> bool:
        """检查槽位是否已被释放、替换或标记终止，防止拉起孤儿 agy 进程。"""
        with self._thread_lock:
            slot = self._slots.get(slot_idx)
            rt = self._runtime.get(slot_idx)
            if slot is None or rt is None:
                return True
            if expected_task_id and slot.get("task_id") != expected_task_id:
                return True
            return bool(rt.get("terminating") or rt.get("terminated_reason"))

    def bind_process_if_active(
        self,
        slot_idx: int,
        proc: subprocess.Popen[str],
        *,
        expected_task_id: str | None = None,
        work_dir: Path | None = None,
    ) -> bool:
        """仅当槽位仍归属当前任务且未标记终止时绑定子进程，否则返回 False 供调用方立即树杀。"""
        with self._thread_lock:
            slot = self._slots.get(slot_idx)
            rt = self._runtime.get(slot_idx)
            if (
                slot is None
                or rt is None
                or (expected_task_id and slot.get("task_id") != expected_task_id)
                or rt.get("terminating")
                or rt.get("terminated_reason")
            ):
                return False
            self._procs[slot_idx] = proc
            slot["agy_pid"] = proc.pid
            if work_dir is not None:
                slot["work_dir"] = str(work_dir)
            self._flush_lock_locked()
        self._notify_change()
        return True

    def bind_process(self, slot_idx: int, proc: subprocess.Popen[str], work_dir: Path | None = None) -> None:
        self.bind_process_if_active(slot_idx, proc, work_dir=work_dir)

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

    def pick_waiting_slot_for_handoff(
        self,
        preferred_slot: int | None = None,
        *,
        exclude_slots: set[int] | None = None,
    ) -> dict[str, Any] | None:
        """挑选待移交后台静默核验的 status_waiting 槽位（指定槽位或最早进入等待态的槽位），返回其运行时上下文副本。"""
        self.refresh_waiting_states()
        now_mono = time.monotonic()
        excluded = exclude_slots or set()
        with self._thread_lock:
            candidates: list[tuple[float, int, dict[str, Any]]] = []
            for slot_idx, rt in self._runtime.items():
                if slot_idx in excluded:
                    continue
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
                    "expected_points": rt.get("expected_points"),
                    "raw_points": rt.get("raw_points"),
                    "multiplier": rt.get("multiplier"),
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

def _get_index_lock_path(repo_dir: Path) -> Path | None:
    git_dir = resolve_git_dir(repo_dir)
    return (git_dir / "index.lock") if git_dir is not None else None


def _cleanup_stale_index_lock(repo_dir: Path, *, stale_after_seconds: float = 10.0) -> bool:
    """安全清理陈旧的 git index.lock（Windows 下活 git.exe 持有句柄会自动 PermissionError 保护，绝不误删）。"""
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
        return False
    except OSError as exc:
        log(f"[Git自愈] 尝试清理索引锁 {lock_path} 失败: {exc}")
        return False


def _run_git_checkout_with_lock_recovery(
    slot_dir: Path,
    cmd: list[str],
    *,
    timeout: int,
    stale_after_seconds: float = 5.0,
) -> subprocess.CompletedProcess[str]:
    """执行 git checkout 命令；若撞上 index.lock，先尝试安全清理死锁或短暂等待活锁释放后重试一次。"""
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
            if _cleanup_stale_index_lock(slot_dir, stale_after_seconds=0.5 if os.name == "nt" else stale_after_seconds):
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


GIT_FETCH_MIN_INTERVAL_SECONDS = 18.0


def _fetch_origin_main_locked(*, min_age_seconds: float = GIT_FETCH_MIN_INTERVAL_SECONDS, log_prefix: str = "[Git预热]", log_unchanged: bool = False) -> tuple[bool, bool, float, str]:
    """在已持有 _GIT_WORKTREE_LOCK 下执行带短时节流的 `git fetch --no-tags origin main`。
    返回 (ok, throttled_cache_hit, cost_s, sha)。"""
    global _LAST_GIT_FETCH_TS, _LAST_GIT_FETCH_WALL, _LAST_GIT_COST_S, _LAST_GIT_ERROR, _LAST_ORIGIN_MAIN_SHA
    eff_min = max(0.0, float(min_age_seconds))
    now_mono = time.monotonic()
    if eff_min > 0 and _LAST_GIT_FETCH_TS > 0 and (now_mono - _LAST_GIT_FETCH_TS) < eff_min:
        sha = _LAST_ORIGIN_MAIN_SHA or _git_short_rev(WORK_DIR, "origin/main")
        if sha:
            _LAST_ORIGIN_MAIN_SHA = sha
        return True, True, 0.0, sha

    old_sha = _git_short_rev(WORK_DIR, "origin/main")
    t0 = time.monotonic()
    proc = _run_cmd(["git", "-C", str(WORK_DIR), "fetch", "--no-tags", "origin", "main"], timeout=45)
    cost = time.monotonic() - t0
    if proc.returncode != 0:
        err = ((proc.stderr or proc.stdout).strip().splitlines() or ["unknown error"])[0]
        _LAST_GIT_ERROR = err
        _LAST_GIT_COST_S = round(cost, 2)
        log(f"{log_prefix} fetch origin main 失败（耗时 {cost:.1f}s）: {err}")
        return False, False, cost, old_sha

    new_sha = _git_short_rev(WORK_DIR, "origin/main")
    first_run = _LAST_GIT_FETCH_TS == 0.0
    _LAST_GIT_FETCH_TS = time.monotonic()
    _LAST_GIT_FETCH_WALL = now_str()
    _LAST_GIT_COST_S = round(cost, 2)
    _LAST_GIT_ERROR = ""
    if new_sha:
        _LAST_ORIGIN_MAIN_SHA = new_sha
    if new_sha and old_sha and new_sha != old_sha:
        log(f"{log_prefix} origin/main 已更新: {old_sha} -> {new_sha}（耗时 {cost:.1f}s）")
    elif first_run or log_unchanged:
        log(f"{log_prefix} origin/main 已就绪: {new_sha or 'unknown'}（耗时 {cost:.1f}s）")
    return True, False, cost, (new_sha or old_sha)


def prewarm_git_origin(*, min_age_seconds: float = GIT_FETCH_MIN_INTERVAL_SECONDS, nonblocking: bool = False, log_unchanged: bool = False) -> bool:
    """轻量级 `git fetch --no-tags origin main` 预热主仓库 origin/main（内置短时节流，不触碰工作区）。"""
    global _LAST_GIT_ERROR
    if not (WORK_DIR / ".git").exists():
        return False
    eff_min = max(GIT_FETCH_MIN_INTERVAL_SECONDS, float(min_age_seconds)) if min_age_seconds > 0 else 0.0
    if eff_min > 0 and _LAST_GIT_FETCH_TS > 0 and (time.monotonic() - _LAST_GIT_FETCH_TS) < eff_min:
        return True
    if not _GIT_WORKTREE_LOCK.acquire(blocking=not nonblocking):
        return False
    try:
        ok, _, _, _ = _fetch_origin_main_locked(min_age_seconds=eff_min, log_prefix="[Git预热]", log_unchanged=log_unchanged)
        return ok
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
    """返回 Git 与 Lean 双预热引擎的结构化实时状态（安全拷贝字典快照避免并发迭代异常）。"""
    now_mono = time.monotonic()
    with _GIT_PREWARM_STATE_LOCK:
        git_running = _GIT_PREWARM_RUNNING
        git_sha = _LAST_ORIGIN_MAIN_SHA
        git_wall = _LAST_GIT_FETCH_WALL
        git_ts = _LAST_GIT_FETCH_TS
        git_cost = _LAST_GIT_COST_S
        git_err = _LAST_GIT_ERROR
    with _LEAN_WARMUP_STATE_LOCK:
        lean_running = _LEAN_WARMUP_RUNNING
        lean_wall = _LAST_LEAN_WARMUP_WALL
        lean_ts = _LAST_LEAN_WARMUP_TS
        lean_cost = _LAST_LEAN_COST_S
        lean_err = _LAST_LEAN_ERROR
    ready_slots_snap = {str(k): v for k, v in sorted(list(_SLOT_READY_SHA.items()))}
    git_age = round(max(0.0, now_mono - git_ts), 1) if git_ts > 0 else None
    lean_age = round(max(0.0, now_mono - lean_ts), 1) if lean_ts > 0 else None
    return {
        "git": {
            "running": git_running,
            "sha": git_sha,
            "last_at": git_wall,
            "age_seconds": git_age,
            "last_cost_seconds": git_cost if git_wall or git_err else None,
            "last_error": git_err,
            "hint": get_git_prewarm_hint(),
            "ready_slots": ready_slots_snap,
        },
        "lean": {
            "running": lean_running,
            "last_at": lean_wall,
            "age_seconds": lean_age,
            "last_cost_seconds": lean_cost if lean_wall or lean_err else None,
            "last_error": lean_err,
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
    """在持有 _GIT_WORKTREE_LOCK 下同步单个槽位 worktree；命中热槽位与短时 fetch 节流时走秒级快路径。"""
    global _LAST_ORIGIN_MAIN_SHA
    slot_dir = WORKTREES_DIR / f"slot-{slot_idx}"
    WORKTREES_DIR.mkdir(parents=True, exist_ok=True)
    if allow_fetch:
        # 复用短时节流缓存（18s 内或预热刚刷新过绝不重复联网），最长 120s 兜底刷新
        ok_f, _, _, sha_f = _fetch_origin_main_locked(
            min_age_seconds=max(GIT_FETCH_MIN_INTERVAL_SECONDS, 120.0),
            log_prefix=f"[槽位 #{slot_idx}]",
        )
        if not ok_f:
            log(f"警告：槽位 #{slot_idx} git fetch origin main 失败，将使用本地现有 origin/main")
        elif sha_f:
            _LAST_ORIGIN_MAIN_SHA = sha_f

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
        _run_cmd(["git", "-C", str(slot_dir), "clean", "-fd", "-e", "lean/.lake"], timeout=30)
        _SLOT_MASKED_SHA.pop(slot_idx, None)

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


UPDATE_ALLOWED_HOSTS = frozenset({
    "api.github.com",
    "github.com",
    "codeload.github.com",
    "objects.githubusercontent.com",
    "release-assets.githubusercontent.com",
})
UPDATE_MAX_ZIP_BYTES = 50 * 1024 * 1024          # 50 MiB
UPDATE_MAX_SINGLE_FILE_BYTES = 16 * 1024 * 1024  # 16 MiB
UPDATE_MAX_BACKUP_SNAPSHOTS = 5


def is_trusted_update_url(raw_url: str) -> bool:
    """严格校验热更新下载地址必须为 HTTPS 且位于受信任 GitHub 官方域名白名单（防 RCE/SSRF）。"""
    u = str(raw_url or "").strip()
    if not u:
        return False
    try:
        parsed = urlparse(u)
    except Exception:
        return False
    if parsed.scheme.lower() != "https":
        return False
    host = (parsed.hostname or "").strip().lower()
    return host in UPDATE_ALLOWED_HOSTS


def extract_whitelisted_update_zip(
    zip_path: Path,
    staging_dir: Path,
    whitelist: tuple[str, ...] = UPDATE_WHITELIST_FILES,
) -> dict[str, Path]:
    """校验更新压缩包完整性，并严格按白名单与体积上限提取核心文件（严防路径穿越与 Zip Bomb）。"""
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
            if info.file_size > UPDATE_MAX_SINGLE_FILE_BYTES:
                raise ValueError(f"更新包中文件 {fname} 体积超出 16 MiB 安全上限")
            data = zf.read(info)
            if len(data) > UPDATE_MAX_SINGLE_FILE_BYTES:
                raise ValueError(f"更新包中文件 {fname} 解压后超出 16 MiB 安全上限")
            if fname.endswith(".py"):
                try:
                    compile(data.decode("utf-8"), fname, "exec")
                except Exception as exc:
                    raise ValueError(f"更新包中 Python 文件 {fname} 语法预检失败: {exc}") from exc
            dest = staging_dir / fname
            dest.write_bytes(data)
            staged[fname] = dest

    missing_core = [f for f in UPDATE_CORE_REQUIRED_FILES if f not in staged]
    if missing_core:
        raise ValueError(f"更新包缺少必需核心文件：{', '.join(missing_core)}")
    return staged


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
    """拉起独立静默 pythonw.exe 微型脚本：等待旧进程退出与端口释放 -> 事务备份覆盖（失败自动回滚）-> 静默重启。"""
    helper_script = staging_dir / "_apply_update_restart.py"
    cfg_payload = {
        "staging_dir": str(staging_dir),
        "target_dir": str(target_dir),
        "backup_dir": str(backup_dir),
        "old_pid": int(old_pid),
        "port": int(port),
        "whitelist": list(whitelist),
        "max_backups": UPDATE_MAX_BACKUP_SNAPSHOTS,
    }
    cfg_path = staging_dir / "_update_plan.json"
    cfg_path.write_text(json.dumps(cfg_payload, ensure_ascii=False), encoding="utf-8")

    script_src = r'''from __future__ import annotations
import ctypes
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
old_pid = int(plan.get("old_pid") or 0)
port = int(plan["port"])
whitelist = [str(x) for x in plan["whitelist"]]
max_backups = max(2, int(plan.get("max_backups") or 5))

def port_is_free(p: int) -> bool:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.settimeout(0.3)
        return s.connect_ex(("127.0.0.1", p)) != 0

def pid_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    if os.name == "nt":
        try:
            from ctypes import wintypes
            k32 = ctypes.WinDLL("kernel32", use_last_error=True)
            k32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
            k32.OpenProcess.restype = wintypes.HANDLE
            k32.GetExitCodeProcess.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
            k32.GetExitCodeProcess.restype = wintypes.BOOL
            k32.CloseHandle.argtypes = [wintypes.HANDLE]
            k32.CloseHandle.restype = wintypes.BOOL
            h = k32.OpenProcess(0x1000 | 0x00100000, False, pid)
            if not h:
                return False
            try:
                code = ctypes.c_ulong(0)
                return bool(k32.GetExitCodeProcess(h, ctypes.byref(code))) and int(code.value) == 259
            finally:
                k32.CloseHandle(h)
        except Exception:
            return False
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False

deadline = time.time() + 28.0
while time.time() < deadline:
    if port_is_free(port) and not pid_alive(old_pid):
        break
    time.sleep(0.3)
time.sleep(0.4)

stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
snap_dir = backup_dir / stamp
snap_dir.mkdir(parents=True, exist_ok=True)

replaced: list[str] = []
failed_file = ""
for fname in whitelist:
    src = staging_dir / fname
    if not src.is_file():
        continue
    dst = target_dir / fname
    ok_one = False
    for _attempt in range(8):
        try:
            if dst.is_file():
                shutil.copy2(dst, snap_dir / fname)
            tmp = target_dir / f".{fname}.updating.{os.getpid()}.tmp"
            shutil.copy2(src, tmp)
            os.replace(tmp, dst)
            replaced.append(fname)
            ok_one = True
            break
        except OSError:
            time.sleep(0.35)
    if not ok_one:
        failed_file = fname
        break

if failed_file:
    # 任一文件覆盖失败立即从本次快照全量回滚，避免新旧代码混跑崩溃
    for fname in replaced:
        bak = snap_dir / fname
        if bak.is_file():
            try:
                shutil.copy2(bak, target_dir / fname)
            except OSError:
                pass
    try:
        (target_dir / "console_startup.log").write_text(
            f"[{datetime.datetime.now():%Y-%m-%d %H:%M:%S}] 热更新覆盖 {failed_file} 失败，已自动回滚至更新前版本。\n",
            encoding="utf-8",
        )
    except OSError:
        pass
else:
    # 仅保留最近 max_backups 份历史快照，防止长期运行磁盘堆积
    try:
        snaps = sorted([p for p in backup_dir.iterdir() if p.is_dir()], key=lambda p: p.name, reverse=True)
        for old_snap in snaps[max_backups:]:
            shutil.rmtree(old_snap, ignore_errors=True)
    except OSError:
        pass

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
    # cwd 设为 target_dir 而非 staging_dir，避免 Windows 锁死临时目录导致更新完成后无法自删
    popen_kw: dict[str, Any] = {
        "cwd": str(target_dir),
        "stdin": subprocess.DEVNULL,
        "stdout": subprocess.DEVNULL,
        "stderr": subprocess.DEVNULL,
        **_hidden_subprocess_kwargs(),
    }
    subprocess.Popen([py_exe, str(helper_script), str(cfg_path)], **popen_kw)


# ---------------------------------------------------------------------------
# GitHub 账号管理、Device Flow 网页授权与做题程序全链路同步
# ---------------------------------------------------------------------------

_GH_TOKEN_REDACT_RE = re.compile(
    r"(?:"
    r"gh[opusr]_[A-Za-z0-9_]{10,}|"
    r"github_pat_[A-Za-z0-9_]{10,}|"
    r"Bearer\s+[A-Za-z0-9._\-]{12,}|"
    r"Basic\s+[A-Za-z0-9+/=]{8,}|"
    r"X-Goldbach-(?:Staging-)?Auth:\s*\S+|"
    r'"contributor_pass"\s*:\s*"[^"]+"|'
    r"https?://[^/\s:@]+:[^/\s@]+@"
    r")",
    re.IGNORECASE,
)
_GH_DEVICE_CODE_RE = re.compile(r"\b([A-Z0-9]{4}-[A-Z0-9]{4})\b")
_GH_DEVICE_URI_RE = re.compile(r"(https://github\.com/login/device[^\s\"'<>,;)]*)")
_GH_LOGIN_SAFE_RE = re.compile(r"^[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?$")


def _terminate_process_tree(proc: subprocess.Popen[Any] | None) -> None:
    """跨平台安全终止子进程及其子进程树（统一复用 _kill_proc_tree_fast）。"""
    _kill_proc_tree_fast(proc)


def sanitize_github_text(text: str) -> str:
    """脱敏任何可能出现在错误或日志中的 GitHub Token / Goldbach 通行证，严禁透传到前端或日志。"""
    if not text:
        return ""
    return _GH_TOKEN_REDACT_RE.sub("[REDACTED]", str(text))


def find_gh_executable() -> str | None:
    """定位本机 GitHub CLI (`gh`) 可执行文件。"""
    found = shutil.which("gh")
    if found:
        return found
    if os.name == "nt":
        for cand in (
            Path(os.environ.get("ProgramFiles") or r"C:\Program Files") / "GitHub CLI" / "gh.exe",
            Path(os.environ.get("LOCALAPPDATA") or "") / "Programs" / "GitHub CLI" / "gh.exe",
        ):
            if cand.is_file():
                return str(cand)
    return None


def default_github_avatar_url(login: str) -> str:
    clean = str(login or "").strip()
    if not clean:
        return ""
    return f"https://github.com/{clean}.png?size=64"


def goldbach_cli_auth_store_path() -> Path:
    """严格对齐 goldbach_cli.config.user_auth_store_path() 的 90 天贡献者通行证存储路径。"""
    base = Path(os.environ.get("XDG_STATE_HOME") or (Path.home() / ".local" / "state"))
    return base / "goldbach" / "auth-v1.json"


def parse_gh_auth_hosts_json(raw_json: str) -> tuple[str, list[dict[str, Any]]]:
    """解析 `gh auth status --json hosts` 输出，返回 (当前活跃 login, 已保存账号安全列表)。"""
    try:
        data = json.loads(raw_json)
    except (TypeError, ValueError):
        return "", []
    hosts = data.get("hosts") if isinstance(data, dict) else None
    if not isinstance(hosts, dict):
        return "", []
    entries = hosts.get("github.com")
    if not isinstance(entries, list):
        return "", []

    active_login = ""
    accounts: list[dict[str, Any]] = []
    seen: set[str] = set()
    for item in entries:
        if not isinstance(item, dict):
            continue
        login = str(item.get("login") or "").strip()
        if not login or login.lower() in seen:
            continue
        seen.add(login.lower())
        state = str(item.get("state") or "").strip().lower()
        is_active = bool(item.get("active"))
        if is_active and state in ("", "success"):
            active_login = login
        accounts.append({
            "login": login,
            "active": is_active,
            "state": state or "unknown",
            "avatar_url": default_github_avatar_url(login),
        })
    if not active_login and accounts:
        first_ok = next((a["login"] for a in accounts if a.get("state") == "success"), "")
        active_login = first_ok
    accounts.sort(key=lambda a: (0 if a["active"] else 1, a["login"].lower()))
    return active_login, accounts


def parse_device_flow_output(text: str) -> tuple[str, str]:
    """从 gh auth login --web 或 goldbach_cli.py auth 的输出中提取 (8位验证码, 授权网址)。"""
    if not text:
        return "", ""
    clean = sanitize_github_text(text)
    m_code = _GH_DEVICE_CODE_RE.search(clean)
    m_uri = _GH_DEVICE_URI_RE.search(clean)
    return (m_code.group(1) if m_code else ""), (m_uri.group(1) if m_uri else "")


def check_cli_contributor_pass_status(login: str, *, auth_store_path: Path | None = None) -> dict[str, Any]:
    """只读检查 goldbach-proofs-cli 本地 auth-v1.json 中指定账号是否已有有效 90 天贡献者通行证（不返回 token）。"""
    clean = str(login or "").strip()
    if not clean:
        return {"synced": False, "expires_at": None}
    store = auth_store_path if auth_store_path is not None else goldbach_cli_auth_store_path()
    try:
        if not store.is_file():
            return {"synced": False, "expires_at": None}
        entries = json.loads(store.read_text(encoding="utf-8"))
        if not isinstance(entries, dict):
            return {"synced": False, "expires_at": None}
        item = entries.get(clean.lower())
        if (
            isinstance(item, dict)
            and isinstance(item.get("contributor_pass"), str)
            and bool(item["contributor_pass"].strip())
            and isinstance(item.get("expires_at"), int)
            and item["expires_at"] > int(time.time()) + 3600
        ):
            return {"synced": True, "expires_at": int(item["expires_at"])}
    except (OSError, ValueError):
        return {"synced": False, "expires_at": None}
    return {"synced": False, "expires_at": None}


def touch_cli_contributor_pass_active(login: str, *, auth_store_path: Path | None = None) -> bool:
    """若该账号已在 auth-v1.json 拥有有效通行证，刷新其 updated_at 使其成为无 handle 场景的首选通行证。"""
    clean = str(login or "").strip()
    if not clean:
        return False
    store = auth_store_path if auth_store_path is not None else goldbach_cli_auth_store_path()
    try:
        if not store.is_file():
            return False
        entries = json.loads(store.read_text(encoding="utf-8"))
        if not isinstance(entries, dict):
            return False
        key = clean.lower()
        item = entries.get(key)
        if not (
            isinstance(item, dict)
            and isinstance(item.get("contributor_pass"), str)
            and bool(item["contributor_pass"].strip())
            and isinstance(item.get("expires_at"), int)
            and item["expires_at"] > int(time.time()) + 3600
        ):
            return False
        item["updated_at"] = int(time.time())
        entries[key] = item
        _atomic_write_json(store, entries)
        return True
    except (OSError, ValueError):
        return False


def remove_cli_contributor_pass(login: str, *, auth_store_path: Path | None = None) -> bool:
    """安全移除指定已登出账号在 auth-v1.json 中的本地通行证（绝不影响其他账号）。"""
    clean = str(login or "").strip()
    if not clean:
        return False
    store = auth_store_path if auth_store_path is not None else goldbach_cli_auth_store_path()
    try:
        if not store.is_file():
            return False
        entries = json.loads(store.read_text(encoding="utf-8"))
        if not isinstance(entries, dict):
            return False
        key = clean.lower()
        if key not in entries:
            return False
        entries.pop(key, None)
        _atomic_write_json(store, entries)
        return True
    except (OSError, ValueError):
        return False


# 来源：Goldbach-Proofs/goldbach-web deploy/web/control_plane/scoring_tiers.py（2026-12 实测 /api/v1/scoring-tiers 对齐）
OFFICIAL_DEFAULT_SCORING_TIERS: tuple[dict[str, Any], ...] = (
    {
        "name": "L1 新手 / 轻量档",
        "min_user_points": 0,
        "min_full_task_points": 0,
        "multiplier": 1.0,
        "zero_below_task_points": 0,
    },
    {
        "name": "L2 进阶档",
        "min_user_points": 3000,
        "min_full_task_points": 200,
        "multiplier": 0.3,
        "zero_below_task_points": 0,
    },
    {
        "name": "L3 高分档",
        "min_user_points": 10000,
        "min_full_task_points": 500,
        "multiplier": 0.1,
        "zero_below_task_points": 200,
    },
    {
        "name": "L4 顶分档",
        "min_user_points": 20000,
        "min_full_task_points": 1000,
        "multiplier": 0.0,
        "zero_below_task_points": 1000,
    },
)
SCORING_TIERS_CACHE_TTL_SECONDS = 300.0
_SCORING_TIERS_CACHE_MAX = 16
_SCORING_TIERS_CACHE_LOCK = threading.Lock()
_SCORING_TIERS_CACHE: dict[str, tuple[float, dict[str, Any]]] = {}
SITE_RANKINGS_CACHE_TTL_SECONDS = 180.0
SITE_RANKINGS_NEG_TTL_SECONDS = 60.0
_SITE_RANKINGS_CACHE_MAX = 64
_SITE_RANKINGS_USER_CACHE_LOCK = threading.Lock()
_SITE_RANKINGS_USER_CACHE: dict[tuple[str, str], tuple[float, dict[str, Any] | None]] = {}
_SITE_RANKINGS_PAGE_HINTS: dict[tuple[str, str], int] = {}


def default_tier_profile_dict() -> dict[str, Any]:
    return {
        "available": False,
        "user_points": None,
        "v3_user_points": None,
        "site_rank": None,
        "site_accepted": None,
        "site_impact_points": None,
        "user_tier": "",
        "tier_min_user_points": None,
        "full_credit_threshold": None,
        "zero_below_threshold": None,
        "low_score_multiplier": None,
        "tiers": [],
        "next_tier": None,
        "progress_pct": 0.0,
        "tiers_source": "",
        "exempt_refute": None,
        "exempt_cut": None,
        "source": "",
        "updated_at": "",
    }


def default_github_state_dict() -> dict[str, Any]:
    return {
        "gh_available": bool(find_gh_executable()),
        "logged_in": False,
        "login": "",
        "name": "",
        "github_id": None,
        "email": "",
        "avatar_url": "",
        "accounts": [],
        "cli_synced": False,
        "cli_pass_expires_at": None,
        "git_user_name": "",
        "git_user_email": "",
        "tier_profile": default_tier_profile_dict(),
        "updated_at": "",
        "error": "",
    }


# ---------------------------------------------------------------------------
# v3 任务预览（scoring_preview / pending_verifications）0-token 短时缓存与档位同步
# ---------------------------------------------------------------------------

V3_PREVIEW_CACHE_TTL_SECONDS = 18.0
_V3_PREVIEW_CACHE_LOCK = threading.Lock()
_V3_PREVIEW_CACHE: dict[tuple[str, str], tuple[float, dict[str, Any]]] = {}

# 官网公开只读单题接口（GET {site}{prefix}/api/task?lemma={id}）短时缓存与 429 冷却保护
PUBLIC_TASK_STATUS_CACHE_TTL_SECONDS = 18.0
PUBLIC_TASK_STATUS_CACHE_MAX_ENTRIES = 512
_PUBLIC_TASK_STATUS_LOCK = threading.Lock()
_PUBLIC_TASK_STATUS_CACHE: OrderedDict[tuple[str, str, str], tuple[float, dict[str, Any]]] = OrderedDict()
_PUBLIC_TASK_API_COOLDOWN_UNTIL: dict[str, float] = {}

# pending_verifications > 0 短期冷却表（默认 5 分钟，有界防内存增长）
PENDING_COOLDOWN_SECONDS = 300.0
PENDING_COOLDOWN_MAX_ENTRIES = 1024
_PENDING_COOLDOWN_LOCK = threading.Lock()
_PENDING_COOLDOWN_MAP: OrderedDict[tuple[str, str], tuple[float, int, str]] = OrderedDict()
_PENDING_COUNT_TEXT_RE = re.compile(
    r"(?:pending_verifications\s*[=:]\s*|pending\s*=\s*|已有\s*)(\d+)(?:\s*份待核验)?",
    re.IGNORECASE,
)


def extract_pending_verifications_from_text(text: str) -> int | None:
    """从 agy 结果摘要或日志行中提取 pending_verifications 数值。"""
    if not text:
        return None
    m = _PENDING_COUNT_TEXT_RE.search(str(text))
    if not m:
        return None
    try:
        val = int(m.group(1))
        return val if val > 0 else None
    except ValueError:
        return None


def record_pending_cooldown(
    problem: str,
    task_id: str,
    pending_count: int,
    *,
    source: str = "",
    ttl_seconds: float = PENDING_COOLDOWN_SECONDS,
) -> None:
    """登记 pending_verifications > 0 短期冷却（默认 5 分钟），防止短时间内重复派发撞车。"""
    prob = str(problem or "").strip()
    tid = str(task_id or "").strip()
    if not tid or not isinstance(pending_count, int) or isinstance(pending_count, bool) or pending_count <= 0:
        return
    eff_ttl = max(10.0, float(ttl_seconds or PENDING_COOLDOWN_SECONDS))
    now_mono = time.monotonic()
    expires = now_mono + eff_ttl
    key = (prob, tid)
    with _PENDING_COOLDOWN_LOCK:
        # 顺手清理已过期条目，保持内存紧凑
        expired_keys = [k for k, v in _PENDING_COOLDOWN_MAP.items() if v[0] <= now_mono]
        for k in expired_keys:
            _PENDING_COOLDOWN_MAP.pop(k, None)
        _PENDING_COOLDOWN_MAP[key] = (expires, int(pending_count), str(source or ""))
        _PENDING_COOLDOWN_MAP.move_to_end(key)
        while len(_PENDING_COOLDOWN_MAP) > PENDING_COOLDOWN_MAX_ENTRIES:
            _PENDING_COOLDOWN_MAP.popitem(last=False)


def get_pending_cooldown_remaining(problem: str, task_id: str) -> tuple[float, int, str]:
    """查询题目是否仍处于待核验短期冷却期；返回 (剩余秒数, 待核验数, 触发来源)。"""
    prob = str(problem or "").strip()
    tid = str(task_id or "").strip()
    if not tid:
        return 0.0, 0, ""
    now_mono = time.monotonic()
    with _PENDING_COOLDOWN_LOCK:
        for key in ((prob, tid), ("", tid)):
            hit = _PENDING_COOLDOWN_MAP.get(key)
            if hit is None:
                continue
            exp_mono, pv, src = hit
            rem = exp_mono - now_mono
            if rem <= 0.0:
                _PENDING_COOLDOWN_MAP.pop(key, None)
                continue
            return rem, pv, src
    return 0.0, 0, ""


def _parse_public_retry_after(raw: str | None) -> float:
    delay = 20.0
    if raw:
        s = str(raw).strip()
        try:
            delay = max(5.0, min(120.0, float(s)))
        except ValueError:
            try:
                dt = parsedate_to_datetime(s)
                delay = max(5.0, min(120.0, dt.timestamp() - time.time()))
            except Exception:
                delay = 20.0
    return delay


def fetch_public_task_live_status(
    problem: str,
    task_id: str,
    site: str,
    *,
    force: bool = False,
    timeout: float = 8.0,
) -> dict[str, Any] | None:
    """免鉴权、零子进程调用官网只读接口 GET {site}{prefix}/api/task?lemma={id}，
    获取实时 pending_verifications / proved / resolved / claims_closed / hard_flag（带 18s LRU 缓存与 429 冷却）。
    """
    prob = str(problem or "goldbach").strip() or "goldbach"
    tid = str(task_id or "").strip()
    base = str(site or DEFAULT_SITE).strip().rstrip("/")
    if not tid or not base:
        return None

    cache_key = (base, prob, tid)
    now_mono = time.monotonic()
    with _PUBLIC_TASK_STATUS_LOCK:
        if not force:
            hit = _PUBLIC_TASK_STATUS_CACHE.get(cache_key)
            if hit is not None and (now_mono - hit[0]) < PUBLIC_TASK_STATUS_CACHE_TTL_SECONDS:
                _PUBLIC_TASK_STATUS_CACHE.move_to_end(cache_key)
                return dict(hit[1])
        cd_until = _PUBLIC_TASK_API_COOLDOWN_UNTIL.get(base, 0.0)
        if cd_until > now_mono:
            return None

    prefix = "" if prob == "goldbach" else f"/problems/{quote(prob, safe='')}"
    url = f"{base}{prefix}/api/task?lemma={quote(tid, safe='')}"
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": f"Goldbach-Watch-Console/{APP_VERSION}",
            "Accept": "application/json",
            "Accept-Encoding": "gzip",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read()
            if str(resp.headers.get("Content-Encoding") or "").lower() == "gzip":
                raw = gzip.decompress(raw)
        data = json.loads(raw.decode("utf-8", "replace"))
    except urllib.error.HTTPError as exc:
        if exc.code == 429:
            ra = exc.headers.get("Retry-After") if exc.headers else None
            delay = _parse_public_retry_after(ra)
            with _PUBLIC_TASK_STATUS_LOCK:
                _PUBLIC_TASK_API_COOLDOWN_UNTIL[base] = max(
                    _PUBLIC_TASK_API_COOLDOWN_UNTIL.get(base, 0.0),
                    time.monotonic() + delay,
                )
        return None
    except Exception:
        return None

    if not isinstance(data, dict) or str(data.get("id") or "").strip() != tid:
        return None

    proved = bool(data.get("proved")) or bool(data.get("resolved"))
    claims_closed = bool(data.get("claims_closed"))
    status_str = "proved" if proved else ("closed" if claims_closed else "open")
    pv = _extract_pending_verifications(data)
    br_raw = data.get("battle_rating") if isinstance(data.get("battle_rating"), dict) else None
    try:
        _record_public_task_schema_keys(base, data)
    except Exception:
        pass
    parsed: dict[str, Any] = {
        "id": tid,
        "problem": prob,
        "proved": proved,
        "resolved": bool(data.get("resolved")),
        "claims_closed": claims_closed,
        "status": status_str,
        "pending_verifications": pv,
        "active_claims": _safe_int_val(data.get("active_claims")),
        "reported_users": _safe_int_val(data.get("reported_users")),
        "assignment": str(data.get("assignment") or "").strip().lower(),
        "points": _safe_int_val(data.get("points")),
        "hard_flag": data.get("hard_flag"),
        "has_hard_flag": _has_hard_flag(data),
        "readiness": str(data.get("readiness") or "").strip().lower(),
        "blocking_count": _safe_int_val(data.get("blocking_count")),
        "battle_rating": br_raw,
    }
    with _PUBLIC_TASK_STATUS_LOCK:
        _PUBLIC_TASK_STATUS_CACHE[cache_key] = (time.monotonic(), dict(parsed))
        _PUBLIC_TASK_STATUS_CACHE.move_to_end(cache_key)
        while len(_PUBLIC_TASK_STATUS_CACHE) > PUBLIC_TASK_STATUS_CACHE_MAX_ENTRIES:
            _PUBLIC_TASK_STATUS_CACHE.popitem(last=False)
    return parsed
_TIER_PROFILE_CACHE_LOCK = threading.RLock()
_TIER_PROFILE_CACHE: dict[str, Any] = default_tier_profile_dict()
_LAST_KNOWN_V3_SAMPLE_TASK_ID: str = ""


_SAFE_INT_RE = re.compile(r"-?\d+")


def _safe_int_val(val: Any) -> int | None:
    if isinstance(val, bool) or val is None:
        return None
    if isinstance(val, int):
        return val
    if isinstance(val, float):
        return int(round(val))
    if isinstance(val, str):
        s = val.strip()
        if s and _SAFE_INT_RE.fullmatch(s):
            return int(s)
    return None


def _safe_float_val(val: Any) -> float | None:
    if isinstance(val, bool) or val is None:
        return None
    if isinstance(val, (int, float)):
        return float(val)
    if isinstance(val, str):
        try:
            return float(val.strip())
        except ValueError:
            return None
    return None


def _read_local_contributor_pass_for_http(login: str = "") -> str:
    """只读读取本地 goldbach-proofs-cli 通行证用于只读 GET /api/v1/scoring-tiers，严禁写入日志或返回给前端。"""
    env_pass = os.environ.get("GOLDBACH_AUTH_PASS", "").strip()
    if env_pass:
        return env_pass
    store = goldbach_cli_auth_store_path()
    try:
        if not store.is_file():
            return ""
        entries = json.loads(store.read_text(encoding="utf-8"))
        if not isinstance(entries, dict):
            return ""
        now_i = int(time.time())
        clean_login = str(login or "").strip().lower()
        if clean_login:
            item = entries.get(clean_login)
            if isinstance(item, dict) and isinstance(item.get("contributor_pass"), str) and isinstance(item.get("expires_at"), int) and item["expires_at"] > now_i + 60:
                return item["contributor_pass"].strip()
        best_pass = ""
        best_upd = -1
        for item in entries.values():
            if not isinstance(item, dict):
                continue
            tok = item.get("contributor_pass")
            exp = item.get("expires_at")
            upd = item.get("updated_at", 0)
            if isinstance(tok, str) and tok and isinstance(exp, int) and exp > now_i + 60 and isinstance(upd, int) and upd >= best_upd:
                best_pass = tok.strip()
                best_upd = upd
        return best_pass
    except (OSError, ValueError):
        return ""


def fetch_platform_scoring_tiers(
    site: str = DEFAULT_SITE,
    *,
    login: str = "",
    force: bool = False,
    timeout: int = 10,
) -> dict[str, Any]:
    """优先从平台实时接口 GET /api/v1/scoring-tiers 拉取完整档位表（5 分钟缓存），失败时安全回退官方默认档位表。"""
    base_url = str(site or DEFAULT_SITE).strip().rstrip("/")
    now_mono = time.monotonic()
    if not force:
        with _SCORING_TIERS_CACHE_LOCK:
            hit = _SCORING_TIERS_CACHE.get(base_url)
            if hit is not None and (now_mono - hit[0]) < SCORING_TIERS_CACHE_TTL_SECONDS:
                return {**hit[1], "tiers": [dict(t) for t in hit[1].get("tiers") or []]}

    headers = {
        "Accept": "application/json",
        "Accept-Encoding": "gzip",
        "User-Agent": "goldbach-proofs-cli-v3/2.11.1",
    }
    auth_pass = _read_local_contributor_pass_for_http(login)
    if auth_pass:
        headers["X-Goldbach-Auth"] = auth_pass

    try:
        req = urllib.request.Request(f"{base_url}/api/v1/scoring-tiers", headers=headers)
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if resp.status == 200:
                raw_bytes = resp.read()
                if (resp.headers.get("Content-Encoding") or "").strip().lower() == "gzip":
                    raw_bytes = gzip.decompress(raw_bytes)
                data = json.loads(raw_bytes.decode("utf-8", errors="replace"))
                raw_tiers = data.get("tiers") if isinstance(data, dict) else None
                if isinstance(raw_tiers, list) and raw_tiers:
                    cfg = {
                        "source": "live_api",
                        "enabled": bool(data.get("enabled", True)),
                        "exempt_refute": bool(data.get("exempt_refute", False)),
                        "exempt_cut": bool(data.get("exempt_cut", True)),
                        "tiers": [dict(t) for t in raw_tiers if isinstance(t, dict)],
                    }
                    with _SCORING_TIERS_CACHE_LOCK:
                        now_c = time.monotonic()
                        if base_url not in _SCORING_TIERS_CACHE and len(_SCORING_TIERS_CACHE) >= _SCORING_TIERS_CACHE_MAX:
                            stale_keys = [k for k, (ts_k, _) in _SCORING_TIERS_CACHE.items() if (now_c - ts_k) >= SCORING_TIERS_CACHE_TTL_SECONDS]
                            for k in stale_keys:
                                _SCORING_TIERS_CACHE.pop(k, None)
                            while len(_SCORING_TIERS_CACHE) >= _SCORING_TIERS_CACHE_MAX:
                                oldest_k = min(_SCORING_TIERS_CACHE.items(), key=lambda kv: kv[1][0])[0]
                                _SCORING_TIERS_CACHE.pop(oldest_k, None)
                        _SCORING_TIERS_CACHE[base_url] = (now_c, cfg)
                    return {**cfg, "tiers": [dict(t) for t in cfg["tiers"]]}
    except Exception:
        pass

    return {
        "source": "fallback",
        "enabled": True,
        "exempt_refute": False,
        "exempt_cut": True,
        "tiers": [dict(t) for t in OFFICIAL_DEFAULT_SCORING_TIERS],
    }


_PUBLIC_TASK_SCHEMA_LOCK = threading.Lock()
_LAST_PUBLIC_TASK_SCHEMA_BY_SITE: dict[str, list[str]] = {}
_RULE_SENTINEL_TRACKED_TASK_FIELDS: tuple[str, ...] = (
    "id",
    "proved",
    "resolved",
    "claims_closed",
    "pending_verifications",
    "hard_flag",
    "readiness",
    "blocking_count",
    "battle_rating",
    "points",
    "refutation",
)


def _record_public_task_schema_keys(site: str, data: dict[str, Any]) -> None:
    """记录最近观测到的公开任务接口关键字段集合（零额外请求供规则哨兵比对）。"""
    if not isinstance(data, dict):
        return
    base = str(site or DEFAULT_SITE).strip().rstrip("/")
    observed = sorted(k for k in _RULE_SENTINEL_TRACKED_TASK_FIELDS if k in data)
    if observed:
        with _PUBLIC_TASK_SCHEMA_LOCK:
            _LAST_PUBLIC_TASK_SCHEMA_BY_SITE[base] = observed


def get_observed_public_task_schema_keys(site: str) -> list[str]:
    base = str(site or DEFAULT_SITE).strip().rstrip("/")
    with _PUBLIC_TASK_SCHEMA_LOCK:
        return list(_LAST_PUBLIC_TASK_SCHEMA_BY_SITE.get(base) or [])


def get_cached_scoring_tiers_enabled(site: str) -> bool | None:
    """返回缓存中平台 scoring-tiers 的实时 enabled 状态；仅在来自 live_api 且未过期时返回布尔值，否则返回 None。"""
    base_url = str(site or DEFAULT_SITE).strip().rstrip("/")
    now_mono = time.monotonic()
    with _SCORING_TIERS_CACHE_LOCK:
        hit = _SCORING_TIERS_CACHE.get(base_url)
        if hit is not None and (now_mono - hit[0]) < SCORING_TIERS_CACHE_TTL_SECONDS:
            cfg = hit[1]
            if isinstance(cfg, dict) and cfg.get("source") == "live_api":
                return bool(cfg.get("enabled", True))
    return None


def invalidate_v3_preview_cache() -> None:
    """平台计分规则变动时立即清空 v3 show 预览缓存，防止旧折算分数误伤可做题目。"""
    with _V3_PREVIEW_CACHE_LOCK:
        _V3_PREVIEW_CACHE.clear()


def _normalize_ranking_points(val: Any) -> int | float | None:
    """将官网全站榜积分规范化：整数值返回 int（如 4735.0 -> 4735），小数保留最多 2 位（如 4657.5）。"""
    f = _safe_float_val(val)
    if f is None:
        return None
    r = round(f)
    if abs(f - r) < 1e-6:
        return int(r)
    return round(f, 2)


def fetch_site_rankings_user_entry(
    site: str,
    login: str,
    *,
    approx_points: int | float | None = None,
    force: bool = False,
    timeout: int = 12,
) -> dict[str, Any] | None:
    """从官网公开全站贡献榜 GET /api/rankings?scope=site&mode=all_time 精确查询账号总分、题数与排名。

    采用「上次命中页优先 + 按分数降序二分定位 + 邻域扩展」策略，通常仅需 1~6 次轻量 HTTP 请求（<1s），
    失败或未上榜时返回 None，由调用方安全回退至 v3 接口口径。
    """
    clean_login = str(login or "").strip().lower().lstrip("@")
    if not clean_login:
        return None
    base_url = str(site or DEFAULT_SITE).strip().rstrip("/")
    cache_key = (base_url, clean_login)
    now_mono = time.monotonic()

    if not force:
        with _SITE_RANKINGS_USER_CACHE_LOCK:
            hit = _SITE_RANKINGS_USER_CACHE.get(cache_key)
            if hit is not None:
                hit_ts, hit_val = hit
                ttl = SITE_RANKINGS_NEG_TTL_SECONDS if hit_val is None else SITE_RANKINGS_CACHE_TTL_SECONDS
                if (now_mono - hit_ts) < ttl:
                    return dict(hit_val) if isinstance(hit_val, dict) else None

    with _SITE_RANKINGS_USER_CACHE_LOCK:
        hint_page = _SITE_RANKINGS_PAGE_HINTS.get(cache_key)

    page_size = 50
    req_headers = {
        "Accept": "application/json",
        "Accept-Encoding": "gzip",
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    }
    deadline = time.monotonic() + max(4.0, float(timeout))
    fetched_pages: dict[int, tuple[list[dict[str, Any]], int]] = {}

    def _fetch_page(page_idx: int) -> tuple[list[dict[str, Any]], int] | None:
        if page_idx < 0:
            return None
        if page_idx in fetched_pages:
            return fetched_pages[page_idx]
        rem = deadline - time.monotonic()
        if rem <= 0.5:
            return None
        off = page_idx * page_size
        url = f"{base_url}/api/rankings?scope=site&mode=all_time&offset={off}&limit={page_size}"
        try:
            rq = urllib.request.Request(url, headers=req_headers)
            with urllib.request.urlopen(rq, timeout=min(6.0, rem)) as resp:
                if resp.status != 200:
                    return None
                raw_bytes = resp.read()
                if (resp.headers.get("Content-Encoding") or "").strip().lower() == "gzip":
                    raw_bytes = gzip.decompress(raw_bytes)
                data = json.loads(raw_bytes.decode("utf-8", errors="replace"))
        except Exception:
            return None
        if not isinstance(data, dict):
            return None
        items = data.get("items")
        total = _safe_int_val(data.get("total"))
        if not isinstance(items, list):
            return None
        clean_items = [x for x in items if isinstance(x, dict)]
        tot_n = total if isinstance(total, int) and total >= 0 else (off + len(clean_items))
        fetched_pages[page_idx] = (clean_items, tot_n)
        return clean_items, tot_n

    def _find_in_page(page_idx: int, items: list[dict[str, Any]]) -> dict[str, Any] | None:
        for i, row in enumerate(items):
            handle = str(row.get("handle") or "").strip().lower()
            if handle == clean_login:
                pts = _normalize_ranking_points(row.get("points"))
                if pts is None:
                    return None
                entry = {
                    "handle": str(row.get("handle") or clean_login).strip(),
                    "user_points": pts,
                    "points_raw": _safe_float_val(row.get("points")),
                    "site_rank": page_idx * page_size + i + 1,
                    "site_accepted": _safe_int_val(row.get("accepted")),
                    "site_impact_points": _normalize_ranking_points(row.get("impact_points")),
                    "heartbeat_points": _normalize_ranking_points(row.get("heartbeat_points")),
                    "cuts": _safe_int_val(row.get("cuts")),
                    "source": "site_rankings",
                }
                with _SITE_RANKINGS_USER_CACHE_LOCK:
                    now_c = time.monotonic()
                    if cache_key not in _SITE_RANKINGS_USER_CACHE and len(_SITE_RANKINGS_USER_CACHE) >= _SITE_RANKINGS_CACHE_MAX:
                        stale_k = [
                            k for k, (ts_k, val_k) in _SITE_RANKINGS_USER_CACHE.items()
                            if (now_c - ts_k) >= (SITE_RANKINGS_NEG_TTL_SECONDS if val_k is None else SITE_RANKINGS_CACHE_TTL_SECONDS)
                        ]
                        for k in stale_k:
                            _SITE_RANKINGS_USER_CACHE.pop(k, None)
                            _SITE_RANKINGS_PAGE_HINTS.pop(k, None)
                        while len(_SITE_RANKINGS_USER_CACHE) >= _SITE_RANKINGS_CACHE_MAX:
                            oldest_k = min(_SITE_RANKINGS_USER_CACHE.items(), key=lambda kv: kv[1][0])[0]
                            _SITE_RANKINGS_USER_CACHE.pop(oldest_k, None)
                            _SITE_RANKINGS_PAGE_HINTS.pop(oldest_k, None)
                    _SITE_RANKINGS_USER_CACHE[cache_key] = (now_c, dict(entry))
                    if cache_key not in _SITE_RANKINGS_PAGE_HINTS and len(_SITE_RANKINGS_PAGE_HINTS) >= _SITE_RANKINGS_CACHE_MAX:
                        _SITE_RANKINGS_PAGE_HINTS.pop(next(iter(_SITE_RANKINGS_PAGE_HINTS)), None)
                    _SITE_RANKINGS_PAGE_HINTS[cache_key] = page_idx
                return entry
        return None

    total_count: int | None = None

    # 1) 若存在上次命中页提示，优先单次直查该页及其左右邻页（通常 1 次请求 ~0.13s 命中）
    if isinstance(hint_page, int) and hint_page >= 0:
        for cand_p in (hint_page, hint_page - 1, hint_page + 1):
            if cand_p < 0:
                continue
            pg = _fetch_page(cand_p)
            if pg is None:
                break
            items_c, tot_c = pg
            total_count = tot_c
            if found := _find_in_page(cand_p, items_c):
                return found

    # 2) 拉取第 0 页确认总人数并检查前列
    pg0 = _fetch_page(0)
    if pg0 is None:
        return None
    items0, tot0 = pg0
    total_count = tot0
    if found := _find_in_page(0, items0):
        return found

    total_pages = max(1, (total_count + page_size - 1) // page_size)
    if total_pages <= 1:
        return None

    # 3) 若具备 v3 分数作为锚点，按全站榜降序二分查找锁定所在页并向两侧扩展
    anchor = _safe_float_val(approx_points)
    if anchor is not None and anchor >= 0:
        lo, hi = 1, total_pages - 1
        target_page = 1
        while lo <= hi and (deadline - time.monotonic()) > 1.0:
            mid = (lo + hi) // 2
            pg_m = _fetch_page(mid)
            if pg_m is None:
                break
            items_m, _ = pg_m
            if not items_m:
                hi = mid - 1
                continue
            if found := _find_in_page(mid, items_m):
                return found
            first_p = _safe_float_val(items_m[0].get("points"))
            last_p = _safe_float_val(items_m[-1].get("points"))
            target_page = mid
            if first_p is not None and anchor > first_p:
                hi = mid - 1
            elif last_p is not None and anchor < last_p:
                lo = mid + 1
            else:
                break

        # 围绕锚点页向左右交替扩查（覆盖官网全站榜与 v3 内部计分分差导致的跨页偏移）
        max_radius = min(14, total_pages)
        for delta in range(1, max_radius + 1):
            for cand_p in (target_page - delta, target_page + delta):
                if cand_p < 1 or cand_p >= total_pages or cand_p in fetched_pages:
                    continue
                if (deadline - time.monotonic()) <= 0.8:
                    return None
                pg_c = _fetch_page(cand_p)
                if pg_c is None:
                    continue
                if found := _find_in_page(cand_p, pg_c[0]):
                    return found
        with _SITE_RANKINGS_USER_CACHE_LOCK:
            if len(_SITE_RANKINGS_USER_CACHE) < _SITE_RANKINGS_CACHE_MAX or cache_key in _SITE_RANKINGS_USER_CACHE:
                _SITE_RANKINGS_USER_CACHE[cache_key] = (time.monotonic(), None)
        return None

    # 4) 无锚点兜底：顺序扫描前若干页（限超时内）
    for p_idx in range(1, min(total_pages, 20)):
        if (deadline - time.monotonic()) <= 0.8:
            break
        pg_i = _fetch_page(p_idx)
        if pg_i is None:
            break
        if found := _find_in_page(p_idx, pg_i[0]):
            return found
    with _SITE_RANKINGS_USER_CACHE_LOCK:
        if len(_SITE_RANKINGS_USER_CACHE) < _SITE_RANKINGS_CACHE_MAX or cache_key in _SITE_RANKINGS_USER_CACHE:
            _SITE_RANKINGS_USER_CACHE[cache_key] = (time.monotonic(), None)
    return None


def _extract_tier_code(label: str, idx: int) -> str:
    m = re.match(r"^\s*([A-Za-z]\d+)\b", str(label or ""))
    return m.group(1).upper() if m else f"L{idx + 1}"


def build_tier_progression(
    user_points: int | float | None,
    raw_tiers: list[dict[str, Any]] | tuple[dict[str, Any], ...] | None = None,
    *,
    current_tier_name: str = "",
    current_full_threshold: int | None = None,
    current_multiplier: float | None = None,
    current_zero_below: int | None = None,
) -> dict[str, Any]:
    """基于官方档位表计算全档位区间、当前档位高亮、下一档位升级目标与档内进度百分比。"""
    src_tiers = [dict(t) for t in (raw_tiers or OFFICIAL_DEFAULT_SCORING_TIERS) if isinstance(t, dict)]
    if not src_tiers:
        src_tiers = [dict(t) for t in OFFICIAL_DEFAULT_SCORING_TIERS]
    src_tiers.sort(key=lambda t: _safe_int_val(t.get("min_user_points") if "min_user_points" in t else t.get("min_points")) or 0)

    tiers_out: list[dict[str, Any]] = []
    for idx, t in enumerate(src_tiers):
        label = str(t.get("name") or t.get("label") or f"L{idx + 1}").strip()
        min_pts = _safe_int_val(t.get("min_user_points") if "min_user_points" in t else t.get("min_points")) or 0
        next_min = (
            _safe_int_val(src_tiers[idx + 1].get("min_user_points") if "min_user_points" in src_tiers[idx + 1] else src_tiers[idx + 1].get("min_points"))
            if idx + 1 < len(src_tiers)
            else None
        )
        max_pts = (next_min - 1) if isinstance(next_min, int) and next_min > min_pts else None
        full_th = _safe_int_val(t.get("min_full_task_points") if "min_full_task_points" in t else t.get("full_credit_threshold")) or 0
        mult = _safe_float_val(t.get("multiplier"))
        zero_below = _safe_int_val(t.get("zero_below_task_points")) or 0
        tiers_out.append({
            "code": _extract_tier_code(label, idx),
            "label": label,
            "min_points": min_pts,
            "max_points": max_pts,
            "full_credit_threshold": full_th,
            "multiplier": round(mult, 4) if mult is not None else None,
            "zero_below_task_points": zero_below,
            "is_current": False,
        })

    cur_idx: int | None = None
    has_num_points = isinstance(user_points, (int, float)) and not isinstance(user_points, bool)
    if has_num_points:
        for idx, t in enumerate(tiers_out):
            if user_points >= t["min_points"]:
                cur_idx = idx
    elif current_tier_name:
        target_low = current_tier_name.strip().lower()
        for idx, t in enumerate(tiers_out):
            if t["label"].lower() == target_low or t["code"].lower() == target_low:
                cur_idx = idx
                break

    if cur_idx is None and tiers_out:
        cur_idx = 0

    next_tier: dict[str, Any] | None = None
    progress_pct = 0.0
    cur_tier: dict[str, Any] | None = None
    if cur_idx is not None and 0 <= cur_idx < len(tiers_out):
        cur_tier = tiers_out[cur_idx]
        cur_tier["is_current"] = True
        # 若平台 scoring_preview 返回了更实时的生效参数，以平台实时值为准
        if isinstance(current_full_threshold, int):
            cur_tier["full_credit_threshold"] = current_full_threshold
        if isinstance(current_zero_below, int):
            cur_tier["zero_below_task_points"] = current_zero_below
        if isinstance(current_multiplier, float) and 0.0 < current_multiplier < 1.0:
            cur_tier["multiplier"] = round(current_multiplier, 4)

        if cur_idx + 1 < len(tiers_out):
            nt = tiers_out[cur_idx + 1]
            pts_val = float(user_points) if has_num_points else float(cur_tier["min_points"])
            raw_needed = max(0.0, float(nt["min_points"]) - pts_val)
            needed = int(round(raw_needed)) if abs(raw_needed - round(raw_needed)) < 1e-6 else round(raw_needed, 2)
            span = max(1.0, float(nt["min_points"] - cur_tier["min_points"]))
            progress_pct = round(min(100.0, max(0.0, (pts_val - cur_tier["min_points"]) / span * 100.0)), 1)
            next_tier = {
                "code": nt["code"],
                "label": nt["label"],
                "min_points": nt["min_points"],
                "points_needed": needed,
            }
        else:
            progress_pct = 100.0

    return {
        "tiers": tiers_out,
        "current_tier": cur_tier,
        "next_tier": next_tier,
        "progress_pct": progress_pct,
    }


def _enrich_tier_profile_with_progression(
    profile: dict[str, Any],
    *,
    tiers_cfg: dict[str, Any] | None = None,
) -> dict[str, Any]:
    out = dict(profile)
    u_pts = _normalize_ranking_points(out.get("user_points"))
    u_tier = str(out.get("user_tier") or "").strip()
    if u_pts is None and not u_tier:
        return out
    out["user_points"] = u_pts
    t_cfg = tiers_cfg if isinstance(tiers_cfg, dict) else None
    raw_tiers = t_cfg.get("tiers") if isinstance(t_cfg, dict) else (out.get("_raw_tiers") or OFFICIAL_DEFAULT_SCORING_TIERS)
    prog = build_tier_progression(
        u_pts,
        raw_tiers,
        current_tier_name=u_tier,
        current_full_threshold=_safe_int_val(out.get("full_credit_threshold")),
        current_multiplier=_safe_float_val(out.get("low_score_multiplier")),
        current_zero_below=_safe_int_val(out.get("zero_below_threshold")),
    )
    cur_t = prog.get("current_tier")
    out["tiers"] = prog["tiers"]
    out["next_tier"] = prog["next_tier"]
    out["progress_pct"] = prog["progress_pct"]
    if isinstance(cur_t, dict):
        if not out.get("user_tier"):
            out["user_tier"] = cur_t["label"]
        if out.get("tier_min_user_points") is None:
            out["tier_min_user_points"] = cur_t["min_points"]
        if out.get("full_credit_threshold") is None:
            out["full_credit_threshold"] = cur_t["full_credit_threshold"]
        if out.get("zero_below_threshold") is None:
            out["zero_below_threshold"] = cur_t["zero_below_task_points"]
        if out.get("low_score_multiplier") is None:
            out["low_score_multiplier"] = cur_t["multiplier"]
    if isinstance(t_cfg, dict):
        out["tiers_source"] = str(t_cfg.get("source") or "")
        out["exempt_refute"] = t_cfg.get("exempt_refute")
        out["exempt_cut"] = t_cfg.get("exempt_cut")
    elif not out.get("tiers_source"):
        out["tiers_source"] = "fallback"
    out.pop("_raw_tiers", None)
    return out


def _copy_tier_profile_dict(src: dict[str, Any]) -> dict[str, Any]:
    snap = dict(src)
    snap["tiers"] = [dict(t) for t in (src.get("tiers") or [])]
    if isinstance(src.get("next_tier"), dict):
        snap["next_tier"] = dict(src["next_tier"])
    return snap


def get_cached_user_tier_profile() -> dict[str, Any]:
    with _TIER_PROFILE_CACHE_LOCK:
        return _copy_tier_profile_dict(_TIER_PROFILE_CACHE)


def reset_cached_user_tier_profile() -> None:
    global _TIER_PROFILE_CACHE
    with _TIER_PROFILE_CACHE_LOCK:
        _TIER_PROFILE_CACHE = default_tier_profile_dict()


def _update_cached_user_tier_profile(
    preview: dict[str, Any],
    *,
    source: str = "v3_show",
    tiers_cfg: dict[str, Any] | None = None,
) -> dict[str, Any] | None:
    """更新全局个人总分与全档位进度缓存；已对齐官网全站贡献榜口径时防止被 v3_show 内部计分覆写回退。"""
    global _LAST_KNOWN_V3_SAMPLE_TASK_ID
    tid = str(preview.get("id") or "").strip()
    if tid:
        _LAST_KNOWN_V3_SAMPLE_TASK_ID = tid
    u_pts = _normalize_ranking_points(preview.get("user_points"))
    u_tier = str(preview.get("user_tier") or "").strip()
    if u_pts is None and not u_tier:
        return None
    with _TIER_PROFILE_CACHE_LOCK:
        cur = dict(_TIER_PROFILE_CACHE)
        cur["available"] = True
        if source == "site_rankings":
            if u_pts is not None:
                cur["user_points"] = u_pts
            if (sr := _safe_int_val(preview.get("site_rank"))) is not None:
                cur["site_rank"] = sr
            if (sa := _safe_int_val(preview.get("site_accepted"))) is not None:
                cur["site_accepted"] = sa
            if (si := _normalize_ranking_points(preview.get("site_impact_points"))) is not None:
                cur["site_impact_points"] = si
            if (v3p := _normalize_ranking_points(preview.get("v3_user_points"))) is not None:
                cur["v3_user_points"] = v3p
            cur["source"] = "site_rankings"
        else:
            # 若当前已对齐官网全站贡献榜，且本次仅为 v3_show 顺带回调，保留官网全站榜总分避免跳回 v3 差值
            keep_site_points = (
                cur.get("source") == "site_rankings"
                and cur.get("user_points") is not None
                and source == "v3_show"
            )
            if u_pts is not None:
                cur["v3_user_points"] = u_pts
                if not keep_site_points:
                    cur["user_points"] = u_pts
            if not keep_site_points:
                cur["source"] = source
        if u_pts is not None:
            # 跨档位升档/降档时清空旧档位参数，防止旧缓存参数覆写新档位表
            prev_min_pts = _safe_int_val(cur.get("tier_min_user_points"))
            new_prog_check = build_tier_progression(u_pts, tiers_cfg.get("tiers") if isinstance(tiers_cfg, dict) else None)
            new_cur_t = new_prog_check.get("current_tier")
            if isinstance(new_cur_t, dict) and prev_min_pts is not None and new_cur_t.get("min_points") != prev_min_pts:
                cur["user_tier"] = ""
                cur["tier_min_user_points"] = None
                cur["full_credit_threshold"] = None
                cur["zero_below_threshold"] = None
                cur["low_score_multiplier"] = None
        if u_tier:
            cur["user_tier"] = u_tier
        if (tmin := _safe_int_val(preview.get("tier_min_user_points"))) is not None:
            cur["tier_min_user_points"] = tmin
        if (fth := _safe_int_val(preview.get("full_credit_threshold"))) is not None:
            cur["full_credit_threshold"] = fth
        if (zth := _safe_int_val(preview.get("zero_below_threshold"))) is not None:
            cur["zero_below_threshold"] = zth
        mult = _safe_float_val(preview.get("multiplier"))
        # 仅当单题倍率严格大于 0（排除 L3/L4 归零区单题 multiplier=0.0 污染档位全局折算率）时写入
        if preview.get("reduced") and mult is not None and 0.0 < mult < 1.0:
            cur["low_score_multiplier"] = round(mult, 4)
        cur["updated_at"] = now_str()
        enriched = _enrich_tier_profile_with_progression(cur, tiers_cfg=tiers_cfg)
        _TIER_PROFILE_CACHE.clear()
        _TIER_PROFILE_CACHE.update(enriched)
        return _copy_tier_profile_dict(_TIER_PROFILE_CACHE)


_INACTIVE_HARD_FLAG_STATUSES = frozenset({"revoked", "rejected", "dismissed", "removed", "cleared", "inactive"})


def _has_hard_flag(*objs: Any) -> bool:
    """统一判定任务在任意元数据来源（tasks / v3 show / prepare）中是否带有有效 hard_flag 标记。"""
    for obj in objs:
        if not isinstance(obj, dict):
            continue
        if obj.get("has_hard_flag") is True:
            return True
        hf = obj.get("hard_flag")
        if hf is None or hf is False:
            continue
        if hf is True:
            return True
        if isinstance(hf, dict):
            if not hf:
                continue
            st = str(hf.get("status") or hf.get("review_status") or "").strip().lower()
            if st in _INACTIVE_HARD_FLAG_STATUSES:
                continue
            if hf.get("revoked") is True or hf.get("active") is False:
                continue
            return True
        if isinstance(hf, str):
            low = hf.strip().lower()
            if low and low not in ("false", "0", "none", "null", "no"):
                return True
        elif isinstance(hf, (int, float)) and hf > 0:
            return True
    return False


def _format_hard_flag_reason(*objs: Any) -> str:
    """提取 hard_flag 的简短说明供日志展示。"""
    for obj in objs:
        if not isinstance(obj, dict):
            continue
        hf = obj.get("hard_flag")
        if isinstance(hf, dict):
            short = str(hf.get("reason_short") or hf.get("reason") or "").strip()
            if short:
                return short[:80]
        elif isinstance(hf, str) and hf.strip() and hf.strip().lower() not in ("true", "1", "yes"):
            return hf.strip()[:80]
    return ""


def parse_v3_task_preview(raw_data: Any, *, tiers_enabled: bool | None = None) -> dict[str, Any] | None:
    """解析 `goldbach_cli.py v3 show <task_id>` 返回的 JSON，统一提取原分、预期实得分、倍率、档位、总分、待核验份数与 hard_flag。
    当平台实时 `scoring-tiers.enabled` 为 False 时，动态校准为全额得分（multiplier=1.0, reduced=False），避免旧折算字段误伤可做题目。
    """
    if not isinstance(raw_data, dict):
        return None
    obj = raw_data.get("task") if isinstance(raw_data.get("task"), dict) else raw_data
    if not isinstance(obj, dict):
        return None
    sp = obj.get("scoring_preview") if isinstance(obj.get("scoring_preview"), dict) else {}

    points = _safe_int_val(obj.get("points"))
    points_base = _safe_int_val(obj.get("points_base"))
    raw_points = _safe_int_val(sp.get("task_raw_points"))
    if raw_points is None:
        raw_points = points if points is not None else points_base
    expected_points = _safe_int_val(sp.get("expected_points"))
    if expected_points is None and not sp:
        expected_points = None
    elif expected_points is None:
        expected_points = raw_points

    multiplier = _safe_float_val(sp.get("multiplier"))
    if multiplier is None and expected_points is not None and raw_points is not None and raw_points > 0:
        multiplier = round(expected_points / raw_points, 4)

    reduced = bool(sp.get("reduced")) if "reduced" in sp else (
        expected_points is not None and raw_points is not None and expected_points < raw_points
    )
    if tiers_enabled is False and raw_points is not None:
        expected_points = raw_points
        multiplier = 1.0
        reduced = False

    pv = _extract_pending_verifications(obj, raw_data if raw_data is not obj else None)
    if pv is None:
        for alt_key in ("pending_submissions", "active_submissions"):
            val = _safe_int_val(obj.get(alt_key))
            if val is not None:
                pv = val
                break

    raw_hard_flag = obj.get("hard_flag") if "hard_flag" in obj else raw_data.get("hard_flag")
    raw_battle_rating = obj.get("battle_rating") if isinstance(obj.get("battle_rating"), dict) else (
        raw_data.get("battle_rating") if isinstance(raw_data.get("battle_rating"), dict) else None
    )
    out = {
        "id": str(obj.get("id") or "").strip(),
        "desk": str(obj.get("desk") or obj.get("problem") or "").strip(),
        "status": str(obj.get("status") or "").strip().lower(),
        "readiness": str(obj.get("readiness") or "").strip().lower(),
        "proved": bool(obj.get("proved")) or str(obj.get("status") or "").strip().lower() in ("proved", "resolved"),
        "hard_flag": raw_hard_flag,
        "has_hard_flag": _has_hard_flag(obj, raw_data),
        "challenge_only": bool(obj.get("challenge_only") or raw_data.get("challenge_only")),
        "battle_rating": raw_battle_rating,
        "points": points,
        "points_base": points_base,
        "raw_points": raw_points,
        "expected_points": expected_points,
        "multiplier": multiplier,
        "reduced": reduced,
        "user_points": _safe_int_val(sp.get("user_points")),
        "user_tier": str(sp.get("user_tier") or sp.get("tier") or "").strip(),
        "tier_min_user_points": _safe_int_val(sp.get("tier_min_user_points")),
        "full_credit_threshold": _safe_int_val(sp.get("tier_min_full_task_points") if "tier_min_full_task_points" in sp else sp.get("full_credit_threshold")),
        "zero_below_threshold": _safe_int_val(sp.get("tier_zero_below_task_points")),
        "scoring_reason": str(sp.get("reason") or "").strip(),
        "scoring_warning": str(sp.get("warning") or "").strip(),
        "pending_verifications": pv,
        "scoring_preview": dict(sp) if sp else {},
    }
    _update_cached_user_tier_profile(out, source="v3_show")
    return out


def fetch_v3_task_preview(
    task_id: str,
    site: str,
    *,
    force: bool = False,
    timeout: int = 15,
) -> dict[str, Any] | None:
    """只读无黑框调用 `goldbach_cli.py v3 show <task_id>`（带 18 秒短时缓存）；非 v3 或接口异常时优雅降级返回 None。"""
    tid = str(task_id or "").strip()
    if not tid:
        return None
    cache_key = (site.rstrip("/"), tid)
    now_mono = time.monotonic()
    if not force:
        with _V3_PREVIEW_CACHE_LOCK:
            hit = _V3_PREVIEW_CACHE.get(cache_key)
            if hit is not None and (now_mono - hit[0]) < V3_PREVIEW_CACHE_TTL_SECONDS:
                return dict(hit[1])
    try:
        data = run_goldbach_cli(["v3", "show", tid], site=site, timeout=timeout, cwd=WORK_DIR)
    except Exception:
        return None
    tiers_enabled = get_cached_scoring_tiers_enabled(site)
    parsed = parse_v3_task_preview(data, tiers_enabled=tiers_enabled)
    if parsed is None:
        return None
    # 若本地尚无实时 scoring-tiers 缓存且 v3 show 返回了折算/低分预览，实时核验一次 scoring-tiers 避免旧规则误伤
    if tiers_enabled is None and parsed.get("reduced"):
        t_cfg = fetch_platform_scoring_tiers(site, timeout=6)
        if t_cfg.get("source") == "live_api" and t_cfg.get("enabled") is False:
            parsed = parse_v3_task_preview(data, tiers_enabled=False) or parsed
    with _V3_PREVIEW_CACHE_LOCK:
        if cache_key not in _V3_PREVIEW_CACHE and len(_V3_PREVIEW_CACHE) >= 256:
            oldest_k = min(_V3_PREVIEW_CACHE.items(), key=lambda kv: kv[1][0])[0]
            _V3_PREVIEW_CACHE.pop(oldest_k, None)
        _V3_PREVIEW_CACHE[cache_key] = (time.monotonic(), dict(parsed))
    return parsed


def evaluate_expected_points_gate(
    expected_points: int | float | None,
    raw_points: int | float | None = None,
    multiplier: float | None = None,
    *,
    allow_zero_expected_points: bool = False,
    min_expected_points: int = 0,
) -> tuple[bool, str]:
    """根据预期实得分判定是否放行：
    - 若 min_expected_points > 0 且 expected_points < min_expected_points：统一按最低门槛拦截（消除 0 分放行/低分拦截倒挂）；
    - 若 expected_points <= 0：allow_zero_expected_points=True 放行（当 min_expected_points == 0），否则自动跳过；
    - 无 v3 scoring_preview（expected_points is None）：优雅降级放行。
    """
    if expected_points is None:
        return True, ""
    mult_str = f"{multiplier:g}" if isinstance(multiplier, (int, float)) else ""
    if isinstance(raw_points, (int, float)) and mult_str and (expected_points != raw_points or multiplier != 1.0):
        calc_desc = f"原分 {raw_points} × {mult_str}"
    elif isinstance(raw_points, (int, float)):
        calc_desc = f"原分 {raw_points}"
    else:
        calc_desc = f"实得 {expected_points}"

    if isinstance(min_expected_points, int) and min_expected_points > 0 and expected_points < min_expected_points:
        return False, f"预期实得 {expected_points} 分（{calc_desc}）< 最低门槛 {min_expected_points} 分，已跳过"
    if expected_points <= 0:
        if allow_zero_expected_points:
            return True, ""
        return False, f"预期实得 0 分（{calc_desc}），已按配置跳过"
    return True, ""


def fetch_user_tier_profile(
    site: str,
    login: str = "",
    *,
    sample_task_id: str | None = None,
    force: bool = False,
    timeout: int = 15,
) -> dict[str, Any]:
    """获取当前登录账号的全研究台个人总分、实时全档位表与升级进度。

    总分优先对齐官网全站贡献榜（GET /api/rankings?scope=site&mode=all_time），确保与官网页面一分不差；
    同时读取 GET /api/v1/scoring-tiers 与 v3 show 获取实时档位门槛与倍率；若官网全站榜暂不可用则自动回退 v3 口径。
    """
    tiers_cfg = fetch_platform_scoring_tiers(site, login=login, force=force, timeout=min(timeout, 12))
    tid = str(sample_task_id or _LAST_KNOWN_V3_SAMPLE_TASK_ID or "").strip()
    if not tid:
        try:
            t_data = run_goldbach_cli(
                ["tasks", "--problem", "goldbach", "--compact", "--limit", "1"],
                site=site,
                timeout=timeout,
                cwd=WORK_DIR,
            )
            tasks = t_data.get("tasks") if isinstance(t_data, dict) else None
            if isinstance(tasks, list) and tasks and isinstance(tasks[0], dict):
                tid = str(tasks[0].get("id") or "").strip()
        except Exception:
            tid = ""

    v3_prev: dict[str, Any] | None = None
    if tid:
        prev = fetch_v3_task_preview(tid, site, force=force, timeout=timeout)
        if prev is not None and (prev.get("user_points") is not None or prev.get("user_tier")):
            v3_prev = prev
            _update_cached_user_tier_profile(prev, source="v3_show", tiers_cfg=tiers_cfg)

    clean_login = str(login or "").strip().lower().lstrip("@")
    if clean_login:
        approx_pts = v3_prev.get("user_points") if isinstance(v3_prev, dict) else None
        site_entry = fetch_site_rankings_user_entry(
            site,
            clean_login,
            approx_points=approx_pts,
            force=force,
            timeout=min(timeout, 12),
        )
        if site_entry is not None and site_entry.get("user_points") is not None:
            merged_site = dict(site_entry)
            if isinstance(v3_prev, dict):
                for k in ("user_tier", "tier_min_user_points", "full_credit_threshold", "zero_below_threshold", "multiplier", "reduced"):
                    if v3_prev.get(k) is not None and k not in merged_site:
                        merged_site[k] = v3_prev[k]
                if v3_prev.get("user_points") is not None:
                    merged_site["v3_user_points"] = v3_prev.get("user_points")
            _update_cached_user_tier_profile(merged_site, source="site_rankings", tiers_cfg=tiers_cfg)
            return get_cached_user_tier_profile()

    if v3_prev is not None:
        return get_cached_user_tier_profile()

    # 兜底：若官网全站榜与开放题样本均未命中，尝试从 v3 rankings 匹配当前 login 获取全研究台总分
    if clean_login:
        try:
            r_data = run_goldbach_cli(["v3", "rankings", "--limit", "200"], site=site, timeout=timeout, cwd=WORK_DIR)
            rows = r_data.get("rankings") if isinstance(r_data, dict) else None
            if isinstance(rows, list):
                for row in rows:
                    if isinstance(row, dict) and str(row.get("handle") or "").strip().lower() == clean_login:
                        pts = _normalize_ranking_points(row.get("points"))
                        if pts is not None:
                            _update_cached_user_tier_profile({"user_points": pts}, source="v3_rankings", tiers_cfg=tiers_cfg)
                            return get_cached_user_tier_profile()
        except Exception:
            pass
    cur = get_cached_user_tier_profile()
    if cur.get("available"):
        enriched = _enrich_tier_profile_with_progression(cur, tiers_cfg=tiers_cfg)
        with _TIER_PROFILE_CACHE_LOCK:
            _TIER_PROFILE_CACHE.clear()
            _TIER_PROFILE_CACHE.update(enriched)
        return get_cached_user_tier_profile()
    return cur


def default_github_login_flow_dict() -> dict[str, Any]:
    return {
        "active": False,
        "mode": "gh",  # gh | cli
        "phase": "idle",  # idle | starting | awaiting_code | waiting_approval | syncing | success | cancelled | error
        "user_code": "",
        "verification_uri": "",
        "target_login": "",
        "message": "",
        "started_at": "",
    }


def fetch_github_account_status(
    *,
    gh_bin: str | None = None,
    auth_store_path: Path | None = None,
    timeout: int = 12,
) -> dict[str, Any]:
    """无黑框查询当前 GitHub CLI 登录状态、头像昵称、可切换账号列表与做题程序通行证同步状态（严禁含 Token）。"""
    exe = gh_bin or find_gh_executable()
    state = default_github_state_dict()
    state["gh_available"] = bool(exe)
    state["updated_at"] = now_str()
    if not exe:
        state["error"] = "未检测到 GitHub CLI (`gh`)，请先安装 `gh`。"
        return state

    try:
        proc = _run_cmd([exe, "auth", "status", "--json", "hosts"], timeout=timeout)
    except Exception as exc:
        state["error"] = sanitize_github_text(f"查询 gh 登录状态失败: {exc}")[:200]
        return state

    raw_out = (proc.stdout or "").strip()
    active_login, accounts = parse_gh_auth_hosts_json(raw_out) if raw_out.startswith("{") else ("", [])
    state["accounts"] = accounts
    if not active_login:
        state["logged_in"] = False
        if proc.returncode != 0 and not accounts:
            err_txt = sanitize_github_text((proc.stderr or proc.stdout or "").strip())
            if err_txt and "not logged into any" not in err_txt.lower():
                state["error"] = err_txt[:200]
        return state

    state["logged_in"] = True
    state["login"] = active_login
    state["name"] = active_login
    state["avatar_url"] = default_github_avatar_url(active_login)

    # 通过 gh api user 获取真实头像、昵称、数字 ID 与公开邮箱（失败时优雅保留兜底值）
    try:
        api_proc = _run_cmd(
            [exe, "api", "user", "--jq", "{login:.login, name:.name, avatar_url:.avatar_url, id:.id, email:.email}"],
            timeout=timeout,
        )
        if api_proc.returncode == 0 and (api_proc.stdout or "").strip().startswith("{"):
            profile = json.loads(api_proc.stdout)
            if isinstance(profile, dict):
                api_login = str(profile.get("login") or active_login).strip()
                if api_login:
                    state["login"] = api_login
                api_name = str(profile.get("name") or "").strip()
                state["name"] = api_name or state["login"]
                api_avatar = str(profile.get("avatar_url") or "").strip()
                state["avatar_url"] = api_avatar or default_github_avatar_url(state["login"])
                if isinstance(profile.get("id"), int) and profile["id"] > 0:
                    state["github_id"] = int(profile["id"])
                api_email = str(profile.get("email") or "").strip()
                if api_email:
                    state["email"] = api_email
                # 更新对应账号在 accounts 列表中的真实头像地址
                for acc in state["accounts"]:
                    if str(acc.get("login") or "").lower() == state["login"].lower():
                        acc["avatar_url"] = state["avatar_url"]
    except Exception:
        pass

    cli_pass_info = check_cli_contributor_pass_status(state["login"], auth_store_path=auth_store_path)
    state["cli_synced"] = bool(cli_pass_info["synced"])
    state["cli_pass_expires_at"] = cli_pass_info["expires_at"]
    return state


def sync_github_account_to_worker(
    account_info: dict[str, Any] | None = None,
    *,
    work_dir: Path = WORK_DIR,
    worktrees_dir: Path = WORKTREES_DIR,
    auth_store_path: Path | None = None,
    gh_bin: str | None = None,
    active_slot_dirs: set[Path] | None = None,
) -> dict[str, Any]:
    """全链路同步当前 GitHub 账号至做题程序：gh setup-git -> auth-v1.json 置顶激活 -> 主仓及空闲槽位 Git 署名。"""
    exe = gh_bin or find_gh_executable()
    info = dict(account_info) if isinstance(account_info, dict) else fetch_github_account_status(
        gh_bin=exe, auth_store_path=auth_store_path
    )
    login = str(info.get("login") or "").strip()
    if not info.get("logged_in") or not login:
        return {
            "ok": False,
            "error": "当前未登录 GitHub 账号，无法同步。",
            "account": info,
            "steps": [],
            "cli_synced": False,
            "needs_cli_auth": False,
        }

    steps: list[str] = []
    warnings: list[str] = []

    # 1. 刷新 gh auth setup-git 凭证助手
    if exe:
        try:
            r_setup = _run_cmd([exe, "auth", "setup-git", "-h", "github.com"], timeout=15)
            if r_setup.returncode == 0:
                steps.append("gh_setup_git")
            else:
                warnings.append(sanitize_github_text(f"gh auth setup-git 返回 {r_setup.returncode}")[:120])
        except Exception as exc:
            warnings.append(sanitize_github_text(f"gh auth setup-git 异常: {exc}")[:120])

    # 2. 同步刷新 goldbach-proofs-cli 通行证缓存（auth-v1.json）
    cli_synced = touch_cli_contributor_pass_active(login, auth_store_path=auth_store_path)
    if cli_synced:
        steps.append("cli_contributor_pass")
    cli_pass_info = check_cli_contributor_pass_status(login, auth_store_path=auth_store_path)
    info["cli_synced"] = bool(cli_synced or cli_pass_info["synced"])
    info["cli_pass_expires_at"] = cli_pass_info["expires_at"]

    # 3. 构造标准 Git commit 署名（优先公开邮箱，否则 {id}+{login}@users.noreply.github.com）
    git_name = str(info.get("name") or login).strip() or login
    pub_email = str(info.get("email") or "").strip()
    gh_id = info.get("github_id")
    if pub_email:
        git_email = pub_email
    elif isinstance(gh_id, int) and gh_id > 0:
        git_email = f"{gh_id}+{login}@users.noreply.github.com"
    else:
        git_email = f"{login}@users.noreply.github.com"

    info["git_user_name"] = git_name
    info["git_user_email"] = git_email

    # 4. 更新主仓库本地 Git user.name / user.email（所有共享配置的 worktree 自动继承）
    def _apply_git_identity(repo_path: Path, *, worktree_scope: bool = False) -> bool:
        scope_flag = "--worktree" if worktree_scope else "--local"
        try:
            r1 = _run_cmd(["git", "config", scope_flag, "user.name", git_name], cwd=repo_path, timeout=10)
            r2 = _run_cmd(["git", "config", scope_flag, "user.email", git_email], cwd=repo_path, timeout=10)
            return r1.returncode == 0 and r2.returncode == 0
        except Exception:
            return False

    if work_dir.is_dir() and (work_dir / ".git").exists():
        if _apply_git_identity(work_dir, worktree_scope=False):
            steps.append("main_git_config")
        else:
            warnings.append("主仓库 git user.name/user.email 写入失败")

    # 5. 检查各空闲 slot-* worktree：若配置了独立 config.worktree，则一并同步；绝不触碰活跃槽位
    busy_norm: set[str] = set()
    for p in (active_slot_dirs or set()):
        try:
            busy_norm.add(os.path.normcase(str(Path(p).resolve())))
        except OSError:
            busy_norm.add(os.path.normcase(str(p)))

    synced_slots: list[str] = []
    if worktrees_dir.is_dir():
        for child in sorted(worktrees_dir.iterdir()):
            if not child.is_dir() or not child.name.startswith("slot-"):
                continue
            try:
                child_norm = os.path.normcase(str(child.resolve()))
            except OSError:
                child_norm = os.path.normcase(str(child))
            if child_norm in busy_norm:
                continue
            # 检查该 worktree 是否有独立 config.worktree（用 resolve_git_dir 兼容编号 worktree）
            wt_git_dir = resolve_git_dir(child)
            if wt_git_dir is not None and (wt_git_dir / "config.worktree").is_file():
                if _apply_git_identity(child, worktree_scope=True):
                    synced_slots.append(child.name)
    if synced_slots:
        steps.append(f"slot_git_config:{','.join(synced_slots)}")

    return {
        "ok": True,
        "account": info,
        "steps": steps,
        "warnings": warnings,
        "cli_synced": bool(info["cli_synced"]),
        "needs_cli_auth": not bool(info["cli_synced"]),
        "git_user_name": git_name,
        "git_user_email": git_email,
    }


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


def match_research_difficulty_tag(gap: dict[str, Any]) -> bool:
    """判断题目中文/双语题面是否标注为“难度：研究级”。"""
    if not isinstance(gap, dict):
        return False
    zh, en = _extract_bilingual(gap.get("plain_statement"))
    if not zh and isinstance(gap.get("plain_zh"), str):
        zh = str(gap.get("plain_zh") or "")
    brief_zh, brief_en = _extract_bilingual(gap.get("brief"))
    combined = f"{zh}\n{en}\n{brief_zh}\n{brief_en}"
    return bool(_ZH_RESEARCH_DIFFICULTY_RE.search(combined))


def _extract_battle_dim_l(*objs: dict[str, Any] | None) -> int | None:
    """从 battle_rating.dims.L 安全提取形式化复杂度 L 值，缺失返回 None。"""
    for obj in objs:
        if not isinstance(obj, dict):
            continue
        br = obj.get("battle_rating")
        if isinstance(br, dict):
            dims = br.get("dims")
            if isinstance(dims, dict):
                val = _safe_int_val(dims.get("L"))
                if val is not None:
                    return val
    return None


def _classify_watch_pool_skip_reason(reason: str) -> str | None:
    """将预筛跳过原因分类为可观察的临时态：'awaiting_premises' 或 'pending'；永久性过滤返回 None。"""
    txt = str(reason or "").strip()
    if not txt:
        return None
    low = txt.lower()
    # 明确排除永久红线（即使描述里偶然出现其他字样也绝不入池）
    if any(k in low for k in (
        "hard_flag", "超难题", "challenge_only", "研究级", "猜想", "无解", "已关闭", "task_closed",
        "409", "proved", "预期实得", "高分研究", "终极总目标", "超大算力", "mathlib", "chowla",
    )):
        return None
    if any(k in low for k in ("前置依赖", "依赖未证完", "deps_incomplete", "awaiting_premises")):
        return "awaiting_premises"
    if any(k in low for k in ("pending_verifications", "待核验")):
        return "pending"
    return None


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
    """无黑框查询研究台 catalogue-status 获取已证完引理 ID 集合（优先复用进程内 Keep-Alive 快客户端与令牌桶）。"""
    data: dict[str, Any] | None = None
    if _CATALOGUE_FAST_CLIENT.can_use_direct(site):
        try:
            data = _CATALOGUE_FAST_CLIENT.fetch_catalogue_status(problem, site, timeout=20.0)
        except Exception:
            data = None
    if data is None:
        try:
            data = run_goldbach_cli(["catalogue-status", "--problem", problem], site=site, timeout=25, cwd=WORK_DIR)
        except Exception:
            return None
    gaps = data.get("gaps") if isinstance(data, dict) else None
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
    allow_low_point_research: bool = True,
    research_max_dim_l: int = DEFAULT_RESEARCH_MAX_DIM_L,
    allow_target: bool = False,
    allow_pending: bool = False,
    max_points: int | None = None,
    live_points: int | None = None,
    live_meta: dict[str, Any] | None = None,
    allow_zero_expected_points: bool = False,
    min_expected_points: int = 0,
    v3_preview: dict[str, Any] | None = None,
) -> tuple[bool, str]:
    """根据 prepare 返回的 gap 元数据、v3 预期实得分与实时积分判断是否值得唤醒通知 / agy。"""
    lm = live_meta or {}
    vp = v3_preview if isinstance(v3_preview, dict) else (gap.get("_v3_preview") if isinstance(gap.get("_v3_preview"), dict) else {})
    # 绝对最高优先级（高于难度标签直通）：已关闭、已有待核验提交、前置依赖未证完、预期实得分门禁一律拦截
    status_str = str(vp.get("status") or gap.get("status") or lm.get("status") or "").strip().lower()
    if status_str in ("closed", "proved", "resolved") or vp.get("proved") is True:
        return False, f"任务已关闭(status={status_str or 'proved'})"
    if not allow_pending:
        pv = _safe_int_val(vp.get("pending_verifications"))
        if pv is None:
            pv = _extract_pending_verifications(gap, lm)
        if pv is not None and pv > 0:
            return False, f"已有待核验提交(pending_verifications={pv})"
    if dep_err := check_unproved_dependencies(gap, lm, proved_ids=proved_ids):
        return False, dep_err

    # 预期实得分 0-token 门禁（优先级高于难度直通，防止直通放过折算归零题或低于用户门槛的题）
    exp_pts = _safe_int_val(vp.get("expected_points"))
    raw_pts = _safe_int_val(vp.get("raw_points"))
    mult = _safe_float_val(vp.get("multiplier"))
    if exp_pts is None and isinstance(gap.get("scoring_preview"), dict):
        sp_g = gap["scoring_preview"]
        exp_pts = _safe_int_val(sp_g.get("expected_points"))
        raw_pts = _safe_int_val(sp_g.get("task_raw_points")) or raw_pts
        mult = _safe_float_val(sp_g.get("multiplier"))
    ok_pts, pts_reason = evaluate_expected_points_gate(
        exp_pts,
        raw_pts,
        mult,
        allow_zero_expected_points=allow_zero_expected_points,
        min_expected_points=min_expected_points,
    )
    if not ok_pts:
        return False, pts_reason

    # hard_flag / challenge_only 硬约束（高于中文难度标签直通，防止带难度标签的超难题绕过拦截）
    if _has_hard_flag(gap, lm, vp):
        hf_reason = _format_hard_flag_reason(gap, lm, vp)
        return False, f"已标记超难题(hard_flag{(': ' + hf_reason) if hf_reason else ''})"
    if gap.get("challenge_only") or lm.get("challenge_only") or vp.get("challenge_only"):
        return False, "开放挑战题(challenge_only)"

    # 题面完全匹配“难度：简单 / 难度：中等 / 难度：困难”时直接放行（免研究级内容误拦截，但仍受上述前置依赖与 hard_flag 硬约束）
    if (matched_tag := match_exact_fastpass_difficulty_tag(gap)) is not None:
        return True, f"题面完全匹配“{matched_tag}”，直接放行"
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
            # 方案 A：高频无解研究级硬红线（核心缺口/方法征集/研究猜想/奇异级数/L-函数零点/单侧攻关等）
            for phrase in _UNSOLVABLE_RESEARCH_PHRASES:
                if phrase in combined_low:
                    return False, f"命中无解研究级红线({phrase})"
            if has_no_deps and any(m in combined_low for m in _LARGE_EVEN_ASYMPTOTIC_MARKERS):
                if any(pm in combined_low or pm in stmt_low for pm in _PRIME_ANALYTIC_MARKERS):
                    return False, "命中无解研究级红线(无前置拆解的充分大偶数素数渐近问题)"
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

        # 方案 A：低分可做【难度：研究级】精细判定（无 hard_flag + 无无解话术 + 分数 < max_points + dims.L <= 阈值）
        if match_research_difficulty_tag(gap):
            if not allow_low_point_research:
                return False, "标注为研究级前沿难题(已关闭低分研究级放行)"
            if isinstance(max_points, int) and max_points > 0 and isinstance(effective_pts, int) and effective_pts >= max_points:
                return False, f"研究级高分题(points={effective_pts} >= 上限 {max_points})"
            dim_l = _extract_battle_dim_l(gap, lm, vp)
            if isinstance(research_max_dim_l, int) and research_max_dim_l > 0 and dim_l is not None and dim_l > research_max_dim_l:
                return False, f"研究级形式化复杂度过高(battle_rating.dims.L={dim_l} > {research_max_dim_l})"
            l_desc = f"L={dim_l}" if dim_l is not None else "L=N/A"
            pts_desc = f"pts={effective_pts}" if isinstance(effective_pts, int) else "pts=?"
            return True, f"低分可做研究级放行({pts_desc}, {l_desc})"

    return True, "通过预筛"


def prefilter_candidate(
    problem: str,
    task_id: str,
    site: str,
    *,
    proved_ids: set[str] | None = None,
    allow_research: bool = False,
    allow_low_point_research: bool = True,
    research_max_dim_l: int = DEFAULT_RESEARCH_MAX_DIM_L,
    allow_target: bool = False,
    allow_pending: bool = False,
    max_points: int | None = None,
    live_points: int | None = None,
    live_meta: dict[str, Any] | None = None,
    allow_zero_expected_points: bool = False,
    min_expected_points: int = 0,
    v3_preview: dict[str, Any] | None = None,
) -> tuple[bool, str, dict[str, Any] | None]:
    if not allow_pending:
        cd_rem, cd_pv, _cd_src = get_pending_cooldown_remaining(problem, task_id)
        if cd_rem > 0.0:
            return False, f"待核验冷却中(剩余 {int(round(cd_rem))}s，此前 pending_verifications={cd_pv})", None
        # 优先零子进程查官网只读接口（18s 缓存），提前拦截已关闭或已有待核验提交，避免无效 prepare/v3 show 开销
        pub_early = fetch_public_task_live_status(problem, task_id, site)
        if isinstance(pub_early, dict):
            if pub_early.get("proved") is True or str(pub_early.get("status") or "") in _CLOSED_TASK_STATUSES:
                return False, f"任务已关闭(status={pub_early.get('status') or 'proved'})", None
            pv_early = _safe_int_val(pub_early.get("pending_verifications"))
            if pv_early is not None and pv_early > 0:
                record_pending_cooldown(problem, task_id, pv_early, source="prefilter_public_api")
                return False, f"已有待核验提交(pending_verifications={pv_early}，已入5分钟冷却)", None
    else:
        pub_early = None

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
    if isinstance(pub_early, dict):
        if pub_early.get("pending_verifications") is not None:
            gap_enriched["pending_verifications"] = pub_early.get("pending_verifications")
        if _has_hard_flag(pub_early) and not _has_hard_flag(gap_enriched):
            gap_enriched["hard_flag"] = pub_early.get("hard_flag") or True
        if isinstance(pub_early.get("battle_rating"), dict) and not isinstance(gap_enriched.get("battle_rating"), dict):
            gap_enriched["battle_rating"] = pub_early.get("battle_rating")

    # 只读 v3 show 获取 scoring_preview（预期实得分/折算系数/个人档位）与待核验份数，命中 18s 缓存零开销
    eff_preview = v3_preview if isinstance(v3_preview, dict) else fetch_v3_task_preview(task_id, site)
    if isinstance(eff_preview, dict):
        gap_enriched["_v3_preview"] = eff_preview
        if eff_preview.get("expected_points") is not None:
            gap_enriched["_expected_points"] = eff_preview.get("expected_points")
        if eff_preview.get("raw_points") is not None:
            gap_enriched["_raw_points"] = eff_preview.get("raw_points")
        if eff_preview.get("multiplier") is not None:
            gap_enriched["_multiplier"] = eff_preview.get("multiplier")
        if eff_preview.get("pending_verifications") is not None:
            gap_enriched["pending_verifications"] = eff_preview.get("pending_verifications")
        if _has_hard_flag(eff_preview) and not _has_hard_flag(gap_enriched):
            gap_enriched["hard_flag"] = eff_preview.get("hard_flag") or True
        if eff_preview.get("challenge_only"):
            gap_enriched["challenge_only"] = True

    if not allow_pending:
        pv_any = _extract_pending_verifications(gap_enriched, live_meta)
        if pv_any is not None and pv_any > 0:
            record_pending_cooldown(problem, task_id, pv_any, source="prefilter")

    eff_proved_ids = proved_ids
    # 若题目声明了前置依赖且尚未拿到 proved_ids，也未由实时列表明确标注 readiness=ready，自动补查 catalogue 已证集合核验
    if eff_proved_ids is None and _extract_dep_ids(gap_enriched, live_meta):
        lm_readiness = str((live_meta or {}).get("readiness") or (eff_preview or {}).get("readiness") or gap_enriched.get("readiness") or "").strip().lower()
        if lm_readiness != "ready":
            eff_proved_ids = fetch_catalogue_proved_ids(problem, site)
    ok, reason = evaluate_gap_prefilter(
        gap_enriched,
        proved_ids=eff_proved_ids,
        allow_research=allow_research,
        allow_low_point_research=allow_low_point_research,
        research_max_dim_l=research_max_dim_l,
        allow_target=allow_target,
        allow_pending=allow_pending,
        max_points=max_points,
        live_points=live_points if isinstance(live_points, int) else ((eff_preview or {}).get("points") if isinstance((eff_preview or {}).get("points"), int) else None),
        live_meta=live_meta,
        allow_zero_expected_points=allow_zero_expected_points,
        min_expected_points=min_expected_points,
        v3_preview=eff_preview,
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
    allow_low_pt_res = bool(getattr(args, "allow_low_point_research", True))
    res_max_l = int(getattr(args, "research_max_dim_l", DEFAULT_RESEARCH_MAX_DIM_L))
    allow_zero_exp = bool(getattr(args, "allow_zero_expected_points", False))
    min_exp_pts = int(getattr(args, "min_expected_points", 0) or 0)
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
                allow_low_point_research=allow_low_pt_res,
                research_max_dim_l=res_max_l,
                allow_target=args.allow_target,
                allow_pending=allow_pending,
                max_points=args.max_points,
                live_points=c.get("points") if isinstance(c.get("points"), int) else None,
                live_meta=c.get("_live_meta") if isinstance(c.get("_live_meta"), dict) else None,
                allow_zero_expected_points=allow_zero_exp,
                min_expected_points=min_exp_pts,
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
                if isinstance(gap.get("_expected_points"), int):
                    enriched["expected_points"] = gap["_expected_points"]
                if isinstance(gap.get("_raw_points"), int):
                    enriched["raw_points"] = gap["_raw_points"]
                if isinstance(gap.get("_multiplier"), (int, float)):
                    enriched["multiplier"] = float(gap["_multiplier"])
                plain_zh, _ = _extract_bilingual(gap.get("plain_statement"))
                enriched["plain_zh"] = plain_zh
                enriched["role"] = gap.get("role")
                enriched["fastpass_difficulty_tag"] = match_exact_fastpass_difficulty_tag(gap) or ""
                enriched["prepare_snapshot"] = _build_prepare_snapshot(gap)
            enriched["grh_assessment"] = assess_grh_applicability(
                {"id": tid, "problem": problem, **enriched},
                enriched.get("prepare_snapshot"),
            )
            passed_map[tid] = enriched

    passed = sorted((passed_map[c["id"]] for c in to_check if c["id"] in passed_map), key=_candidate_sort_key)
    skipped.sort(key=lambda x: x[0])
    return passed, skipped


def is_candidate_id(task_id: str, include_conjectures: bool = False) -> bool:
    low = task_id.lower()
    if "-cut-" in low or low.startswith("l-goldbach-cut-"):
        return False
    return include_conjectures or not any(kw in low for kw in EXCLUDED_ID_SUBSTRINGS)


CATALOGUE_SAFE_BATCH_LIMIT = 2  # 实测平台 /api/catalogue-status 限流已收紧为 10 req/min（6s/req）、无延迟突发 2；第 3 个起触发 Nginx 5~6s 排队
CATALOGUE_RATE_PER_SECOND = 9.0 / 60.0  # 0.15 req/s（较平台 10 req/min 留 10% 余量，24h 挂机零排队延迟、零 429）
CATALOGUE_SLOW_TTFB_SECONDS = 3.5  # 单次 200 响应 TTFB 超过此阈值说明踩中服务端限速队列，自动排空本地令牌避让
_HOT_CATALOGUE_DESKS: tuple[str, ...] = (
    "goldbach",
    "erdos",
    "twin-primes",
    "quadratic-primes",
    "legendre",
    "odd-perfect",
    "planar-jacobian",
)


class _CatalogueFastClient:
    """进程内单连接 HTTPS Keep-Alive（支持 HTTP CONNECT 代理隧道）+ 内存 manifest 缓存 + 9 req/min 令牌桶客户端。

    相比每轮启子进程 + 重复 TLS 握手 + 反复读 1.5MB 磁盘算 SHA-256，
    单台耗时降至 ~0.05s，并精准匹配平台 10 req/min（无延迟突发 3）限流红线，彻底消除 Nginx 6s 排队与 429。
    """

    def __init__(self) -> None:
        self._rate_lock = threading.Lock()
        self._io_lock = threading.Lock()
        self._conn_key: tuple[Any, ...] | None = None
        self._conn: http.client.HTTPConnection | None = None
        self._manifest_cache: OrderedDict[str, tuple[list[Any], str]] = OrderedDict()
        self._ssl_ctx = ssl.create_default_context()
        self._tokens: float = float(CATALOGUE_SAFE_BATCH_LIMIT)
        self._last_refill_mono: float = time.monotonic()
        self._cooldown_until_mono: float = 0.0
        self._consecutive_throttle_hits: int = 0
        self._last_throttle_alert_mono: float = 0.0
        self._throttle_alert_cb: Callable[[int, str], None] | None = None

    def set_throttle_alert_callback(self, cb: Callable[[int, str], None] | None) -> None:
        with self._rate_lock:
            self._throttle_alert_cb = cb

    def _note_throttle_hit(self, reason: str) -> None:
        cb: Callable[[int, str], None] | None = None
        hits = 0
        with self._rate_lock:
            self._consecutive_throttle_hits += 1
            hits = self._consecutive_throttle_hits
            now = time.monotonic()
            if (
                hits >= THROTTLE_ALERT_THRESHOLD
                and (now - self._last_throttle_alert_mono) >= THROTTLE_ALERT_COOLDOWN_SECONDS
            ):
                self._last_throttle_alert_mono = now
                cb = self._throttle_alert_cb
        if cb is not None:
            try:
                cb(hits, reason)
            except Exception:
                pass
        elif hits == THROTTLE_ALERT_THRESHOLD:
            log(f"[限流预警] /api/catalogue-status 已连续触发 {hits} 次 429 或慢排队退避（{reason}），平台可能已收紧限流策略！")

    def _note_fast_success(self) -> None:
        with self._rate_lock:
            self._consecutive_throttle_hits = 0

    def _refill_tokens_locked(self, now: float | None = None) -> float:
        t = now if now is not None else time.monotonic()
        if t > self._last_refill_mono:
            elapsed = t - self._last_refill_mono
            self._tokens = min(float(CATALOGUE_SAFE_BATCH_LIMIT), self._tokens + elapsed * CATALOGUE_RATE_PER_SECOND)
            self._last_refill_mono = t
        return self._tokens

    def available_tokens(self) -> tuple[float, float]:
        """返回 (当前可用令牌数, 剩余 429 冷却秒数)（独立速率锁，毫秒级无阻塞返回）。"""
        with self._rate_lock:
            now = time.monotonic()
            rem_cd = max(0.0, self._cooldown_until_mono - now)
            if rem_cd > 0.0:
                self._tokens = 0.0
                self._last_refill_mono = now
                return 0.0, rem_cd
            return self._refill_tokens_locked(now), 0.0

    def _consume_token_or_raise_cooldown(self) -> None:
        with self._rate_lock:
            now = time.monotonic()
            rem_cd = max(0.0, self._cooldown_until_mono - now)
            if rem_cd > 0.0:
                raise RuntimeError(f"HTTP 429 Too Many Requests (冷却剩余 {int(round(rem_cd))}s)")
            self._refill_tokens_locked(now)
            self._tokens = max(0.0, self._tokens - 1.0)

    def _record_429(self, retry_after_raw: str | None) -> float:
        delay = 15.0
        if retry_after_raw:
            raw_s = str(retry_after_raw).strip()
            try:
                delay = max(3.0, min(60.0, float(raw_s)))
            except ValueError:
                try:
                    dt = parsedate_to_datetime(raw_s)
                    delay = max(3.0, min(60.0, dt.timestamp() - time.time()))
                except Exception:
                    delay = 15.0
        with self._rate_lock:
            now = time.monotonic()
            self._tokens = 0.0
            self._last_refill_mono = now
            self._cooldown_until_mono = max(self._cooldown_until_mono, now + delay)
        self._note_throttle_hit(f"HTTP 429 (Retry-After={int(round(delay))}s)")
        return delay

    def _record_slow_tarpit(self, ttfb_s: float) -> None:
        """服务端返回 200 但 TTFB 过长（命中 Nginx limit_req 延迟队列）时，排空本地余量令牌防止下一轮继续撞排队。"""
        with self._rate_lock:
            now = time.monotonic()
            self._tokens = 0.0
            self._last_refill_mono = now
            # 仅在严重排队时补充短暂避让冷却，让服务端漏桶有足够时间回补
            if ttfb_s >= 5.0:
                self._cooldown_until_mono = max(self._cooldown_until_mono, now + 6.0)
        self._note_throttle_hit(f"Nginx 慢排队 TTFB={ttfb_s:.1f}s")

    @staticmethod
    def _cache_dir() -> Path:
        return Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache")) / "goldbach" / "manifests-v1"

    @staticmethod
    def _manifest_digest(manifest: list[Any]) -> str:
        return hashlib.sha256(json.dumps(manifest, separators=(",", ":")).encode("utf-8")).hexdigest()

    @staticmethod
    def _is_host_in_no_proxy(host: str) -> bool:
        raw = os.environ.get("NO_PROXY") or os.environ.get("no_proxy") or ""
        if not raw.strip():
            return False
        hl = host.lower().strip(".")
        for item in raw.split(","):
            entry = item.strip().lower()
            if not entry:
                continue
            if entry == "*":
                return True
            entry_host = entry.split(":", 1)[0].lstrip(".")
            if entry_host and (hl == entry_host or hl.endswith("." + entry_host)):
                return True
        return False

    @classmethod
    def _resolve_proxy(cls, scheme: str, host: str) -> tuple[str, tuple[str, int] | None]:
        """解析环境代理：返回 ('direct', None)、('http', (phost, pport)) 或 ('unsupported', None)。"""
        if cls._is_host_in_no_proxy(host):
            return "direct", None
        keys = (
            ("HTTPS_PROXY", "https_proxy", "ALL_PROXY", "all_proxy")
            if scheme == "https"
            else ("HTTP_PROXY", "http_proxy", "ALL_PROXY", "all_proxy")
        )
        raw = ""
        for k in keys:
            v = os.environ.get(k, "").strip()
            if v:
                raw = v
                break
        if not raw:
            return "direct", None
        if "://" not in raw:
            raw = "http://" + raw
        p = urlparse(raw)
        if p.scheme.lower() != "http" or not p.hostname or p.username or p.password:
            return "unsupported", None
        return "http", (p.hostname, p.port or 80)

    def can_use_direct(self, site: str) -> bool:
        parsed = urlparse(site.strip())
        if parsed.scheme not in ("http", "https") or not parsed.hostname:
            return False
        mode, _ = self._resolve_proxy(parsed.scheme, parsed.hostname)
        return mode in ("direct", "http")

    def _close_conn_locked(self) -> None:
        if self._conn is not None:
            try:
                self._conn.close()
            except Exception:
                pass
            self._conn = None
            self._conn_key = None

    def _get_conn_locked(
        self,
        scheme: str,
        host: str,
        port: int,
        timeout: float,
        proxy_addr: tuple[str, int] | None = None,
    ) -> http.client.HTTPConnection:
        key = (scheme, host, port, proxy_addr)
        if self._conn is not None and self._conn_key == key:
            if getattr(self._conn, "sock", None) is not None:
                try:
                    self._conn.sock.settimeout(timeout)
                except OSError:
                    pass
            return self._conn
        self._close_conn_locked()
        if proxy_addr is not None:
            phost, pport = proxy_addr
            if scheme == "https":
                conn = http.client.HTTPSConnection(phost, pport, timeout=timeout, context=self._ssl_ctx)
                conn.set_tunnel(host, port)
                self._conn = conn
            else:
                self._conn = http.client.HTTPConnection(phost, pport, timeout=timeout)
        elif scheme == "https":
            self._conn = http.client.HTTPSConnection(host, port, timeout=timeout, context=self._ssl_ctx)
        else:
            self._conn = http.client.HTTPConnection(host, port, timeout=timeout)
        self._conn_key = key
        return self._conn

    def _load_manifest_locked(self, problem: str) -> tuple[list[Any] | None, str | None]:
        cached = self._manifest_cache.get(problem)
        if cached is not None:
            self._manifest_cache.move_to_end(problem)
            return cached
        cache_file = self._cache_dir() / f"{problem}.json"
        if cache_file.is_file():
            try:
                raw = json.loads(cache_file.read_text(encoding="utf-8"))
                if isinstance(raw, list):
                    dig = self._manifest_digest(raw)
                    self._put_manifest_cache_locked(problem, raw, dig)
                    return raw, dig
            except (OSError, ValueError):
                pass
        return None, None

    def _put_manifest_cache_locked(self, problem: str, manifest: list[Any], dig: str) -> None:
        self._manifest_cache[problem] = (manifest, dig)
        self._manifest_cache.move_to_end(problem)
        while len(self._manifest_cache) > 32:
            self._manifest_cache.popitem(last=False)

    def _save_manifest_locked(self, problem: str, manifest: list[Any], dig: str) -> None:
        self._put_manifest_cache_locked(problem, manifest, dig)
        try:
            cdir = self._cache_dir()
            cdir.mkdir(parents=True, exist_ok=True)
            _atomic_write_json(cdir / f"{problem}.json", manifest, compact=True)
        except OSError:
            pass

    def fetch_catalogue_status(self, problem: str, site: str, *, timeout: float = 20.0) -> dict[str, Any]:
        parsed = urlparse(site.strip())
        scheme = parsed.scheme or "https"
        default_host = urlparse(DEFAULT_SITE).hostname or "www.goldbach.tech"
        host = parsed.hostname or default_host
        port = parsed.port or (443 if scheme == "https" else 80)
        base_path = parsed.path.rstrip("/")
        prefix = "" if problem == "goldbach" else f"/problems/{problem}"

        # 先在独立速率锁检查 429 冷却并扣减令牌，避免冷却期内继续发包
        self._consume_token_or_raise_cooldown()

        with self._io_lock:
            manifest, known_dig = self._load_manifest_locked(problem)
            req_path = f"{base_path}{prefix}/api/catalogue-status?view=compact"
            if known_dig:
                req_path += f"&known_manifest={known_dig}"

            headers = {
                "Accept": "application/json",
                "Accept-Encoding": "gzip",
                "Connection": "keep-alive",
                "User-Agent": f"Goldbach-Watch-Console/{APP_VERSION}",
            }
            staging = os.environ.get("GOLDBACH_STAGING_AUTH", "").strip()
            if staging:
                import base64
                headers["X-Goldbach-Staging-Auth"] = (
                    staging if staging.startswith("Basic ") else "Basic " + base64.b64encode(staging.encode("utf-8")).decode("ascii")
                )

            raw_body: bytes | None = None
            status = 0
            retry_after: str | None = None
            content_enc = ""
            ttfb_s = 0.0
            proxy_mode, proxy_addr = self._resolve_proxy(scheme, host)
            if proxy_mode == "unsupported":
                raise RuntimeError("Unsupported proxy scheme for fast client")
            effective_req_path = (
                f"{scheme}://{host}:{port}{req_path}"
                if (proxy_addr is not None and scheme == "http")
                else req_path
            )
            # 连接被服务端空闲关闭时最多静默重连 1 次
            for attempt in range(2):
                try:
                    conn = self._get_conn_locked(scheme, host, port, timeout, proxy_addr=proxy_addr)
                    t_req_start = time.monotonic()
                    conn.request("GET", effective_req_path, headers=headers)
                    resp = conn.getresponse()
                    ttfb_s = time.monotonic() - t_req_start
                    status = int(resp.status)
                    retry_after = resp.getheader("Retry-After")
                    content_enc = str(resp.getheader("Content-Encoding") or "").strip().lower()
                    raw_body = resp.read()
                    if str(resp.getheader("Connection") or "").strip().lower() == "close":
                        self._close_conn_locked()
                    break
                except (http.client.HTTPException, OSError):
                    self._close_conn_locked()
                    if attempt == 1:
                        raise

            if status == 429:
                cd_s = self._record_429(retry_after)
                raise RuntimeError(f"HTTP 429 Too Many Requests (Retry-After={int(round(cd_s))}s)")
            if status != 200 or raw_body is None:
                raise RuntimeError(f"HTTP {status} from catalogue-status")
            if ttfb_s >= CATALOGUE_SLOW_TTFB_SECONDS:
                self._record_slow_tarpit(ttfb_s)
            else:
                self._note_fast_success()

            if raw_body and content_enc == "gzip":
                try:
                    raw_body = gzip.decompress(raw_body)
                except OSError:
                    pass
            data = json.loads(raw_body.decode("utf-8", errors="replace"))
            if "manifest" in data and isinstance(data["manifest"], list):
                manifest = data["manifest"]
                expected_sha = str(data.get("manifest_sha256") or "")
                actual_sha = self._manifest_digest(manifest)
                if expected_sha and actual_sha != expected_sha:
                    raise ValueError("Catalogue manifest digest mismatch")
                self._save_manifest_locked(problem, manifest, actual_sha)
            elif not isinstance(manifest, list) or not known_dig or known_dig != str(data.get("manifest_sha256") or ""):
                # O(1) 比对缓存已知哈希，避免每轮重新序列化 1.5MB manifest 算 SHA-256
                self._manifest_cache.pop(problem, None)
                raise ValueError("Catalogue manifest cache mismatch")

            proved = set(data.get("proved") or [])
            return {
                "catalogue_revision": data.get("catalogue_revision"),
                "desk": data.get("desk") or problem,
                "gaps": [
                    {"id": ident, "generated": generated, "statement_sha256": digest, "proved": i in proved}
                    for i, (ident, generated, digest) in enumerate(manifest)
                ],
            }


_CATALOGUE_FAST_CLIENT = _CatalogueFastClient()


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
        cat_data: dict[str, Any] | None = None
        if _CATALOGUE_FAST_CLIENT.can_use_direct(site):
            try:
                cat_data = _CATALOGUE_FAST_CLIENT.fetch_catalogue_status(problem, site)
            except RuntimeError as exc:
                # 429 直接抛给上层记录轻量异常，绝不再回退 CLI 静默 sleep(15s) 拖死整轮
                if "429" in str(exc):
                    raise
                cat_data = None
            except Exception:
                cat_data = None
        if cat_data is None:
            cat_data = run_goldbach_cli(["catalogue-status", "--problem", problem], site=site)
        gaps = [g for g in (cat_data.get("gaps") or []) if isinstance(g, dict)]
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


GRH_CLASSIC_PROBLEMS = frozenset({"goldbach", "twin-primes", "legendre", "quadratic-primes"})
GRH_EXCLUDED_PROBLEMS = frozenset({"mols-ten", "bsd"})

_GRH_EXCLUDE_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "有限域/函数域多项式",
        re.compile(
            r"\bPolynomial\s*\(\s*ZMod\b|\bMvPolynomial\b|\bRatFunc\b"
            r"|\bPolynomial\.(?:Monic|Irreducible|natDegree|degree)\b"
            r"|\b(?:F3bgc|Fqodd|Fqkl\d*|Fqgl\d*|Fqsawin|Fqpoly|Char2|Drinfeld)\b"
            r"|\bFq[A-Z0-9_][A-Za-z0-9_]*\b|\bFq\b"
            r"|ZMod\s*\d+\s*\[|F_q\s*\[|𝔽_q|有限域多项式|函数域",
            re.IGNORECASE,
        ),
    ),
    (
        "有限域/函数域代号",
        re.compile(r"(?:f3bgc|fqodd|fqkl|fqgl|fqsawin|fqpoly|char2|drinfeld)", re.IGNORECASE),
    ),
    (
        "拉丁方/纯组合矩阵",
        re.compile(r"\bSimpleGraph\b|\bMatrix\b|拉丁方|正交拉丁方|\bMOLS\b"),
    ),
    (
        "椭圆曲线/BSD",
        re.compile(r"\bEllipticCurve\b|\bWeierstrassCurve\b|椭圆曲线|Mordell-Weil|Tate-Shafarevich", re.IGNORECASE),
    ),
)

_GRH_POLY_WITH_FF_RE = re.compile(r"\bPolynomial\b")
_GRH_FF_CONTEXT_RE = re.compile(r"\b(?:ZMod|FiniteField|GaloisField|Irreducible|CharP)\b")

_GRH_EASY_DIFFICULTY_RE = re.compile(r"难度\s*[:：]\s*(?:简单|基础|入门)")
_GRH_HARD_DIFFICULTY_RE = re.compile(r"难度\s*[:：]\s*(?:困难|极难|研究|挑战)")
_GRH_DIRECT_LFUNC_RE = re.compile(r"\b(?:DirichletCharacter|LFunction|riemannZeta|RiemannHypothesis)\b")

_GRH_ELEMENTARY_ONLY_RE = re.compile(
    r"代数恒等式|局部恒等式|恒等变形|初等整除|整除变形|纯组合|组合计数|鸽巢原理|二项式恒等式|递推恒等式"
    r"|有限数值核验|有限枚举|有限补包|免计费|基数恒等式|逐项分解|elementary\s+identity|algebraic\s+identity"
    r"|finite\s+check|combinatorial\s+identity",
    re.IGNORECASE,
)

_GRH_HARD_BOTTLENECK_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("DirichletCharacter", re.compile(r"\bDirichletCharacter\b")),
    ("LFunction", re.compile(r"\bLFunction\b")),
    ("riemannZeta", re.compile(r"\briemannZeta\b")),
    ("LiLiuRamp/坡道引擎", re.compile(r"\b(?:LiLiuRamp|CentralRamp|SwarSieve)\b|ramp[-_ ]?floor|短除数坡道|短除数和下界|短除数.{0,8}下界", re.IGNORECASE)),
    (
        "显式公式/零点/BV瓶颈",
        re.compile(
            r"显式公式|零点分布|无零区|零点估计|Siegel|Bombieri|Vinogradov|Elliott[- ]?Halberstam|Perron|Mellin"
            r"|explicit\s+formula|zero[- ]?free|L-?函数|狄利克雷.{0,6}特征|黎曼.{0,6}零点|GRH",
            re.IGNORECASE,
        ),
    ),
    (
        "全尺度/等差数列素数主误差项",
        re.compile(
            r"全尺度.{0,12}素数|素数分布.{0,8}(?:下界|上界|误差|主项|估计)|等差数列.{0,10}素数.{0,10}(?:主项|误差|分布|下界|上界)"
            r"|prime\s+distribution|arithmetic\s+progression.{0,20}(?:main\s+term|error\s+term|lower\s+bound|prime)",
            re.IGNORECASE,
        ),
    ),
)

_GRH_ANALYTIC_PRIME_OBJECTS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Nat.Prime", re.compile(r"\bNat\.Prime\b")),
    ("vonMangoldt", re.compile(r"\bvonMangoldt\b")),
    ("moebius", re.compile(r"\bmoebius\b")),
    ("totient", re.compile(r"\b(?:Nat\.)?totient\b")),
    ("primeCounting", re.compile(r"\bNat\.primeCounting\b")),
    ("素数/解析数论", re.compile(r"素数分布|质数分布|等差数列|短除数|坡道|圆法|主弧|劣弧|筛法|Selberg|Chebyshev", re.IGNORECASE)),
)

_GRH_RAMP_SIEVE_RE = re.compile(
    r"LiLiuRamp|CentralRamp|SwarSieve|ramp[-_ ]?floor|短除数|坡道|位图筛|有限尺度|\bramp\b|\bsieve\b",
    re.IGNORECASE,
)


def assess_grh_applicability(
    task: dict[str, Any] | str | None,
    prepare_snapshot: dict[str, Any] | None = None,
    *,
    main_repo_dir: Path | None = None,
) -> dict[str, Any]:
    """轻量判定题目是否确属常规/初等步骤难以解决的古典解析数论瓶颈（适合按需启用 GRH），并实时检查 Main.olean 预编译状态。"""
    task_dict = task if isinstance(task, dict) else {}
    snap = prepare_snapshot if isinstance(prepare_snapshot, dict) else {}

    task_id = str(
        (task if isinstance(task, str) else "")
        or task_dict.get("id")
        or snap.get("id")
        or ""
    ).strip()
    problem = str(task_dict.get("problem") or snap.get("problem") or "").strip().lower()
    if not problem and task_id:
        problem = str(infer_workbench_from_task_id(task_id) or "").strip().lower()
    fastpass_tag = str(task_dict.get("fastpass_difficulty_tag") or "").strip()

    prebuilt_ready = is_main_grh_prebuilt(main_repo_dir=main_repo_dir)

    text_parts: list[str] = []
    for raw in (
        task_id,
        fastpass_tag,
        snap.get("file"),
        snap.get("module"),
        snap.get("statement"),
        snap.get("template"),
        snap.get("plain_zh"),
        snap.get("brief_zh"),
        task_dict.get("file"),
        task_dict.get("module"),
        task_dict.get("statement"),
        task_dict.get("plain_zh"),
        task_dict.get("brief_zh"),
    ):
        if isinstance(raw, str) and raw.strip():
            text_parts.append(raw)
    for bilingual_src in (task_dict.get("plain_statement"), task_dict.get("brief"), snap.get("plain_statement"), snap.get("brief")):
        if bilingual_src:
            zh, en = _extract_bilingual(bilingual_src)
            if zh:
                text_parts.append(zh)
            if en and en != zh:
                text_parts.append(en)
    for imp_src in (snap.get("imports"), task_dict.get("imports")):
        if isinstance(imp_src, list):
            text_parts.extend(str(x) for x in imp_src if x)

    combined = "\n".join(text_parts)

    def _result(applicable: bool, reason: str, suggested: list[str] | None = None, ramp_hint: bool = False) -> dict[str, Any]:
        return {
            "grh_applicable": applicable,
            "grh_prebuilt_ready": prebuilt_ready,
            "inject_grh_guidance": bool(applicable and prebuilt_ready),
            "ramp_sieve_hint": bool(applicable and ramp_hint),
            "reason": reason,
            "suggested_modules": list(suggested or []),
        }

    # 1. 严格排除：明显不适用古典 ζ(s)/L(s,χ) GRH 的研究台与特征（绝不误杀裸 ZMod）
    if problem in GRH_EXCLUDED_PROBLEMS:
        return _result(False, f"排除研究台({problem})")
    for label, pat in _GRH_EXCLUDE_RULES:
        if pat.search(combined):
            return _result(False, f"排除特征({label})")
    if _GRH_POLY_WITH_FF_RE.search(combined) and _GRH_FF_CONTEXT_RE.search(combined):
        return _result(False, "排除特征(有限域多项式)")

    # 2. 识别硬解析瓶颈与经典解析素数对象
    bottleneck_hits = [label for label, pat in _GRH_HARD_BOTTLENECK_RULES if pat.search(combined)]
    analytic_obj_hits = [label for label, pat in _GRH_ANALYTIC_PRIME_OBJECTS if pat.search(combined)]
    has_direct_lfunc = bool(_GRH_DIRECT_LFUNC_RE.search(combined))
    is_easy_difficulty = (fastpass_tag == "难度：简单") or bool(_GRH_EASY_DIFFICULTY_RE.search(combined))
    is_hard_difficulty = (fastpass_tag == "难度：困难") or bool(_GRH_HARD_DIFFICULTY_RE.search(combined))

    # 3. 常规初等可解过滤：低难度/简单题或纯局部代数/有限数值核验/组合题，避免误触发 ~70s Main 加载
    if is_easy_difficulty and not has_direct_lfunc:
        return _result(False, "低难度常规题(优先初等路线)")
    if _GRH_ELEMENTARY_ONLY_RE.search(combined) and not bottleneck_hits:
        return _result(False, "常规初等/局部代数/组合题(无需GRH)")

    # 4. 收紧准入：须处于经典解析数论领域，且存在常规初等难以突破的硬信号
    is_classic_domain = (problem in GRH_CLASSIC_PROBLEMS) or bool(analytic_obj_hits) or has_direct_lfunc
    if is_classic_domain and (bottleneck_hits or (is_hard_difficulty and analytic_obj_hits)):
        reason_parts: list[str] = []
        if problem in GRH_CLASSIC_PROBLEMS:
            reason_parts.append(f"经典领域:{problem}")
        if bottleneck_hits:
            reason_parts.append("硬瓶颈:" + ",".join(bottleneck_hits[:3]))
        elif is_hard_difficulty and analytic_obj_hits:
            reason_parts.append("高难解析:" + ",".join(analytic_obj_hits[:3]))
        ramp_hint = bool(_GRH_RAMP_SIEVE_RE.search(combined))
        suggested = ["Main"]
        if ramp_hint or problem in ("goldbach", "twin-primes", "legendre"):
            suggested.extend([
                "Conjectures.Goldbach.LiLiuRampFloor.*",
                "Conjectures.TwinPrimes.LiLiuRampFloor.SwarSieve",
            ])
        return _result(True, " / ".join(reason_parts), suggested=suggested, ramp_hint=ramp_hint)

    return _result(False, "常规初等可解或未命中解析硬瓶颈")


def resolve_task_print_timeout_minutes(
    fastpass_difficulty_tag: str = "",
    grh_assessment: dict[str, Any] | None = None,
    *,
    user_override_minutes: int | None = None,
) -> tuple[int, str]:
    """按题型/难度返回保守分级止损上限（分钟, 档位说明）；尊重用户显式覆写。"""
    if isinstance(user_override_minutes, int) and user_override_minutes > 0:
        return max(5, min(user_override_minutes, 60)), "自定义超时"
    grh = grh_assessment if isinstance(grh_assessment, dict) else {}
    if grh.get("grh_applicable") and grh.get("grh_prebuilt_ready"):
        return 30, "GRH重型核验"
    tag = str(fastpass_difficulty_tag or "").strip()
    if tag == "难度：简单":
        return 15, "简单题分级止损"
    if tag == "难度：中等":
        return 20, "中等题分级止损"
    if tag == "难度：困难":
        return 25, "困难题标准档"
    return 25, "标准档"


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
    grh_assessment: dict[str, Any] | None = None,
    main_repo_dir: Path | None = None,
) -> str:
    id_list = "、".join(task_ids[:5])
    first_id = task_ids[0]
    grh_info = (
        grh_assessment
        if isinstance(grh_assessment, dict)
        else assess_grh_applicability(
            {"id": first_id, "problem": problem, "fastpass_difficulty_tag": fastpass_difficulty_tag},
            prepared_snapshot,
            main_repo_dir=main_repo_dir,
        )
    )
    grh_guidance_block = (
        "   【GRH 与现成数论引擎调用纪律（常规优先、受阻再启）】\n"
        "   - ① 先走常规路径（默认严禁 `import Main`）：先评估能否用常规初等方法、精简 Mathlib 或仓库轻量引理直接证明；"
        "单次加载 `Main` 额外耗约 70~140 秒，常规步骤能通时**严禁** `import Main`；\n"
        "   - ② 仅当常规/初等步骤无法解决时再启用 GRH：确遇实质解析瓶颈（如无条件显式 Bombieri–Vinogradov、回避 Siegel 零点、L-函数无零区，"
        "或需复用 `Conjectures.Goldbach.LiLiuRampFloor.*`（`CentralRamp` 频谱）与 `Conjectures.TwinPrimes.LiLiuRampFloor.SwarSieve`（SWAR 位图筛））时，"
        "才 `import Main` 降维（主仓已预编译且仅三大标准公理，含 `riemannHypothesis`、`LFunction_ne_zero_of_half_lt_re`、`LFunction_eq_zero_re`，用前核对签名）；\n"
        "   - ③ 【防超时禁令】严禁在槽位内运行 `lake build Main`（已通过只读 `LEAN_PATH` 共享），校验统一用 `fast_check.py` 或 `lean.exe`；\n"
        if (grh_info.get("grh_applicable") and grh_info.get("grh_prebuilt_ready"))
        else ""
    )
    wait_min_desc = (
        f"{wait_timeout_seconds // 60} 分钟"
        if wait_timeout_seconds > 0 and wait_timeout_seconds % 60 == 0
        else (f"{wait_timeout_seconds} 秒" if wait_timeout_seconds > 0 else "不限时")
    )
    fastpass_note = (
        f"（已匹配“{fastpass_difficulty_tag}”直通：非 409 关闭或 pending 熔断请直接攻关，勿因背景名词误跳过）"
        if fastpass_difficulty_tag
        else ""
    )
    pending_skip_note = (
        ""
        if allow_pending
        else (
            "【排队熔断】首次 report 及每次 renew-report 后立刻查 `pending_verifications`：只要尚未提交本机代码且 `> 0`，立即放弃止损、严禁继续写代码或编译，"
            f"有下一题则 `report <NEXT_ID> --problem {problem} --replace <lease_id>` 顺延，否则立刻输出 "
            "`[RESULT: SKIPPED | <ID> | pending_verifications=<N>]` 退出；"
        )
    )
    parallel_report_note = (
        f"并行务必带 `--no-replace`；若 409 already_reporting 勿顶掉同台租约，跳过 report 直接在 {work_dir} 编写、校验、commit 与 submit。"
        if parallel_mode
        else ""
    )
    snapshot_block = _format_prepared_snapshot_block(prepared_snapshot, work_dir, prechecked_branch)
    step1_text = (
        f"1. 【零冷启动：严禁重复 prepare，勿调 update_steps】{first_id} 冻结快照已在文末。{fastpass_note}"
        f"快检红线（409 关闭 / hard_flag / 无拆解开放猜想 / 超算力暴力验证 / 缺前置依赖），命中即顺延或简述退出（绝不报备/写代码）；\n"
        if snapshot_block
        else (
            f"1. 【先快检再 report，勿调 update_steps】对 {first_id} 跑 `prepare <ID> --problem {problem}` 查红线（409/hard_flag/无拆解开放猜想/超 16MiB 暴力验证/缺前置依赖）；{fastpass_note}"
            f"全命中红线直接说明退出（绝不报备/写代码）；\n"
        )
    )
    branch_text = (
        f"已在 {work_dir} 切好 `{prechecked_branch}`（禁重复 git fetch/checkout），直接"
        if prechecked_branch
        else f"在 {work_dir} 从 origin/main（{get_git_prewarm_hint()}）切专用分支（缺文件才轻量 `git fetch --no-tags origin main`），"
    )
    return (
        f"研究台 {problem} 新候选：{id_list}。\n"
        f"工作目录：{work_dir} | 官方 CLI：{CLI_SCRIPT}（GOLDBACH_SITE={site}，均带 `--problem {problem}`）。请极速攻关：\n"
        f"{step1_text}"
        f"2. 确认可行后运行 `report <ID> --problem {problem}{' --no-replace' if parallel_mode else ''}` 获取 lease_id，每 60s `renew-report`；{pending_skip_note}{parallel_report_note}\n"
        f"3. {branch_text}编写无 sorry、无新增公理的 Lean 4 证明（目标 `.lean` 尚未创建前勿先 `read_file`，直接 `write_file`），优先精简 Mathlib 导入"
        f"（速查：`Mathlib.Basic.Real.Basic`、`Mathlib.Data.Finset.Card/Union/Powerset/Range`、`Mathlib.Algebra.BigOperators.Group.Finset.Basic`、`Mathlib.Algebra.Order.BigOperators.Group.Finset`、"
        f"`Mathlib.Data.Nat.Factorization.Basic`、`Mathlib.NumberTheory.ArithmeticFunction.Misc`、`Mathlib.Data.ZMod.Basic`、`Mathlib.Data.Nat.Totient`、`Mathlib.Tactic.Linarith/Ring`；"
        f"非必要勿 `import Mathlib`，勿用已废弃的 `Mathlib.Data.Real.Basic`）；\n"
        f"{grh_guidance_block}"
        f"   【防超时拆分+批量修错】超 ~80 行证明须按子目标拆为顶层 `private lemma`（纯实数参数与 `Real.log`/`Nat` 隔离，少用裸 `nlinarith`/`linarith`，尽量 `linarith [h1, h2]`）；"
        f"编译报错时先通读全部报错，**一次性定位并批量修复所有同类/多处错误后再编译**，避免改一行等一次编译的无效往返；\n"
        f"   【单命令校验+直传】写完后用**单条 PowerShell 命令**串联 `python {FAST_CHECK_SCRIPT} <证明文件绝对路径>` 与成功后的提交直传："
        f"`if ($LASTEXITCODE -eq 0) {{ git add ...; git commit -m \"Prove <ID>\"; python {CLI_SCRIPT} submit --problem {problem} --gap <ID> --model {submit_model} --harness antigravity --harness-version unknown }}`（无需 `lake build`）；\n"
        f"4. 直传后先输出 `[STATUS_WAIT_START | <ID>]`，再在同一提交跑 `status --problem {problem} --gap <ID> --wait`（最多等 {wait_min_desc}，新题或排队时监控器可提前移交后台核验）；\n"
        f"5. 严禁在 ACCEPTED 前 `git push` 或开 PR！\n"
        f"6. 末行固定格式：[RESULT: ACCEPTED | <ID> | points=<分>] / [RESULT: CLOSED | <ID> | 409 task_closed] / [RESULT: SUPERSEDED | <ID>] / [RESULT: REJECTED | <ID> | <原因>] / [RESULT: SKIPPED | <ID> | <原因>]"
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


_STREAM_WAIT_MARKER_RE = re.compile(r"\[STATUS_WAIT_START\s*\|\s*([^\]\s|]+)\]")
_STREAM_WAIT_CMD_RE = re.compile(r"goldbach_cli\.py[^\n]*\bstatus\b[^\n]*--wait")
_STREAM_WAIT_GAP_RE = re.compile(r"--gap\s+(L-[a-zA-Z0-9_-]+)")
_OUTCOME_RESULT_RE = re.compile(r"\[RESULT:\s*([A-Z_]+)\s*\|\s*([^\]\n]+)\]")
_OUTCOME_ACCEPTED_RE = re.compile(r"accepted\s*\(accepted\)|\[leck\]\s*accepted|权威核验（\*{0,2}accepted\*{0,2}）|最终状态.*accepted")
_OUTCOME_PTS_RE = re.compile(r"锁定积分[^\d]{0,8}(\d+)|points[_ ]?locked[^\d]{0,8}(\d+)")
_OUTCOME_REJECTED_RE = re.compile(r"\brejected\b|核验失败|核验未通过")
_DETAIL_POINTS_RE = re.compile(
    r"(?:points\s*=\s*|[\"']?points_locked[\"']?\s*[:=]\s*|锁定积分\s*[:=：]?\s*[`\*]*|锁定分值\s*[:=：]?\s*[`\*]*|\+)(\d+)",
    flags=re.IGNORECASE,
)


def stream_agy_output_to_log(
    lines_iter: Any,
    fh: Any,
    *,
    on_status_wait: Callable[[str], None] | None = None,
    on_locked_points: Callable[[int], None] | None = None,
    usage_out: dict[str, int] | None = None,
) -> None:
    """实时消费 agy stream-json（含合并 stderr），转为可读步骤日志并节流 flush 落盘。"""
    in_agent_text = False
    streamed_text_len = 0
    last_step_sig: dict[int, tuple[str, str]] = {}
    step_usages: dict[int, dict[str, int]] = {}
    result_usage: dict[str, int] = {}
    text_window = ""
    wait_signaled = False
    last_locked_pts: int | None = None
    last_flush_mono = time.monotonic()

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
        if m := _STREAM_WAIT_MARKER_RE.search(text_window):
            wait_signaled = True
            on_status_wait(m.group(1).strip())
        elif _STREAM_WAIT_CMD_RE.search(chunk):
            wait_signaled = True
            mg = _STREAM_WAIT_GAP_RE.search(chunk)
            on_status_wait(mg.group(1).strip() if mg else "")

    def _ensure_newline() -> None:
        nonlocal in_agent_text
        if in_agent_text:
            fh.write("\n")
            in_agent_text = False

    def _write_meta(tag: str, text: str) -> None:
        nonlocal last_flush_mono
        _ensure_newline()
        fh.write(f"[{now_str()}] [{tag}] {text}\n")
        fh.flush()
        last_flush_mono = time.monotonic()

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
            raw_sidx = step.get("step_index")
            try:
                step_idx = int(raw_sidx) if raw_sidx is not None and not isinstance(raw_sidx, bool) else -1
            except (TypeError, ValueError):
                step_idx = -1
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
                    now_m = time.monotonic()
                    if "\n" in text_delta or (now_m - last_flush_mono) >= 0.25:
                        fh.flush()
                        last_flush_mono = now_m
                    _check_wait_signal(text_delta)
                elif state == "DONE":
                    _ensure_newline()
                    fh.flush()
                    last_flush_mono = time.monotonic()
                continue
            detail = _extract_step_detail(step) or (text_delta.strip().replace("\n", " ")[:180] if isinstance(text_delta, str) else "")
            if detail:
                _check_wait_signal(detail)
            sig = (state, detail)
            if last_step_sig.get(step_idx) == sig:
                continue
            last_step_sig[step_idx] = sig
            dur_val = _safe_float_val(step.get("duration_seconds"))
            dur_str = f" {dur_val:.1f}s" if dur_val is not None and state == "DONE" else ""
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
                last_flush_mono = time.monotonic()
            dur_val = _safe_float_val(res.get("duration_seconds"))
            dur_str = f"{dur_val:.1f}s" if dur_val is not None else "?"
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
    """精确识别平台提交频率限制（429 network_submission_limit / submit-direct 429），避免把大模型 API 429 误判为待补交。"""
    low = (text or "").lower()
    if "network_submission_limit" in low or "submit-direct failed (429)" in low:
        return True
    for raw_ln in low.splitlines():
        if ("(429)" in raw_ln or "http 429" in raw_ln or "status 429" in raw_ln) and any(
            k in raw_ln for k in ("submit-direct", "submission_limit", "desk submit", "goldbach_cli.py submit")
        ):
            return True
    return False


def preserve_rate_limited_proof(work_dir: Path, task_id: str) -> dict[str, str]:
    """在槽位释放前保全 429 限流任务的 Lean 成品：自动本地 commit、校验相对 origin/main 确有改动并创建持久分支 resubmit/<task_id>（严禁 git push）。"""
    safe_branch = f"resubmit/{task_id}"
    with _GIT_WORKTREE_LOCK:
        if not (work_dir / ".git").exists():
            return {"branch_name": safe_branch, "commit_sha": "", "source_branch": "", "error": "工作区非 Git 仓库"}
        _cleanup_stale_index_lock(work_dir, stale_after_seconds=5.0)
        cur_br_proc = _run_cmd(["git", "-C", str(work_dir), "rev-parse", "--abbrev-ref", "HEAD"], timeout=15)
        source_branch = cur_br_proc.stdout.strip() if cur_br_proc.returncode == 0 else ""

        # 检查是否有未提交的 Lean 证明文件改动，若有则自动本地 add + commit 保底
        st_proc = _run_cmd(["git", "-C", str(work_dir), "status", "--porcelain", "--", "lean/Conjectures"], timeout=20)
        if st_proc.returncode == 0 and st_proc.stdout.strip():
            add_p = _run_cmd(["git", "-C", str(work_dir), "add", "--", "lean/Conjectures"], timeout=20)
            if add_p.returncode != 0:
                return {
                    "branch_name": safe_branch,
                    "commit_sha": "",
                    "source_branch": source_branch,
                    "error": f"git add 失败: {(add_p.stderr or add_p.stdout).strip()[:120]}",
                }
            cm_p = _run_cmd(
                ["git", "-C", str(work_dir), "commit", "-m", f"Preserve proof for {task_id} (429 retry)"],
                timeout=30,
            )
            if cm_p.returncode != 0:
                return {
                    "branch_name": safe_branch,
                    "commit_sha": "",
                    "source_branch": source_branch,
                    "error": f"git commit 失败: {(cm_p.stderr or cm_p.stdout).strip()[:120]}",
                }

        # 校验相对 origin/main 确有本地新增提交，避免把未完成空分支误入待补交槽
        ahead_p = _run_cmd(["git", "-C", str(work_dir), "rev-list", "--count", "origin/main..HEAD"], timeout=15)
        ahead_n = _safe_int_val(ahead_p.stdout.strip()) if ahead_p.returncode == 0 else None
        if ahead_n is not None and ahead_n <= 0:
            return {
                "branch_name": safe_branch,
                "commit_sha": "",
                "source_branch": source_branch,
                "error": "未检测到相对 origin/main 的新增证明提交",
            }

        sha_proc = _run_cmd(["git", "-C", str(work_dir), "rev-parse", "HEAD"], timeout=15)
        commit_sha = sha_proc.stdout.strip() if sha_proc.returncode == 0 else ""
        if commit_sha:
            # 创建/更新本地持久分支指向该 commit，防止槽位切走或 GC 回收
            br_p = _run_cmd(["git", "-C", str(WORK_DIR), "branch", "-f", safe_branch, commit_sha], timeout=20)
            if br_p.returncode != 0:
                log(f"[429补交] 警告：创建持久分支 {safe_branch} 失败: {(br_p.stderr or br_p.stdout).strip()[:120]}")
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
    print_timeout_minutes: int = 25,
    timeout_tier_label: str = "",
) -> tuple[str, str]:
    """解析 agy 最终完成状态，返回 (简短状态标签, 一行中文说明)。"""
    meta = outcome_meta or {}
    term_reason = meta.get("terminated_reason")
    submitted_gid = str(meta.get("submitted_gap_id") or (task_ids[0] if task_ids else ""))
    receipt_path = meta.get("receipt_path")

    # 0. 超时/抢占/手动终止/在途熔断/后台核验让位时优先返回确定归类（毫秒级短路，不触发 CLI 查询）
    if term_reason == "handoff_bg_verify":
        return "HANDOFF_BG_VERIFY", f"{submitted_gid} 已让位并移交后台静默核验（耗时 {elapsed_s:.0f}s）"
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

    if m_res := _OUTCOME_RESULT_RE.findall(log_text):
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
    if _OUTCOME_ACCEPTED_RE.search(low):
        pts_m = _OUTCOME_PTS_RE.search(low)
        pts_str = f"（+{pts_m.group(1) or pts_m.group(2)} 分）" if pts_m else ""
        return "ACCEPTED", f"权威核验通过{pts_str}（耗时 {elapsed_s:.0f}s） | {summary}"
    if "superseded" in low:
        return "SUPERSEDED", f"已被更早提交抢先通过（耗时 {elapsed_s:.0f}s） | {summary}"
    if _OUTCOME_REJECTED_RE.search(low):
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
        timeout_threshold = max(60, int(print_timeout_minutes) * 60 - 10)
        if "timeout" in low or "timed out" in low or elapsed_s >= timeout_threshold:
            tier_part = f"（{print_timeout_minutes}m·{timeout_tier_label}）" if timeout_tier_label else f"（{print_timeout_minutes}m）"
            return "TIMEOUT", f"达到分级超时上限{tier_part}自动止损（exit={rc}，耗时 {elapsed_s:.0f}s） | {summary}"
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
        m = _DETAIL_POINTS_RE.search(detail)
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
    allow_zero_expected_points: bool = False,
    min_expected_points: int = 0,
    enforce_points_gate: bool = True,
    prepared_snapshot: dict[str, Any] | None = None,
    candidate_points: int | None = None,
    expected_points: int | None = None,
    raw_points: int | None = None,
    multiplier: float | None = None,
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
        precheck_intercepted = False
        expected_tid = f"{problem}:{lead_id}"
        proc: subprocess.Popen[str] | None = None
        t_start = time.monotonic()
        try:
            started_wall_ts = time.time()
            # Python 层 0-token 前置熔断（冷却表 -> 官网只读实时待核验接口 -> v3 show 预期实得分）
            eff_exp_pts = expected_points
            eff_raw_pts = raw_points if isinstance(raw_points, int) else candidate_points
            eff_mult = multiplier
            if not allow_pending:
                cd_rem, cd_pv, _cd_src = get_pending_cooldown_remaining(problem, lead_id)
                if cd_rem > 0.0:
                    log(
                        f"[前置熔断] [{problem}] {lead_id} 处于待核验短期冷却期"
                        f"（剩余 {int(round(cd_rem))}s，此前 pending_verifications={cd_pv}），已 0-token 拦截免重复派发"
                    )
                    precheck_intercepted = True
                    finish_summary = (
                        f" [槽位 #{slot_idx}]" if parallel_mode else "",
                        "SKIPPED",
                        f"派发前 0-token 拦截：待核验冷却中（剩余 {int(round(cd_rem))}s，pending={cd_pv}）",
                        "",
                        time.monotonic() - t_start,
                        eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points,
                    )
                    return
                pub_live = fetch_public_task_live_status(problem, lead_id, site)
                if isinstance(pub_live, dict):
                    st_pub = str(pub_live.get("status") or "").strip().lower()
                    if pub_live.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES:
                        log(f"[前置熔断] [{problem}] {lead_id} 已关闭或已通过（官网实时 status={st_pub or 'proved'}），已 0-token 拦截免启动模型")
                        precheck_intercepted = True
                        finish_summary = (
                            f" [槽位 #{slot_idx}]" if parallel_mode else "",
                            "CLOSED",
                            f"派发前 0-token 检测到已关闭（status={st_pub or 'proved'}）",
                            "",
                            time.monotonic() - t_start,
                            eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points,
                        )
                        return
                    pv_pub = _safe_int_val(pub_live.get("pending_verifications"))
                    if pv_pub is not None and pv_pub > 0:
                        record_pending_cooldown(problem, lead_id, pv_pub, source="precheck_public_api")
                        log(f"[前置熔断] [{problem}] {lead_id} 已有 {pv_pub} 份待核验（官网实时接口），已 0-token 拦截并进入 5 分钟冷却")
                        precheck_intercepted = True
                        finish_summary = (
                            f" [槽位 #{slot_idx}]" if parallel_mode else "",
                            "SKIPPED",
                            f"派发前 0-token 拦截：已有 {pv_pub} 份待核验（已入 5 分钟冷却）",
                            "",
                            time.monotonic() - t_start,
                            eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points,
                        )
                        return
                    if _has_hard_flag(pub_live):
                        hf_desc = _format_hard_flag_reason(pub_live)
                        log(f"[前置熔断] [{problem}] {lead_id} 带有 hard_flag 超难题标记{('（' + hf_desc + '）') if hf_desc else ''}，已 0-token 拦截免启动模型")
                        precheck_intercepted = True
                        finish_summary = (
                            f" [槽位 #{slot_idx}]" if parallel_mode else "",
                            "SKIPPED",
                            "派发前 0-token 拦截：已标记超难题(hard_flag)",
                            "",
                            time.monotonic() - t_start,
                            eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points,
                        )
                        return

            # 复核 v3 show（命中 18s 缓存零开销）
            pre_v3 = fetch_v3_task_preview(lead_id, site)
            if isinstance(pre_v3, dict):
                if pre_v3.get("expected_points") is not None:
                    eff_exp_pts = pre_v3.get("expected_points")
                if pre_v3.get("raw_points") is not None:
                    eff_raw_pts = pre_v3.get("raw_points")
                if pre_v3.get("multiplier") is not None:
                    eff_mult = pre_v3.get("multiplier")
                st_v3 = str(pre_v3.get("status") or "").strip().lower()
                if pre_v3.get("proved") is True or st_v3 in _CLOSED_TASK_STATUSES:
                    log(f"[前置熔断] [{problem}] {lead_id} 已关闭或已通过（status={st_v3 or 'proved'}），已 0-token 拦截免启动模型")
                    precheck_intercepted = True
                    finish_summary = (f" [槽位 #{slot_idx}]" if parallel_mode else "", "CLOSED", f"派发前 0-token 检测到已关闭（status={st_v3 or 'proved'}）", "", time.monotonic() - t_start, eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points)
                    return
                if _has_hard_flag(pre_v3):
                    hf_desc = _format_hard_flag_reason(pre_v3)
                    log(f"[前置熔断] [{problem}] {lead_id} 带有 hard_flag 超难题标记{('（' + hf_desc + '）') if hf_desc else ''}，已 0-token 拦截免启动模型")
                    precheck_intercepted = True
                    finish_summary = (f" [槽位 #{slot_idx}]" if parallel_mode else "", "SKIPPED", f"派发前 0-token 拦截：已标记超难题(hard_flag)", "", time.monotonic() - t_start, eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points)
                    return
                if pre_v3.get("challenge_only"):
                    log(f"[前置熔断] [{problem}] {lead_id} 为开放挑战题(challenge_only)，已 0-token 拦截免启动模型")
                    precheck_intercepted = True
                    finish_summary = (f" [槽位 #{slot_idx}]" if parallel_mode else "", "SKIPPED", "派发前 0-token 拦截：开放挑战题(challenge_only)", "", time.monotonic() - t_start, eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points)
                    return
                if not allow_pending:
                    pv_v3 = _safe_int_val(pre_v3.get("pending_verifications"))
                    if pv_v3 is not None and pv_v3 > 0:
                        record_pending_cooldown(problem, lead_id, pv_v3, source="precheck_v3")
                        log(f"[前置熔断] [{problem}] {lead_id} 已有 {pv_v3} 份待核验，已 0-token 拦截并进入 5 分钟冷却")
                        precheck_intercepted = True
                        finish_summary = (f" [槽位 #{slot_idx}]" if parallel_mode else "", "SKIPPED", f"派发前 0-token 拦截：已有 {pv_v3} 份待核验（已入 5 分钟冷却）", "", time.monotonic() - t_start, eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points)
                        return
                if enforce_points_gate:
                    ok_gate, gate_reason = evaluate_expected_points_gate(
                        eff_exp_pts,
                        eff_raw_pts,
                        eff_mult,
                        allow_zero_expected_points=allow_zero_expected_points,
                        min_expected_points=min_expected_points,
                    )
                    if not ok_gate:
                        log(f"[前置熔断] [{problem}] {lead_id} {gate_reason}，已 0-token 拦截免启动模型")
                        precheck_intercepted = True
                        finish_summary = (f" [槽位 #{slot_idx}]" if parallel_mode else "", "SKIPPED", f"派发前 0-token 拦截：{gate_reason}", "", time.monotonic() - t_start, eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points)
                        return

            if guard.is_slot_stopping_or_gone(slot_idx, expected_tid):
                precheck_intercepted = True
                finish_summary = (f" [槽位 #{slot_idx}]" if parallel_mode else "", "TERMINATED", f"{lead_id} 在启动前已被终止或释放", "", time.monotonic() - t_start, eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points)
                return

            if parallel_mode:
                prechecked_branch = f"proof/{lead_id}"
                work_dir = prepare_slot_worktree(slot_idx, branch_name=prechecked_branch)
            if guard.is_slot_stopping_or_gone(slot_idx, expected_tid):
                precheck_intercepted = True
                finish_summary = (f" [槽位 #{slot_idx}]" if parallel_mode else "", "TERMINATED", f"{lead_id} 在工作区就绪后已被终止或释放", "", time.monotonic() - t_start, eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points)
                return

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
                candidate_points=eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points,
                expected_points=eff_exp_pts,
                raw_points=eff_raw_pts,
                multiplier=eff_mult,
            )
            grh_info = assess_grh_applicability(
                {"id": lead_id, "problem": problem, "fastpass_difficulty_tag": fastpass_difficulty_tag},
                prepared_snapshot,
            )
            timeout_min, timeout_tier = resolve_task_print_timeout_minutes(fastpass_difficulty_tag, grh_info)
            prompt = build_attack_prompt(
                task_ids, problem, site, work_dir=work_dir, parallel_mode=parallel_mode,
                wait_timeout_seconds=wait_timeout_seconds, submit_model=submit_model,
                fastpass_difficulty_tag=fastpass_difficulty_tag, allow_pending=allow_pending,
                prepared_snapshot=prepared_snapshot, prechecked_branch=prechecked_branch,
                grh_assessment=grh_info,
            )
            slot_desc = f" [槽位 #{slot_idx} | {work_dir.name}]" if parallel_mode else ""
            fast_desc = f" [{fastpass_difficulty_tag}直通]" if fastpass_difficulty_tag else ""
            grh_desc = " [GRH可用]" if (grh_info.get("grh_applicable") and grh_info.get("grh_prebuilt_ready")) else ""
            log(f"启动 agy 自动攻关{slot_desc}{fast_desc}{grh_desc} [{problem}] {lead_id} (model={format_agy_model_label(agy_model, agy_effort)}, timeout={timeout_min}m/{timeout_tier})，日志输出至: {log_file}")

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
            agy_cmd.extend(["--dangerously-skip-permissions", "--output-format", "stream-json", "--print-timeout", f"{timeout_min}m", "-p", prompt])

            if guard.is_slot_stopping_or_gone(slot_idx, expected_tid):
                precheck_intercepted = True
                finish_summary = (slot_desc, "TERMINATED", f"{lead_id} 在拉起模型前已被终止或释放", "", time.monotonic() - t_start, eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points)
                return

            with log_file.open("w", encoding="utf-8") as fh:
                proc = subprocess.Popen(
                    agy_cmd, cwd=str(SCRIPT_DIR), env=build_cli_env(site, work_dir=work_dir),
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    text=True, encoding="utf-8", errors="replace", bufsize=1,
                    **_hidden_subprocess_kwargs(),
                )
                if not guard.bind_process_if_active(slot_idx, proc, expected_task_id=expected_tid, work_dir=work_dir):
                    _kill_proc_tree_fast(proc)
                    finish_summary = (slot_desc, "TERMINATED", f"{lead_id} 槽位已终止或释放，已立即回收子进程", "", time.monotonic() - t_start, eff_exp_pts if isinstance(eff_exp_pts, int) else candidate_points)
                    return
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
            # 后台核验让位毫秒级短路：绝不阻塞查收据，立即释放槽位给排队新题
            if outcome_meta.get("terminated_reason") == "handoff_bg_verify":
                return

            status_tag, detail = summarize_agy_outcome(
                problem, task_ids, rc, log_file, site, elapsed_s, work_dir=work_dir,
                outcome_meta=outcome_meta, wait_timeout_seconds=wait_timeout_seconds,
                print_timeout_minutes=timeout_min, timeout_tier_label=timeout_tier,
            )
            # 若 agy 执行期 report 或后台巡检因 pending_verifications > 0 触发熔断，立即写入 5 分钟短期冷却表
            if status_tag in ("SKIPPED", "PREEMPTED"):
                pv_hit = extract_pending_verifications_from_text(detail)
                if pv_hit is None and log_file.exists():
                    try:
                        tail_txt = log_file.read_text(encoding="utf-8", errors="replace")[-1600:]
                        pv_hit = extract_pending_verifications_from_text(tail_txt)
                    except OSError:
                        pv_hit = None
                if pv_hit is not None and pv_hit > 0:
                    record_pending_cooldown(problem, lead_id, pv_hit, source="agy_report")
                    log(
                        f"[待核验冷却] [{problem}] {lead_id} 触发 pending_verifications={pv_hit} 熔断，"
                        f"已加入 {int(PENDING_COOLDOWN_SECONDS // 60)} 分钟短期冷却（防重复拉起）。"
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
                    if preserved.get("commit_sha"):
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
                    else:
                        log(f"[429补交] [{problem}] {lead_id} 未检测到有效本地证明提交（{preserved.get('error') or '无新增 commit'}），已跳过入待补交槽。")
                except Exception as exc_rl:
                    log(f"[429补交] 保全 [{problem}] {lead_id} 成品异常（忽略）: {exc_rl}")
            # 保留未结案收据快照（用于 WAIT_TIMEOUT 后 0-Token 持久化低频持续追踪最终裁决）
            pending_receipt_payload: dict[str, Any] | None = None
            if status_tag == "WAIT_TIMEOUT":
                rp = outcome_meta.get("receipt_path")
                if not isinstance(rp, Path) or not rp.is_file():
                    rec_fb = find_uploaded_submission_receipt(work_dir, set(task_ids), t_start_wall)
                    if rec_fb is not None and isinstance(rec_fb.get("receipt_path"), Path):
                        rp = rec_fb["receipt_path"]
                if isinstance(rp, Path) and rp.is_file():
                    try:
                        parsed_r = json.loads(rp.read_text(encoding="utf-8", errors="replace"))
                        if isinstance(parsed_r, dict) and parsed_r.get("token"):
                            pending_receipt_payload = {
                                "receipt_state": parsed_r,
                                "receipt_path": str(rp),
                                "submission_id": str(outcome_meta.get("submission_id") or parsed_r.get("submission_id") or parsed_r.get("id") or ""),
                                "site": site,
                                "submitted_ts": float(outcome_meta.get("wait_started_wall_ts") or time.time()),
                            }
                    except (OSError, ValueError):
                        pending_receipt_payload = None

            finish_summary = (slot_desc, status_tag, detail, format_agy_token_usage(run_usage), elapsed_s, final_pts, pending_receipt_payload)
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
            if proc is not None:
                try:
                    if proc.poll() is None:
                        _kill_proc_tree_fast(proc)
                except Exception:
                    pass
                if proc.stdout is not None:
                    try:
                        proc.stdout.close()
                    except Exception:
                        pass
            # 优先毫秒级释放槽位，确保新题抢占与溢出接力零延迟；额度查询放在独立后台线程异步输出
            release_reason = guard.release(slot_idx, expected_task_id=expected_tid)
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
                f_slot_desc, f_status_tag, f_detail, f_usage_str, f_elapsed_s, f_final_pts = finish_summary[:6]
                f_pending_receipt = finish_summary[6] if len(finish_summary) > 6 else None
                eff_log_name = "" if (precheck_intercepted and not log_file.exists()) else log_file.name
                if on_task_finished is not None:
                    try:
                        rec_payload: dict[str, Any] = {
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
                            "log_file": eff_log_name,
                        }
                        if isinstance(f_pending_receipt, dict):
                            rec_payload["_pending_receipt"] = f_pending_receipt
                        on_task_finished(rec_payload)
                    except Exception:
                        pass

                if precheck_intercepted:
                    log(
                        f"agy 任务结束{f_slot_desc} [{problem}] {lead_id} | 状态={f_status_tag} | {f_detail}（0 Token）"
                    )
                else:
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
    parser.add_argument("--interval", type=int, default=60, help="轮询间隔（秒，最低 10），默认 60")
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
    parser.add_argument("--no-low-point-research", dest="allow_low_point_research", action="store_false", default=True, help="禁止放行低分可做研究级题目（默认按方案 A 开启放行）")
    parser.add_argument("--research-max-dim-l", type=int, default=DEFAULT_RESEARCH_MAX_DIM_L, help=f"低分可做研究级题的 battle_rating.dims.L 上限（默认 {DEFAULT_RESEARCH_MAX_DIM_L}，0 表示不限）")
    parser.add_argument("--allow-target", action="store_true", help="预筛时放行 role=target 的终极总目标")
    parser.add_argument("--allow-pending", action="store_true", help="允许攻关已有 pending_verifications > 0 的题目（默认严格跳过并熔断）")
    parser.add_argument("--allow-zero-expected-points", action="store_true", help="允许放行折算后预期实得 0 分的题目（默认 0-token 跳过）")
    parser.add_argument("--min-expected-points", type=int, default=0, help="最低预期实得分门槛（默认 0 表示不设额外高门槛）")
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
    # catalogue 直连模式下复用单条 HTTPS Keep-Alive 长连接按序快速扫完，遇首个 429 立即中止本轮余下台避免连续撞墙
    if args.mode == "catalogue" and _CATALOGUE_FAST_CLIENT.can_use_direct(args.site):
        for prob in problems:
            try:
                results[prob] = fetch_poll_snapshot(
                    args.mode,
                    prob,
                    args.limit,
                    args.max_points,
                    args.include_conjectures,
                    args.site,
                    allow_pending=bool(getattr(args, "allow_pending", False)),
                )
            except Exception as exc:
                err_msg = str(exc)
                errors[prob] = err_msg
                if "429" in err_msg:
                    break
        return results, errors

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
        "allow_low_point_research": True,
        "research_max_dim_l": DEFAULT_RESEARCH_MAX_DIM_L,
        "allow_target": False,
        "allow_pending": False,
        "allow_zero_expected_points": False,
        "min_expected_points": 0,
        "notify_only": False,
        "no_popup": False,
    }


def config_from_cli_args(args: argparse.Namespace) -> dict[str, Any]:
    cfg = default_engine_config()
    cfg.update({
        "problems": parse_problems(args),
        "mode": args.mode,
        "limit": args.limit,
        "interval": max(10, int(args.interval)),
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
        "allow_low_point_research": bool(getattr(args, "allow_low_point_research", True)),
        "research_max_dim_l": max(0, min(100, int(getattr(args, "research_max_dim_l", DEFAULT_RESEARCH_MAX_DIM_L)))),
        "allow_target": bool(args.allow_target),
        "allow_pending": bool(args.allow_pending),
        "allow_zero_expected_points": bool(getattr(args, "allow_zero_expected_points", False)),
        "min_expected_points": max(0, int(getattr(args, "min_expected_points", 0) or 0)),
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
            merged[k] = _parse_int_range(k, v, 10, 86400)
        elif k == "max_points":
            merged[k] = _parse_int_range(k, v, 0, 100000)
        elif k == "min_expected_points":
            merged[k] = _parse_int_range(k, v, 0, 100000)
        elif k == "research_max_dim_l":
            merged[k] = _parse_int_range(k, v, 0, 100)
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


_STATS_STATUS_KEY_MAP: dict[str, str] = {
    "ACCEPTED": "accepted",
    "SUPERSEDED": "superseded",
    "CLOSED": "closed",
    "SKIPPED": "skipped",
    "REJECTED": "rejected",
    "PREEMPTED": "preempted",
    "WAIT_TIMEOUT": "wait_timeout",
    "TERMINATED": "terminated",
    "RATE_LIMITED": "rate_limited",
}
_STATS_NUMERIC_KEYS: tuple[str, ...] = (
    "total_runs",
    "accepted",
    "superseded",
    "closed",
    "skipped",
    "rejected",
    "preempted",
    "wait_timeout",
    "terminated",
    "rate_limited",
    "error",
    "total_points",
    "total_tokens",
    "input_tokens",
    "output_tokens",
    "thinking_tokens",
    "cache_read_tokens",
)


def _empty_stats_dict(started_at: str = "") -> dict[str, Any]:
    out: dict[str, Any] = {"started_at": started_at}
    for k in _STATS_NUMERIC_KEYS:
        out[k] = 0
    return out


def _record_status_to_stat_key(status: Any) -> str:
    tag = str(status or "").strip().upper()
    return _STATS_STATUS_KEY_MAP.get(tag, "error")


def _parse_history_record_ts(record: dict[str, Any]) -> float | None:
    fts = record.get("finished_ts")
    if isinstance(fts, (int, float)) and not isinstance(fts, bool) and float(fts) > 0:
        return float(fts)
    fat = str(record.get("finished_at") or "").strip()
    if fat:
        try:
            return datetime.strptime(fat[:19], "%Y-%m-%d %H:%M:%S").timestamp()
        except ValueError:
            pass
    return None


def _apply_record_to_stats(stats: dict[str, Any], record: dict[str, Any], *, sign: int = 1) -> None:
    """将单条历史战报累加（sign=+1）或扣除（sign=-1）到统计字典，保持与原有战绩口径 100% 一致。"""
    if not isinstance(record, dict):
        return
    step = 1 if sign >= 0 else -1
    tag = str(record.get("status") or "").strip().upper()
    stat_key = _record_status_to_stat_key(tag)
    usage = record.get("usage") if isinstance(record.get("usage"), dict) else {}
    pts = record.get("points")

    stats["total_runs"] = max(0, int(stats.get("total_runs") or 0) + step)
    stats[stat_key] = max(0, int(stats.get(stat_key) or 0) + step)
    if tag == "ACCEPTED" and isinstance(pts, (int, float)) and not isinstance(pts, bool) and pts > 0:
        stats["total_points"] = max(0, int(stats.get("total_points") or 0) + step * int(round(pts)))
    stats["total_tokens"] = max(0, int(stats.get("total_tokens") or 0) + step * int(usage.get("total") or 0))
    stats["input_tokens"] = max(0, int(stats.get("input_tokens") or 0) + step * int(usage.get("input") or 0))
    stats["output_tokens"] = max(0, int(stats.get("output_tokens") or 0) + step * int(usage.get("output") or 0))
    stats["thinking_tokens"] = max(0, int(stats.get("thinking_tokens") or 0) + step * int(usage.get("thinking") or 0))
    stats["cache_read_tokens"] = max(0, int(stats.get("cache_read_tokens") or 0) + step * int(usage.get("cache_read") or 0))


def _merge_stats_dicts(base: dict[str, Any], extra: dict[str, Any], *, started_at: str = "") -> dict[str, Any]:
    out = _empty_stats_dict(started_at or str(base.get("started_at") or ""))
    for k in _STATS_NUMERIC_KEYS:
        out[k] = max(0, int(base.get(k) or 0) + int(extra.get(k) or 0))
    return out


def load_stats_archive(path: Path = STATS_ARCHIVE_FILE) -> dict[str, Any]:
    """加载超出历史最大条数裁剪前归档的累计战绩基数（文件不存在或损坏时安全回退全 0）。"""
    out = _empty_stats_dict("")
    if not path.is_file():
        return out
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        src = data.get("stats") if isinstance(data, dict) and isinstance(data.get("stats"), dict) else (data if isinstance(data, dict) else {})
        if isinstance(src, dict):
            for k in _STATS_NUMERIC_KEYS:
                v = src.get(k)
                if isinstance(v, (int, float)) and not isinstance(v, bool):
                    out[k] = max(0, int(v))
    except Exception as exc:
        log(f"警告：读取历史战绩归档基数 {path.name} 失败，将使用空基数（{exc}）")
    return out


def save_stats_archive(stats: dict[str, Any], path: Path = STATS_ARCHIVE_FILE) -> None:
    try:
        clean = {k: max(0, int(stats.get(k) or 0)) for k in _STATS_NUMERIC_KEYS}
        _atomic_write_json(path, {"updated_at": now_str(), "stats": clean})
    except Exception as exc:
        log(f"警告：保存历史战绩归档基数 {path.name} 失败: {exc}")


def _compute_pending_receipt_next_interval(age_seconds: float) -> float:
    """渐进退避轮询间隔：前 30 分钟每 2 分钟，30m~2h 每 5 分钟，2h~12h 每 10 分钟。"""
    if age_seconds < 1800.0:
        return 120.0
    if age_seconds < 7200.0:
        return 300.0
    return 600.0


def load_pending_receipts(path: Path = PENDING_RECEIPTS_FILE) -> dict[str, dict[str, Any]]:
    """加载持久化的 WAIT_TIMEOUT 未结案收据（自动过滤无效或已超 12h 归档上限的条目）。"""
    out: dict[str, dict[str, Any]] = {}
    if not path.is_file():
        return out
    now_ts = time.time()
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        items = data.get("items") if isinstance(data, dict) else (data if isinstance(data, list) else [])
        if isinstance(items, list):
            for raw in items[:PENDING_RECEIPT_MAX_ITEMS]:
                if not isinstance(raw, dict):
                    continue
                prob = str(raw.get("problem") or "").strip()
                tid = str(raw.get("task_id") or "").strip()
                rstate = raw.get("receipt_state")
                if not prob or not tid or not isinstance(rstate, dict) or not rstate.get("token"):
                    continue
                sub_ts = float(raw.get("submitted_ts") or now_ts)
                if (now_ts - sub_ts) >= PENDING_RECEIPT_MAX_AGE_SECONDS:
                    continue
                key = str(raw.get("key") or f"{prob}:{tid}")
                out[key] = {
                    "key": key,
                    "history_id": str(raw.get("history_id") or ""),
                    "problem": prob,
                    "task_id": tid,
                    "submission_id": str(raw.get("submission_id") or rstate.get("submission_id") or ""),
                    "receipt_state": dict(rstate),
                    "receipt_path": str(raw.get("receipt_path") or ""),
                    "site": str(raw.get("site") or DEFAULT_SITE),
                    "slot": int(raw.get("slot") or 0),
                    "points": raw.get("points") if isinstance(raw.get("points"), int) else None,
                    "submitted_ts": sub_ts,
                    "next_check_ts": float(raw.get("next_check_ts") or now_ts),
                    "last_check_ts": float(raw.get("last_check_ts") or 0.0),
                    "check_count": int(raw.get("check_count") or 0),
                    "created_at": str(raw.get("created_at") or now_str()),
                }
    except Exception as exc:
        log(f"警告：读取未结案收据持久化 {path.name} 失败，将使用空队列（{exc}）")
    return out


def save_pending_receipts(items_map: dict[str, dict[str, Any]], path: Path = PENDING_RECEIPTS_FILE) -> None:
    try:
        items = list(items_map.values())[-PENDING_RECEIPT_MAX_ITEMS:]
        _atomic_write_json(path, {"updated_at": now_str(), "count": len(items), "items": items})
    except Exception as exc:
        log(f"警告：保存未结案收据 {path.name} 失败: {exc}")


def load_rule_sentinel_state(path: Path = RULE_SENTINEL_FILE) -> dict[str, Any]:
    """加载平台规则变动哨兵快照与前端提醒状态。"""
    default_state: dict[str, Any] = {
        "snapshot": {},
        "active_alert": None,
        "dismissed_alert_id": "",
        "last_checked_at": "",
        "last_checked_ts": 0.0,
    }
    if not path.is_file():
        return default_state
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            return {
                "snapshot": dict(data.get("snapshot") or {}) if isinstance(data.get("snapshot"), dict) else {},
                "active_alert": dict(data["active_alert"]) if isinstance(data.get("active_alert"), dict) else None,
                "dismissed_alert_id": str(data.get("dismissed_alert_id") or ""),
                "last_checked_at": str(data.get("last_checked_at") or ""),
                "last_checked_ts": float(data.get("last_checked_ts") or 0.0),
            }
    except Exception as exc:
        log(f"警告：读取平台规则哨兵状态 {path.name} 失败（{exc}）")
    return default_state


def save_rule_sentinel_state(state: dict[str, Any], path: Path = RULE_SENTINEL_FILE) -> None:
    try:
        _atomic_write_json(path, {
            "updated_at": now_str(),
            "snapshot": state.get("snapshot") or {},
            "active_alert": state.get("active_alert"),
            "dismissed_alert_id": str(state.get("dismissed_alert_id") or ""),
            "last_checked_at": str(state.get("last_checked_at") or ""),
            "last_checked_ts": float(state.get("last_checked_ts") or 0.0),
        })
    except Exception as exc:
        log(f"警告：保存平台规则哨兵状态 {path.name} 失败: {exc}")


def _summarize_scoring_tiers_snapshot(cfg: dict[str, Any]) -> dict[str, Any]:
    """提取 scoring-tiers 的可比对轻量结构（过滤动态噪声，保留 enabled/exempt 与各档核心系数）。"""
    tiers_summary: list[dict[str, Any]] = []
    for raw in (cfg.get("tiers") or []):
        if not isinstance(raw, dict):
            continue
        tiers_summary.append({
            "name": str(raw.get("name") or raw.get("label") or "").strip(),
            "min_user_points": _safe_int_val(raw.get("min_user_points") if "min_user_points" in raw else raw.get("min_points")) or 0,
            "min_full_task_points": _safe_int_val(raw.get("min_full_task_points") if "min_full_task_points" in raw else raw.get("full_credit_threshold")) or 0,
            "multiplier": round(float(_safe_float_val(raw.get("multiplier")) if _safe_float_val(raw.get("multiplier")) is not None else 1.0), 4),
            "zero_below_task_points": _safe_int_val(raw.get("zero_below_task_points")) or 0,
        })
    tiers_summary.sort(key=lambda x: x["min_user_points"])
    return {
        "enabled": bool(cfg.get("enabled", True)),
        "exempt_refute": bool(cfg.get("exempt_refute", False)),
        "exempt_cut": bool(cfg.get("exempt_cut", True)),
        "tiers": tiers_summary,
    }


def diff_rule_sentinel_snapshots(old_snap: dict[str, Any], new_snap: dict[str, Any]) -> list[str]:
    """比对前后两份平台规则快照，返回人类可读的变更条目列表（空列表表示无实质变化）。"""
    if not old_snap or not new_snap:
        return []
    changes: list[str] = []
    old_st = old_snap.get("scoring_tiers") if isinstance(old_snap.get("scoring_tiers"), dict) else {}
    new_st = new_snap.get("scoring_tiers") if isinstance(new_snap.get("scoring_tiers"), dict) else {}
    if old_st and new_st:
        if old_st.get("enabled") != new_st.get("enabled"):
            changes.append(f"分段打折开关 enabled: {old_st.get('enabled')} → {new_st.get('enabled')}")
        if old_st.get("exempt_refute") != new_st.get("exempt_refute"):
            changes.append(f"证伪豁免 exempt_refute: {old_st.get('exempt_refute')} → {new_st.get('exempt_refute')}")
        if old_st.get("exempt_cut") != new_st.get("exempt_cut"):
            changes.append(f"拆题豁免 exempt_cut: {old_st.get('exempt_cut')} → {new_st.get('exempt_cut')}")
        old_tiers = old_st.get("tiers") if isinstance(old_st.get("tiers"), list) else []
        new_tiers = new_st.get("tiers") if isinstance(new_st.get("tiers"), list) else []
        if old_tiers != new_tiers:
            old_map = {t.get("min_user_points"): t for t in old_tiers if isinstance(t, dict)}
            new_map = {t.get("min_user_points"): t for t in new_tiers if isinstance(t, dict)}
            all_keys = sorted(set(old_map.keys()) | set(new_map.keys()), key=lambda x: int(x or 0))
            tier_diffs: list[str] = []
            for k in all_keys:
                ot = old_map.get(k)
                nt = new_map.get(k)
                if ot == nt:
                    continue
                if ot is None and nt is not None:
                    tier_diffs.append(f"新增档位 {nt.get('name')}(≥{k}分, 系数{nt.get('multiplier')})")
                elif nt is None and ot is not None:
                    tier_diffs.append(f"移除档位 {ot.get('name')}(≥{k}分)")
                elif ot is not None and nt is not None:
                    sub_d: list[str] = []
                    if ot.get("multiplier") != nt.get("multiplier"):
                        sub_d.append(f"系数 {ot.get('multiplier')}→{nt.get('multiplier')}")
                    if ot.get("min_full_task_points") != nt.get("min_full_task_points"):
                        sub_d.append(f"全额门槛 {ot.get('min_full_task_points')}→{nt.get('min_full_task_points')}")
                    if ot.get("zero_below_task_points") != nt.get("zero_below_task_points"):
                        sub_d.append(f"归零线 {ot.get('zero_below_task_points')}→{nt.get('zero_below_task_points')}")
                    if sub_d:
                        tier_diffs.append(f"{nt.get('name') or ot.get('name')}: {', '.join(sub_d)}")
            if tier_diffs:
                changes.append("档位规则变动：" + "；".join(tier_diffs))
            else:
                changes.append(f"档位配置已更新（{len(old_tiers)} 档 → {len(new_tiers)} 档）")

    old_fields = old_snap.get("public_task_fields")
    new_fields = new_snap.get("public_task_fields")
    if isinstance(old_fields, list) and old_fields and isinstance(new_fields, list) and new_fields:
        old_set = set(old_fields)
        new_set = set(new_fields)
        added = sorted(new_set - old_set)
        removed = sorted(old_set - new_set)
        if added or removed:
            parts: list[str] = []
            if added:
                parts.append(f"新增 {', '.join(added)}")
            if removed:
                parts.append(f"缺失 {', '.join(removed)}")
            changes.append(f"公开任务接口字段变动：{'；'.join(parts)}")
    return changes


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
        }, compact=True)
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
        stats_archive_path: Path = STATS_ARCHIVE_FILE,
        pending_receipts_path: Path = PENDING_RECEIPTS_FILE,
        rule_sentinel_path: Path = RULE_SENTINEL_FILE,
        state_path: Path = STATE_FILE,
        lock_path: Path = LOCK_FILE,
        rate_state_path: Path = RATE_STATE_FILE,
        overflow_queue_path: Path = OVERFLOW_QUEUE_FILE,
        hourly_accept_limit: int = DEFAULT_HOURLY_ACCEPT_LIMIT,
    ) -> None:
        self._persist_config = persist_config
        self._config_path = config_path
        self._history_path = history_path
        self._stats_archive_path = stats_archive_path
        self._pending_receipts_path = pending_receipts_path
        self._rule_sentinel_path = rule_sentinel_path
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
        self._worker_lifecycle_lock = threading.Lock()
        self._status = "stopped"  # stopped | running | paused | stopping
        self._scanning = False
        self._next_scan_mono: float | None = None
        self._manual_scan_requested = False
        self._desk_rotate_cursor: int = 0
        self._last_housekeeping_mono: float = 0.0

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
        self._watch_pool_lock = threading.Lock()
        self._watch_pool: OrderedDict[tuple[str, str], dict[str, Any]] = OrderedDict()
        self._known_proved_count_by_problem: dict[str, int] = {}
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
        self._history_io_lock = threading.Lock()
        self._history: list[dict[str, Any]] = load_history_records(self._history_path)
        self._rate_lock = threading.Lock()
        self._resubmit_exec_lock = threading.Lock()
        self._active_aux_procs_lock = threading.Lock()
        self._active_aux_procs: set[subprocess.Popen[Any]] = set()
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
        self._github_lock = threading.Lock()
        self._github_op_lock = threading.Lock()
        self._github_state: dict[str, Any] = default_github_state_dict()
        self._github_login_flow: dict[str, Any] = default_github_login_flow_dict()
        self._github_login_proc: subprocess.Popen[str] | None = None
        self._github_login_thread: threading.Thread | None = None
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
        self._started_wall_ts = time.time()
        self._session_stats: dict[str, Any] = _empty_stats_dict(self._started_wall)
        self._stats_archive: dict[str, Any] = load_stats_archive(self._stats_archive_path)
        self._session_record_ids: set[str] = set()

        self._handoff_lock = threading.Lock()
        self._bg_verify_lock = threading.Lock()
        self._bg_verifications: dict[tuple[str, str], dict[str, Any]] = {}
        self._bg_verify_stop = threading.Event()
        self._bg_verify_wake = threading.Event()
        self._bg_verify_thread: threading.Thread | None = None

        self._pending_receipts_lock = threading.Lock()
        self._pending_receipts: dict[str, dict[str, Any]] = load_pending_receipts(self._pending_receipts_path)

        self._rule_sentinel_lock = threading.Lock()
        self._rule_sentinel_state: dict[str, Any] = load_rule_sentinel_state(self._rule_sentinel_path)
        self._last_rule_sentinel_mono: float = 0.0

        self.guard = AgyConcurrencyGuard(
            lock_path,
            max_slots=self._effective_slots(),
            on_state_change=self._on_guard_state_changed,
            on_slot_waiting=self._on_slot_entered_waiting,
        )
        _CATALOGUE_FAST_CLIENT.set_throttle_alert_callback(self._on_catalogue_throttle_warning)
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

    def _persist_stats_archive_locked(self) -> None:
        if self._persist_config or self._stats_archive_path != STATS_ARCHIVE_FILE:
            save_stats_archive(self._stats_archive, self._stats_archive_path)

    def _compute_stats_scopes(self, *, now_ts: float | None = None) -> dict[str, dict[str, Any]]:
        """同时聚合三组战绩统计口径：session（本次启动）、7d（近 7 天）、all（归档基数 + 全量历史）。"""
        cur = time.time() if now_ts is None else float(now_ts)
        cutoff_7d = cur - 7.0 * 86400.0
        with self._history_lock:
            hist_snap = list(self._history)
        with self._stats_lock:
            session_copy = dict(self._session_stats)
            archive_copy = dict(self._stats_archive)

        stats_7d = _empty_stats_dict("")
        stats_hist = _empty_stats_dict("")
        for rec in hist_snap:
            _apply_record_to_stats(stats_hist, rec, sign=1)
            rts = _parse_history_record_ts(rec)
            if rts is not None and rts >= cutoff_7d:
                _apply_record_to_stats(stats_7d, rec, sign=1)
        stats_all = _merge_stats_dicts(archive_copy, stats_hist, started_at="")
        return {
            "session": session_copy,
            "7d": stats_7d,
            "all": stats_all,
        }

    def _record_task_finished(self, record: dict[str, Any]) -> None:
        clean_record = dict(record)
        pending_receipt = clean_record.pop("_pending_receipt", None)

        dropped_records: list[dict[str, Any]] = []
        with self._history_io_lock:
            with self._history_lock:
                self._history.insert(0, clean_record)
                if len(self._history) > MAX_HISTORY_ITEMS:
                    dropped_records = self._history[MAX_HISTORY_ITEMS:]
                    del self._history[MAX_HISTORY_ITEMS:]
                snapshot = list(self._history)
            if dropped_records:
                with self._stats_lock:
                    for old_rec in dropped_records:
                        _apply_record_to_stats(self._stats_archive, old_rec, sign=1)
                    self._persist_stats_archive_locked()
            save_history_records(snapshot, self._history_path)

        tag = str(clean_record.get("status") or "").upper()
        rec_id = str(clean_record.get("id") or "")
        with self._stats_lock:
            _apply_record_to_stats(self._session_stats, clean_record, sign=1)
            if rec_id:
                self._session_record_ids.add(rec_id)
                if len(self._session_record_ids) > 2000:
                    self._session_record_ids.clear()

        if tag == "WAIT_TIMEOUT" and isinstance(pending_receipt, dict):
            self._register_pending_receipt(clean_record, pending_receipt)

        stats_scopes = self._compute_stats_scopes()
        stats_copy = dict(stats_scopes["session"])

        if tag == "ACCEPTED":
            fts = clean_record.get("finished_ts")
            self._record_accept_timestamp(float(fts) if isinstance(fts, (int, float)) else time.time())
            self.refresh_user_tier_profile_async(force=True)
        elif tag in ("SKIPPED", "PREEMPTED"):
            rec_prob = str(clean_record.get("problem") or "").strip()
            rec_tid = str(clean_record.get("task_id") or "").strip()
            rec_detail = str(clean_record.get("detail") or "")
            if rec_prob and rec_tid and _classify_watch_pool_skip_reason(rec_detail) == "pending":
                self._maybe_add_to_watch_pool(rec_prob, rec_tid, rec_detail)
        self.events.publish("history", {
            "record": clean_record,
            "stats": stats_copy,
            "stats_scopes": stats_scopes,
        })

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
            allow_zero_expected_points=bool(cfg.get("allow_zero_expected_points", False)),
            min_expected_points=int(cfg.get("min_expected_points", 0) or 0),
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
        with self._worker_lifecycle_lock:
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
                wait_start = float(entry.get("wait_started_wall_ts") or 0.0)
                win_sec = max(60.0, deadline_ts - wait_start) if wait_start > 0 else float(self.get_wait_timeout() or DEFAULT_WAIT_TIMEOUT_SECONDS)
                win_min = max(1, int(round(win_sec / 60.0)))
                verdict_tag = "WAIT_TIMEOUT"
                verdict_detail = f"后台静默核验满 {win_min} 分钟窗口仍未出最终裁决，已结束跟踪（平台 CI 将继续处理）"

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
            rec_out: dict[str, Any] = {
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
            }
            if verdict_tag == "WAIT_TIMEOUT":
                r_st = done_entry.get("receipt_state")
                if isinstance(r_st, dict) and r_st.get("token"):
                    r_p = done_entry.get("receipt_path")
                    rec_out["_pending_receipt"] = {
                        "receipt_state": dict(r_st),
                        "receipt_path": str(r_p) if isinstance(r_p, Path) else str(r_p or ""),
                        "submission_id": sid,
                        "site": str(done_entry.get("site") or DEFAULT_SITE),
                        "submitted_ts": float(done_entry.get("wait_started_wall_ts") or cur_ts),
                    }
            self._record_task_finished(rec_out)
            self.events.publish("state", {"bg_verifications": self._get_bg_verifications_snapshot(cur_ts)})
            settled += 1
        return settled

    def _persist_pending_receipts_locked(self) -> None:
        if self._persist_config or self._pending_receipts_path != PENDING_RECEIPTS_FILE:
            save_pending_receipts(self._pending_receipts, self._pending_receipts_path)

    def _get_pending_receipts_snapshot(self, now_ts: float | None = None) -> list[dict[str, Any]]:
        cur = time.time() if now_ts is None else float(now_ts)
        rows: list[dict[str, Any]] = []
        with self._pending_receipts_lock:
            for item in self._pending_receipts.values():
                sub_ts = float(item.get("submitted_ts") or cur)
                nxt_ts = float(item.get("next_check_ts") or cur)
                rows.append({
                    "problem": str(item.get("problem") or ""),
                    "task_id": str(item.get("task_id") or ""),
                    "submission_id": str(item.get("submission_id") or ""),
                    "points": item.get("points"),
                    "age_seconds": round(max(0.0, cur - sub_ts), 1),
                    "next_check_in": round(max(0.0, nxt_ts - cur), 1),
                    "check_count": int(item.get("check_count") or 0),
                    "created_at": str(item.get("created_at") or ""),
                })
        rows.sort(key=lambda x: x["age_seconds"])
        return rows

    def _register_pending_receipt(self, history_record: dict[str, Any], receipt_payload: dict[str, Any]) -> bool:
        """将 WAIT_TIMEOUT 未结案收据转入 0-Token 持久化低频追踪队列（前30m每2m / 30m~2h每5m / 2~12h每10m）。"""
        rstate = receipt_payload.get("receipt_state")
        if not isinstance(rstate, dict) or not rstate.get("token"):
            return False
        prob = str(history_record.get("problem") or "").strip()
        tid = str(history_record.get("task_id") or "").strip()
        if not prob or not tid:
            return False
        now_ts = time.time()
        sub_ts = float(receipt_payload.get("submitted_ts") or now_ts)
        if (now_ts - sub_ts) >= PENDING_RECEIPT_MAX_AGE_SECONDS:
            return False
        key = f"{prob}:{tid}"
        next_iv = _compute_pending_receipt_next_interval(max(0.0, now_ts - sub_ts))
        entry = {
            "key": key,
            "history_id": str(history_record.get("id") or ""),
            "problem": prob,
            "task_id": tid,
            "submission_id": str(receipt_payload.get("submission_id") or rstate.get("submission_id") or ""),
            "receipt_state": dict(rstate),
            "receipt_path": str(receipt_payload.get("receipt_path") or ""),
            "site": str(receipt_payload.get("site") or self.get_config().get("site") or DEFAULT_SITE),
            "slot": int(history_record.get("slot") or 0),
            "points": history_record.get("points") if isinstance(history_record.get("points"), int) else None,
            "submitted_ts": sub_ts,
            "next_check_ts": now_ts + next_iv,
            "last_check_ts": now_ts,
            "check_count": 0,
            "created_at": now_str(),
        }
        with self._pending_receipts_lock:
            self._pending_receipts[key] = entry
            while len(self._pending_receipts) > PENDING_RECEIPT_MAX_ITEMS:
                oldest_k = min(self._pending_receipts.items(), key=lambda kv: float(kv[1].get("submitted_ts") or 0.0))[0]
                self._pending_receipts.pop(oldest_k, None)
            self._persist_pending_receipts_locked()
        self._ensure_bg_verify_worker_started()
        self._bg_verify_wake.set()
        sid_disp = f" (sid={entry['submission_id'][:10]})" if entry["submission_id"] else ""
        log(f"[后台追踪] [{prob}] {tid}{sid_disp} 已转入 0-Token 持久化低频追踪（最长 12 小时，自动追回终态并回写战报）。")
        self.events.publish("state", {"pending_receipts": self._get_pending_receipts_snapshot(now_ts)})
        return True

    def _recover_history_record_verdict(
        self,
        *,
        history_id: str,
        problem: str,
        task_id: str,
        new_status: str,
        new_points: int | None,
        verdict_detail: str,
        submission_id: str = "",
        settled_ts: float | None = None,
    ) -> dict[str, Any] | None:
        """追回真实终态后原地更新历史战报记录、重算多周期统计并广播 SSE。"""
        cur_ts = time.time() if settled_ts is None else float(settled_ts)
        updated_rec: dict[str, Any] | None = None
        old_rec_copy: dict[str, Any] | None = None
        found_in_history = False

        with self._history_io_lock:
            with self._history_lock:
                target_idx: int | None = None
                if history_id:
                    for i, rec in enumerate(self._history):
                        if str(rec.get("id") or "") == history_id:
                            target_idx = i
                            break
                if target_idx is None:
                    for i, rec in enumerate(self._history):
                        if (
                            str(rec.get("problem") or "") == problem
                            and str(rec.get("task_id") or "") == task_id
                            and str(rec.get("status") or "").upper() == "WAIT_TIMEOUT"
                        ):
                            target_idx = i
                            break
                if target_idx is not None:
                    found_in_history = True
                    rec = self._history[target_idx]
                    old_rec_copy = dict(rec)
                    old_status = str(rec.get("status") or "WAIT_TIMEOUT").upper()
                    rec["status"] = new_status
                    if isinstance(new_points, int):
                        rec["points"] = new_points
                    rec["recovered_from"] = old_status
                    rec["settled_at"] = now_str()
                    sid_part = f"，sid={submission_id[:10]}" if submission_id else ""
                    rec["detail"] = f"后台追回终态：{task_id} 已由 {old_status} 更新为 {new_status}（{verdict_detail}{sid_part}）"
                    updated_rec = dict(rec)
                snapshot = list(self._history)
            if found_in_history:
                save_history_records(snapshot, self._history_path)

        with self._stats_lock:
            if found_in_history and old_rec_copy is not None and updated_rec is not None:
                rec_id = str(updated_rec.get("id") or "")
                rec_ts = _parse_history_record_ts(old_rec_copy)
                in_session = (rec_id and rec_id in self._session_record_ids) or (
                    rec_ts is not None and rec_ts >= self._started_wall_ts
                )
                if in_session:
                    _apply_record_to_stats(self._session_stats, old_rec_copy, sign=-1)
                    _apply_record_to_stats(self._session_stats, updated_rec, sign=1)
            else:
                # 极少数情况：原 WAIT_TIMEOUT 记录已被裁剪进归档基数，原地修正归档基数中的终态与积分
                old_key = _record_status_to_stat_key("WAIT_TIMEOUT")
                new_key = _record_status_to_stat_key(new_status)
                if int(self._stats_archive.get(old_key) or 0) > 0:
                    self._stats_archive[old_key] = int(self._stats_archive[old_key]) - 1
                    self._stats_archive[new_key] = int(self._stats_archive.get(new_key) or 0) + 1
                    if new_status == "ACCEPTED" and isinstance(new_points, int) and new_points > 0:
                        self._stats_archive["total_points"] = int(self._stats_archive.get("total_points") or 0) + new_points
                    self._persist_stats_archive_locked()

        stats_scopes = self._compute_stats_scopes(now_ts=cur_ts)
        if new_status == "ACCEPTED":
            self._record_accept_timestamp(cur_ts)
            self.refresh_user_tier_profile_async(force=True)

        old_st_lbl = str((old_rec_copy or {}).get("status") or "WAIT_TIMEOUT").upper()
        pts_note = f"（实得积分={new_points}）" if isinstance(new_points, int) and new_status == "ACCEPTED" else ""
        log(f"[后台追踪] 后台追回终态：[{problem}] {task_id} 已由 {old_st_lbl} 更新为 {new_status}{pts_note} | {verdict_detail}")
        self.events.publish("history", {
            "record": updated_rec,
            "updated": True,
            "stats": dict(stats_scopes["session"]),
            "stats_scopes": stats_scopes,
        })
        return updated_rec

    def _run_pending_receipts_tick(self, *, now_ts: float | None = None, force: bool = False) -> int:
        """0-Token 持久化未结案收据低频渐进退避轮询：单轮最多查 3 条防 429，超 12 小时自动归档。"""
        if self._bg_verify_stop.is_set() or self.status == "stopping":
            return 0
        cur_ts = time.time() if now_ts is None else float(now_ts)
        with self._pending_receipts_lock:
            entries = list(self._pending_receipts.items())
        if not entries:
            return 0

        archived_keys: list[tuple[str, str, str]] = []
        due_keys: list[str] = []
        for key, item in entries:
            sub_ts = float(item.get("submitted_ts") or cur_ts)
            age_s = max(0.0, cur_ts - sub_ts)
            if age_s >= PENDING_RECEIPT_MAX_AGE_SECONDS:
                archived_keys.append((key, str(item.get("problem") or ""), str(item.get("task_id") or "")))
                continue
            nxt_ts = float(item.get("next_check_ts") or 0.0)
            if force or cur_ts >= nxt_ts:
                due_keys.append(key)

        if archived_keys:
            with self._pending_receipts_lock:
                for key, prob, tid in archived_keys:
                    if self._pending_receipts.pop(key, None) is not None:
                        log(f"[后台追踪] [{prob}] {tid} 已持续追踪满 12 小时仍未出终态，自动归档停止轮询。")
                self._persist_pending_receipts_locked()
            self.events.publish("state", {"pending_receipts": self._get_pending_receipts_snapshot(cur_ts)})

        if not due_keys:
            return 0

        # 优先检查最早到期项，单轮最多查询 PENDING_RECEIPT_MAX_PER_TICK 条严格防 429
        due_keys.sort(key=lambda k: float((self._pending_receipts.get(k) or {}).get("next_check_ts") or 0.0))
        batch_keys = due_keys[:PENDING_RECEIPT_MAX_PER_TICK]

        settled = 0
        changed = False
        for idx, key in enumerate(batch_keys):
            if self._bg_verify_stop.is_set() or self.status == "stopping":
                break
            if idx > 0:
                time.sleep(0.35)
            with self._pending_receipts_lock:
                entry = self._pending_receipts.get(key)
                if entry is None:
                    continue
                receipt_state = dict(entry.get("receipt_state") or {})
                site = str(entry.get("site") or DEFAULT_SITE)
                sub_ts = float(entry.get("submitted_ts") or cur_ts)

            info = query_receipt_state_once(receipt_state, site)
            check_now = time.time() if now_ts is None else float(now_ts)
            verdict_tag = ""
            verdict_detail = ""
            settled_pts: int | None = None

            if isinstance(info, dict):
                if isinstance(info.get("points"), int):
                    settled_pts = int(info["points"])
                st_val = str(info.get("state") or "").strip().lower()
                rel = str(info.get("release_reason") or "").strip().lower()
                if st_val == "accepted":
                    verdict_tag = "ACCEPTED"
                    verdict_detail = f"平台权威核验已通过，实得积分={settled_pts if settled_pts is not None else '?'}"
                elif st_val == "released" and rel == "superseded":
                    verdict_tag = "SUPERSEDED"
                    verdict_detail = "已被更早提交抢先通过（superseded）"
                elif st_val in ("rejected", "expired", "error", "released"):
                    verdict_tag = "REJECTED"
                    verdict_detail = f"核验未通过（state={st_val}{f', reason={rel}' if rel else ''}）"

            if verdict_tag:
                with self._pending_receipts_lock:
                    done = self._pending_receipts.pop(key, None)
                    self._persist_pending_receipts_locked()
                changed = True
                if done is not None:
                    final_pts = settled_pts if settled_pts is not None else done.get("points")
                    self._recover_history_record_verdict(
                        history_id=str(done.get("history_id") or ""),
                        problem=str(done.get("problem") or ""),
                        task_id=str(done.get("task_id") or ""),
                        new_status=verdict_tag,
                        new_points=final_pts if isinstance(final_pts, int) else None,
                        verdict_detail=verdict_detail,
                        submission_id=str(done.get("submission_id") or ""),
                        settled_ts=check_now,
                    )
                    settled += 1
            else:
                age_s = max(0.0, check_now - sub_ts)
                next_iv = _compute_pending_receipt_next_interval(age_s)
                with self._pending_receipts_lock:
                    cur_entry = self._pending_receipts.get(key)
                    if cur_entry is not None:
                        if isinstance(settled_pts, int):
                            cur_entry["points"] = settled_pts
                        cur_entry["last_check_ts"] = check_now
                        cur_entry["next_check_ts"] = check_now + next_iv
                        cur_entry["check_count"] = int(cur_entry.get("check_count") or 0) + 1
                        self._persist_pending_receipts_locked()
                        changed = True

        if changed:
            self.events.publish("state", {"pending_receipts": self._get_pending_receipts_snapshot(cur_ts)})
        return settled

    def _bg_verify_loop(self) -> None:
        while not self._bg_verify_stop.is_set():
            try:
                self._run_bg_verify_tick()
            except Exception as exc:
                log(f"[后台核验] 后台静默核验轮询异常（忽略）: {exc}")
            try:
                self._run_pending_receipts_tick()
            except Exception as exc:
                log(f"[后台追踪] 持久化收据低频追踪异常（忽略）: {exc}")
            self._bg_verify_wake.wait(timeout=DEFAULT_BG_VERIFY_POLL_INTERVAL)
            self._bg_verify_wake.clear()

    def get_active_rule_alert(self) -> dict[str, Any] | None:
        with self._rule_sentinel_lock:
            alert = self._rule_sentinel_state.get("active_alert")
            if not isinstance(alert, dict):
                return None
            if str(alert.get("id") or "") and str(alert.get("id")) == str(self._rule_sentinel_state.get("dismissed_alert_id") or ""):
                return None
            return dict(alert)

    def dismiss_rule_alert(self, alert_id: str | None = None) -> dict[str, Any]:
        with self._rule_sentinel_lock:
            cur = self._rule_sentinel_state.get("active_alert")
            target_id = str(alert_id or (cur.get("id") if isinstance(cur, dict) else "") or "").strip()
            if target_id:
                self._rule_sentinel_state["dismissed_alert_id"] = target_id
            if isinstance(cur, dict) and (not target_id or str(cur.get("id") or "") == target_id):
                self._rule_sentinel_state["active_alert"] = None
            if self._persist_config or self._rule_sentinel_path != RULE_SENTINEL_FILE:
                save_rule_sentinel_state(self._rule_sentinel_state, self._rule_sentinel_path)
        self.events.publish("state", {"rule_alert": None})
        return {"ok": True, "dismissed_id": target_id}

    def _publish_rule_or_throttle_alert(self, *, kind: str, title: str, changes: list[str]) -> dict[str, Any]:
        now_t = time.time()
        alert = {
            "id": f"{kind}_{int(now_t * 1000)}",
            "kind": kind,  # rule_change | rate_limit
            "title": title,
            "changes": list(changes),
            "summary": "；".join(changes),
            "detected_at": now_str(),
            "detected_ts": round(now_t, 3),
        }
        with self._rule_sentinel_lock:
            self._rule_sentinel_state["active_alert"] = alert
            if self._persist_config or self._rule_sentinel_path != RULE_SENTINEL_FILE:
                save_rule_sentinel_state(self._rule_sentinel_state, self._rule_sentinel_path)
        self.events.publish("state", {"rule_alert": dict(alert)})
        return alert

    def _on_catalogue_throttle_warning(self, hits: int, reason: str) -> None:
        msg = f"/api/catalogue-status 已连续触发 {hits} 次 429 或慢排队退避（{reason}），平台可能再次收紧了限流策略"
        log(f"[限流预警] {msg}！")
        self._publish_rule_or_throttle_alert(
            kind="rate_limit",
            title="平台限流突变预警",
            changes=[msg],
        )

    def check_platform_rules(self, *, force: bool = False) -> dict[str, Any]:
        """0-Token 平台规则变动哨兵（默认每 30 分钟低频执行一次，不占 /api/catalogue-status 配额）。"""
        now_mono = time.monotonic()
        if not force and self._last_rule_sentinel_mono > 0.0 and (now_mono - self._last_rule_sentinel_mono) < RULE_SENTINEL_INTERVAL_SECONDS:
            return {"ok": True, "skipped": True, "changes": []}
        self._last_rule_sentinel_mono = now_mono

        cfg = self.get_config()
        site = str(cfg.get("site") or DEFAULT_SITE).strip().rstrip("/")
        login = str(self.get_github_snapshot().get("login") or "").strip()

        tiers_cfg = fetch_platform_scoring_tiers(site, login=login, force=True, timeout=10)
        if tiers_cfg.get("source") != "live_api":
            return {"ok": False, "error": "scoring-tiers 实时接口暂不可达", "changes": []}

        # 优先零额外请求复用最近观测到的公开任务接口字段；若尚无观测样本且已有历史题号则做 1 次轻量只读采样
        observed_fields = get_observed_public_task_schema_keys(site)
        if not observed_fields:
            sample_prob, sample_tid = "", ""
            with self._history_lock:
                for rec in self._history[:5]:
                    if rec.get("task_id"):
                        sample_prob = str(rec.get("problem") or "goldbach")
                        sample_tid = str(rec.get("task_id") or "")
                        break
            if sample_tid:
                fetch_public_task_live_status(sample_prob, sample_tid, site, force=False, timeout=6.0)
                observed_fields = get_observed_public_task_schema_keys(site)

        new_snap: dict[str, Any] = {
            "scoring_tiers": _summarize_scoring_tiers_snapshot(tiers_cfg),
        }
        if observed_fields:
            new_snap["public_task_fields"] = observed_fields

        now_t = time.time()
        with self._rule_sentinel_lock:
            old_snap = dict(self._rule_sentinel_state.get("snapshot") or {})
            if not observed_fields and isinstance(old_snap.get("public_task_fields"), list):
                new_snap["public_task_fields"] = list(old_snap["public_task_fields"])
            changes = diff_rule_sentinel_snapshots(old_snap, new_snap) if old_snap else []
            self._rule_sentinel_state["snapshot"] = new_snap
            self._rule_sentinel_state["last_checked_at"] = now_str()
            self._rule_sentinel_state["last_checked_ts"] = round(now_t, 3)
            if self._persist_config or self._rule_sentinel_path != RULE_SENTINEL_FILE:
                save_rule_sentinel_state(self._rule_sentinel_state, self._rule_sentinel_path)

        if changes:
            invalidate_v3_preview_cache()
            reset_cached_user_tier_profile()
            log(f"[规则变动] 检测到平台策略调整：{'；'.join(changes)}（已自动清空旧打折缓存并适配最新规则）")
            alert = self._publish_rule_or_throttle_alert(
                kind="rule_change",
                title="检测到平台规则变动",
                changes=changes,
            )
            self.refresh_user_tier_profile_async(force=True)
            return {"ok": True, "changed": True, "changes": changes, "alert": alert}
        return {"ok": True, "changed": False, "changes": []}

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
            skipped_slots: set[int] = set()
            while not self._stop_event.is_set() and self.status != "stopping":
                if not self._has_overflow_items():
                    break
                slot_ctx = self.guard.pick_waiting_slot_for_handoff(
                    preferred_slot=target_slot,
                    exclude_slots=skipped_slots,
                )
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

                # 若当前槽位尚未拿到含 token 的有效收据，跳过该槽位继续检查其他等待槽位（待落盘后由看门狗触发）
                if not prob or not gid or receipt_state is None:
                    skipped_slots.add(slot_idx)
                    continue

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
                    skipped_slots.add(slot_idx)
                    continue
                if not done_ev.wait(timeout=wait_release_s):
                    log(f"[后台核验] 警告：槽位 #{slot_idx} 让位退出超过 {wait_release_s:.0f}s，强制释放槽位锁并尝试接力。")
                    forced_reason = self.guard.release(slot_idx)
                    if forced_reason != "already_released":
                        threading.Thread(
                            target=self._on_slot_released,
                            args=(slot_idx, "handoff_bg_verify"),
                            daemon=True,
                            name=f"handoff-relay-{slot_idx}",
                        ).start()
                self._ensure_bg_verify_worker_started()
                self._bg_verify_wake.set()
                self.events.publish("state", {"bg_verifications": self._get_bg_verifications_snapshot()})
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
        """对单题执行按需轻量状态核查（优先零子进程官网只读接口，再兜底 prepare）；需移出/切断时返回 (tag, reason)，有效或网络异常返回 None。"""
        pub = fetch_public_task_live_status(problem, task_id, site)
        if isinstance(pub, dict):
            st_pub = str(pub.get("status") or "").strip().lower()
            if pub.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES:
                return ("CLOSED", f"已通过或关闭（status={st_pub or 'proved'}）")
            if not allow_pending:
                pv_pub = _safe_int_val(pub.get("pending_verifications"))
                if pv_pub is not None and pv_pub > 0:
                    if self_ids and MonitorEngine._is_submitted_by_self(pub, self_ids):
                        return None
                    record_pending_cooldown(problem, task_id, pv_pub, source="probe_public_api")
                    return ("PREEMPTED", f"已有待核验提交 pending={pv_pub}")
            return None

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
                record_pending_cooldown(problem, task_id, pv, source="probe_prepare")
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

        # 第 1 层：优先复用本轮扫描快照与 5 分钟冷却表，避免重复请求（不再按时间 TTL 淘汰活题）
        for prob, tid, _enq_mono in snapshot:
            if not prob or not tid:
                continue
            key = (prob, tid)
            if not allow_pending:
                cd_rem, cd_pv, _cd_src = get_pending_cooldown_remaining(prob, tid)
                if cd_rem > 0.0:
                    remove_reasons[key] = f"待核验冷却中（此前 pending={cd_pv}，剩余 {int(round(cd_rem))}s）"
                    continue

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
                        need_live_by_prob.setdefault(prob, []).append(tid)
                        continue
                    if tid not in all_ids and len(all_ids) < limit:
                        remove_reasons[key] = "已通过或关闭（已从开放任务池消失）"
                        continue
                    need_live_by_prob.setdefault(prob, []).append(tid)
                    continue

            need_live_by_prob.setdefault(prob, []).append(tid)

        # 第 3 层：按研究台最多发 1 次轻量 tasks 核查 + 官网只读单题待核验补查（单轮上限 20 题防突刺）
        public_probes_left = 20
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
                        if pv is None and public_probes_left > 0:
                            public_probes_left -= 1
                            pub_live = fetch_public_task_live_status(prob, tid, site)
                            if isinstance(pub_live, dict):
                                st_pub = str(pub_live.get("status") or "").strip().lower()
                                if pub_live.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES:
                                    remove_reasons[key] = f"已通过或关闭（status={st_pub or 'proved'}）"
                                    continue
                                pv = _safe_int_val(pub_live.get("pending_verifications"))
                        if pv is not None and pv > 0:
                            record_pending_cooldown(prob, tid, pv, source="overflow_patrol")
                            remove_reasons[key] = f"已有待核验提交 pending={pv}（已入 5 分钟冷却）"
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
                        if pv is None:
                            # 优先零子进程查官网只读实时接口（直接返回 pending_verifications / proved / claims_closed）
                            pub_live = fetch_public_task_live_status(prob, tid, site)
                            if isinstance(pub_live, dict):
                                st_pub = str(pub_live.get("status") or "").strip().lower()
                                if pub_live.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES:
                                    abort_targets[slot_idx] = (prob, tid, "CLOSED", f"题目已通过或关闭（status={st_pub or 'proved'}）")
                                    continue
                                pv = _safe_int_val(pub_live.get("pending_verifications"))
                        if pv is None:
                            # 兜底查 18s 缓存的 v3 show
                            v3_live = fetch_v3_task_preview(tid, site)
                            if isinstance(v3_live, dict):
                                v3_st = str(v3_live.get("status") or "").strip().lower()
                                if v3_live.get("proved") is True or v3_st in _CLOSED_TASK_STATUSES:
                                    abort_targets[slot_idx] = (prob, tid, "CLOSED", f"题目已通过或关闭（status={v3_st or 'proved'}）")
                                    continue
                                pv = _safe_int_val(v3_live.get("pending_verifications"))
                        if pv is not None and pv > 0 and not self._is_submitted_by_self(meta, self_ids):
                            record_pending_cooldown(prob, tid, pv, source="inflight_patrol")
                            abort_targets[slot_idx] = (prob, tid, "PREEMPTED", f"已被他人抢先提交（pending={pv}，已入 5 分钟冷却）")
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
                        if pv is None:
                            pub_live = fetch_public_task_live_status(prob, tid, site)
                            if isinstance(pub_live, dict):
                                st_pub = str(pub_live.get("status") or "").strip().lower()
                                if pub_live.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES:
                                    cancel_reasons[key] = f"题目已关闭（status={st_pub or 'proved'}）"
                                    continue
                                pv = _safe_int_val(pub_live.get("pending_verifications"))
                        if pv is not None and pv > 0 and not self._is_submitted_by_self(meta, self_ids):
                            record_pending_cooldown(prob, tid, pv, source="resubmit_patrol")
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

    def _run_tracked_aux_cmd(
        self,
        cmd: list[str],
        *,
        timeout: int,
        cwd: Path | None = None,
        env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        """运行受 shutdown() 托管的无黑框辅助子进程，超时或停机时立即树杀，防止孤儿残留。"""
        proc = subprocess.Popen(
            cmd,
            cwd=str(cwd) if cwd else None,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            **_hidden_subprocess_kwargs(),
        )
        with self._active_aux_procs_lock:
            self._active_aux_procs.add(proc)
        try:
            out, err = proc.communicate(timeout=timeout)
            return subprocess.CompletedProcess(cmd, proc.returncode, out or "", err or "")
        except subprocess.TimeoutExpired:
            _kill_proc_tree_fast(proc)
            try:
                proc.communicate(timeout=3)
            except Exception:
                pass
            raise
        finally:
            with self._active_aux_procs_lock:
                self._active_aux_procs.discard(proc)

    def _execute_zero_token_submit(self, entry: dict[str, Any]) -> tuple[str, str, int | None, dict[str, Any] | None]:
        """纯 Python + CLI 静默零 Token 补交（严禁调用 agy 或任何大模型，严禁 git push）；持 _resubmit_exec_lock 串行防 worktree 踩踏。"""
        prob = str(entry.get("problem") or "")
        tid = str(entry.get("task_id") or "")
        commit_sha = str(entry.get("commit_sha") or "")
        branch_name = str(entry.get("branch_name") or "")
        submit_model = str(entry.get("submit_model") or self.get_resolved_model().get("submit_model") or "gemini-4-neon")
        cfg = self.get_config()
        site = str(cfg.get("site") or DEFAULT_SITE)
        wait_timeout = max(60, int(cfg.get("wait_timeout") or DEFAULT_WAIT_TIMEOUT_SECONDS))
        env = build_cli_env(site)

        with self._resubmit_exec_lock:
            if self._resubmit_stop.is_set() or self.status == "stopping":
                return "ERROR", "引擎正在关闭，已取消补交", None, None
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
            sub_proc = self._run_tracked_aux_cmd(submit_cmd, timeout=90, cwd=wt_dir, env=env)
            combined = f"{sub_proc.stdout}\n{sub_proc.stderr}".strip()
            if sub_proc.returncode != 0:
                if _is_rate_limit_text(combined):
                    return "RATE_LIMITED", "429 network_submission_limit", None, None
                low = combined.lower()
                if "task_closed" in low or "(409)" in low:
                    return "CLOSED", "任务已被抢先关闭 (409 task_closed)", None, None
                first_err = next((ln.strip() for ln in (sub_proc.stderr or sub_proc.stdout).splitlines() if ln.strip()), f"exit={sub_proc.returncode}")
                return "ERROR", f"零 Token 补交失败：{first_err[:180]}", None, None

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
                st_proc = self._run_tracked_aux_cmd(status_cmd, timeout=min(wait_timeout, 600), cwd=wt_dir, env=env)
                st_text = f"{st_proc.stdout}\n{st_proc.stderr}"
            except subprocess.TimeoutExpired:
                st_text = ""

            receipt = find_uploaded_submission_receipt(wt_dir, {tid}, started_ts - 5.0)
            if receipt and isinstance(info := query_receipt_status_once(receipt["receipt_path"], site), dict):
                verdict = _format_platform_verdict(info, tid, max(1.0, time.time() - started_ts))
                if verdict:
                    pts_v = info.get("points") if isinstance(info.get("points"), int) else _extract_points_from_detail(verdict[1], entry.get("points"))
                    return verdict[0], f"[零Token补交] {verdict[1]}", pts_v, receipt

            low_st = st_text.lower()
            if "accepted" in low_st:
                pts_m = re.search(r"points[_ ]?locked[^\d]{0,8}(\d+)|points[^\d]{0,8}(\d+)", low_st)
                pts_val = int(pts_m.group(1) or pts_m.group(2)) if pts_m else (entry.get("points") if isinstance(entry.get("points"), int) else None)
                return "ACCEPTED", f"[零Token补交] {tid} 权威核验通过！（points={pts_val or '?'}）", pts_val, receipt
            if "superseded" in low_st:
                return "SUPERSEDED", f"[零Token补交] {tid} 已被更早提交抢先通过", None, receipt
            if "rejected" in low_st:
                return "REJECTED", f"[零Token补交] {tid} 权威核验未通过", None, receipt
            return "WAIT_TIMEOUT", f"[零Token补交] {tid} 已保密直传至平台 CI 核验（等待超时已交由后台继续核验）", None, receipt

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
                    if pv is None:
                        pub_live = fetch_public_task_live_status(prob, tid_clean, site)
                        if isinstance(pub_live, dict):
                            st_pub = str(pub_live.get("status") or "").strip().lower()
                            if pub_live.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES:
                                cancel_reason = f"题目已关闭（status={st_pub or 'proved'}）"
                            else:
                                pv = _safe_int_val(pub_live.get("pending_verifications"))
                    if not cancel_reason and pv is not None and pv > 0 and not self._is_submitted_by_self(meta, self_ids):
                        record_pending_cooldown(prob, tid_clean, pv, source="resubmit_precheck")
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
        receipt_info: dict[str, Any] | None = None
        try:
            status_tag, detail, pts_locked, receipt_info = self._execute_zero_token_submit(entry)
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

        # 瞬时网络/CLI 错误保留重试机会（最多 3 次指数退避 30s -> 60s -> 120s），避免单次波动永久丢稿
        if status_tag == "ERROR" and not (self._resubmit_stop.is_set() or self.status == "stopping"):
            err_attempts = int(entry.get("error_attempts") or 0) + 1
            if err_attempts < 3:
                backoff_s = 30 * (2 ** (err_attempts - 1))
                next_ts = time.time() + float(backoff_s)
                with self._rate_lock:
                    for item in self._resubmit_queue:
                        if str(item.get("problem")) == prob and str(item.get("task_id")) == tid_clean:
                            item["status"] = "cooldown"
                            item["attempts"] = int(item.get("attempts") or 0) + 1
                            item["error_attempts"] = err_attempts
                            item["next_retry_ts"] = next_ts
                            item["last_error"] = detail
                            break
                    self._persist_rate_state_locked()
                log(f"[429补交] [{prob}] {tid_clean} 遇瞬时错误（第 {err_attempts}/3 次），{backoff_s}s 后自动重试：{detail}")
                self.events.publish("state", {
                    "rate_limit": self.get_rate_limit_snapshot(),
                    "resubmit_queue": self._get_resubmit_snapshot(),
                })
                return {"ok": False, "retrying": True, "error": f"{detail}（{backoff_s}s 后重试）"}

        # WAIT_TIMEOUT 且已有含 token 的有效收据：转入后台静默核验池持续跟进最终裁决（不提前丢弃）
        if status_tag == "WAIT_TIMEOUT" and isinstance(receipt_info, dict) and isinstance(receipt_info.get("receipt_path"), Path):
            r_path = receipt_info["receipt_path"]
            receipt_state: dict[str, Any] | None = None
            try:
                parsed = json.loads(r_path.read_text(encoding="utf-8", errors="replace"))
                if isinstance(parsed, dict) and parsed.get("token"):
                    receipt_state = parsed
            except (OSError, ValueError):
                receipt_state = None
            if receipt_state is not None:
                _drop_entry(f"[429补交] [{prob}] {tid_clean} 已保密直传并转入后台静默核验池持续跟踪（耗时 {elapsed_s:.1f}s，0 Token）")
                now_wall = time.time()
                win_sec = float(int(cfg.get("wait_timeout") or 0) or DEFAULT_WAIT_TIMEOUT_SECONDS)
                with self._bg_verify_lock:
                    self._bg_verifications[(prob, tid_clean)] = {
                        "problem": prob,
                        "task_id": tid_clean,
                        "submission_id": str(receipt_info.get("submission_id") or ""),
                        "receipt_state": receipt_state,
                        "receipt_path": r_path,
                        "site": site,
                        "slot": 0,
                        "agy_model": str(entry.get("agy_model") or ""),
                        "agy_effort": str(entry.get("agy_effort") or ""),
                        "submit_model": str(entry.get("submit_model") or ""),
                        "points": pts_locked if isinstance(pts_locked, int) else entry.get("points"),
                        "listed_points": entry.get("points"),
                        "locked_points": pts_locked if isinstance(pts_locked, int) else None,
                        "started_wall_ts": now_wall - elapsed_s,
                        "wait_started_wall_ts": now_wall,
                        "deadline_wall_ts": now_wall + win_sec,
                        "log_file": str(entry.get("log_file") or ""),
                        "usage": {"total": 0, "input": 0, "output": 0, "thinking": 0, "cache_read": 0},
                        "handoff_at": now_str(),
                    }
                self._ensure_bg_verify_worker_started()
                self._bg_verify_wake.set()
                self.events.publish("state", {"bg_verifications": self._get_bg_verifications_snapshot(now_wall)})
                return {"ok": True, "status": "HANDOFF_BG_VERIFY", "message": "已上传并转入后台静默核验"}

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
        with self._worker_lifecycle_lock:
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

    def _run_periodic_housekeeping(self) -> None:
        """7×24h 周期轻量清理（每 30 分钟最多一次）：裁剪超出 500 份的旧单题日志与超 24h 旧收据文件。"""
        now_m = time.monotonic()
        if self._last_housekeeping_mono > 0.0 and (now_m - self._last_housekeeping_mono) < 1800.0:
            return
        self._last_housekeeping_mono = now_m
        try:
            if LOG_DIR.is_dir():
                log_files: list[tuple[float, Path]] = []
                for p in LOG_DIR.glob("*.log"):
                    try:
                        log_files.append((p.stat().st_mtime, p))
                    except OSError:
                        pass
                if len(log_files) > 500:
                    log_files.sort(key=lambda x: x[0], reverse=True)
                    for _, old_p in log_files[500:]:
                        try:
                            old_p.unlink(missing_ok=True)
                        except OSError:
                            pass
        except Exception:
            pass
        # 清理超过 24 小时的历史提交收据（保留仍在后台静默核验池与持久化追踪队列中的路径）
        try:
            with self._bg_verify_lock:
                keep_paths = {
                    str(e.get("receipt_path").resolve())
                    for e in self._bg_verifications.values()
                    if isinstance(e.get("receipt_path"), Path)
                }
            with self._pending_receipts_lock:
                for e in self._pending_receipts.values():
                    rp_s = str(e.get("receipt_path") or "").strip()
                    if rp_s:
                        try:
                            keep_paths.add(str(Path(rp_s).resolve()))
                        except OSError:
                            pass
            cutoff_wall = time.time() - 86400.0
            scan_dirs = [WORK_DIR]
            if WORKTREES_DIR.is_dir():
                for child in WORKTREES_DIR.iterdir():
                    if child.is_dir():
                        scan_dirs.append(child)
            for base_d in scan_dirs:
                if not base_d.is_dir():
                    continue
                for rp in base_d.glob(".goldbach-submission-*.json"):
                    try:
                        if str(rp.resolve()) in keep_paths:
                            continue
                        if rp.stat().st_mtime < cutoff_wall:
                            rp.unlink(missing_ok=True)
                    except OSError:
                        pass
        except Exception:
            pass

    def _run_background_patrol_tick(self, *, force: bool = False, now_ts: float | None = None) -> bool:
        """后台独立守护线程单次步进：每次先修剪 60 分钟滑动窗口、按 30 分钟节奏运行平台规则哨兵，再按需巡检在途/排队/待补交。"""
        if self._patrol_stop.is_set() or self.status == "stopping":
            return False
        self.prune_rate_window_and_publish(now_ts=now_ts)
        self._run_periodic_housekeeping()
        try:
            self.check_platform_rules(force=False)
        except Exception:
            pass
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
        with self._worker_lifecycle_lock:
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
                allow_low_point_research=bool(cfg.get("allow_low_point_research", True)),
                research_max_dim_l=int(cfg.get("research_max_dim_l", DEFAULT_RESEARCH_MAX_DIM_L)),
                allow_target=bool(cfg["allow_target"]),
                allow_pending=bool(cfg["allow_pending"]),
                max_points=int(cfg["max_points"]),
                live_points=item.get("points") if isinstance(item.get("points"), int) else None,
                allow_zero_expected_points=bool(cfg.get("allow_zero_expected_points", False)),
                min_expected_points=int(cfg.get("min_expected_points", 0) or 0),
            )
            if not ok:
                log(f"[接力跳过] [{prob}] {tid} | 原因: {reason}")
                continue
            snap = _build_prepare_snapshot(gap) if isinstance(gap, dict) else item.get("prepare_snapshot")
            fp_tag = (match_exact_fastpass_difficulty_tag(gap) or "") if isinstance(gap, dict) else str(item.get("fastpass_difficulty_tag") or "")
            pts = item.get("points") if isinstance(item.get("points"), int) else (gap.get("points_base") if isinstance(gap, dict) and isinstance(gap.get("points_base"), int) else None)
            exp_pts = gap.get("_expected_points") if isinstance(gap, dict) and isinstance(gap.get("_expected_points"), int) else (item.get("expected_points") if isinstance(item.get("expected_points"), int) else None)
            raw_pts = gap.get("_raw_points") if isinstance(gap, dict) and isinstance(gap.get("_raw_points"), int) else (item.get("raw_points") if isinstance(item.get("raw_points"), int) else pts)
            mult = gap.get("_multiplier") if isinstance(gap, dict) and isinstance(gap.get("_multiplier"), (int, float)) else (item.get("multiplier") if isinstance(item.get("multiplier"), (int, float)) else None)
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
                    expected_points=exp_pts,
                    raw_points=raw_pts,
                    multiplier=mult,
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
            grh_meta = c.get("grh_assessment") if isinstance(c.get("grh_assessment"), dict) else {}
            grh_label = " [GRH可用]" if (grh_meta.get("grh_applicable") and grh_meta.get("grh_prebuilt_ready")) else ""
            log(
                f"  - [{prob}] {c['id']}{f' [{fp_label}直通]' if fp_label else ''}{grh_label} "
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
                                expected_points=c.get("expected_points") if isinstance(c.get("expected_points"), int) else None,
                                raw_points=c.get("raw_points") if isinstance(c.get("raw_points"), int) else pts_map.get(tid),
                                multiplier=c.get("multiplier") if isinstance(c.get("multiplier"), (int, float)) else None,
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
                lead_c = passed[0]
                launched_single = launch_agy_worker(
                    self.agy_bin,
                    prob,
                    new_ids,
                    self.guard,
                    cfg["site"],
                    parallel_mode=False,
                    fastpass_difficulty_tag=fp_map.get(new_ids[0], ""),
                    prepared_snapshot=snap_map.get(new_ids[0]),
                    candidate_points=pts_map.get(new_ids[0]),
                    expected_points=lead_c.get("expected_points") if isinstance(lead_c.get("expected_points"), int) else None,
                    raw_points=lead_c.get("raw_points") if isinstance(lead_c.get("raw_points"), int) else pts_map.get(new_ids[0]),
                    multiplier=lead_c.get("multiplier") if isinstance(lead_c.get("multiplier"), (int, float)) else None,
                    on_slot_released=self._on_slot_released,
                    **common_kw,
                )
                if not launched_single and bool(cfg.get("overflow_enabled", True)):
                    ov_max = int(cfg.get("overflow_max_size", 0) or 0)
                    now_mono = time.monotonic()
                    now_ts = time.time()
                    enq_at = now_str()
                    enq_n = 0
                    with self._overflow_lock:
                        existing_keys = {(str(e["problem"]), str(e["item"]["id"])) for e in self._overflow_queue}
                        for c in passed:
                            k = (prob, str(c["id"]))
                            if k in existing_keys:
                                continue
                            if ov_max > 0 and len(self._overflow_queue) >= ov_max:
                                break
                            self._overflow_queue.append({
                                "problem": prob,
                                "item": c,
                                "enqueued_mono": now_mono,
                                "enqueued_ts": now_ts,
                                "enqueued_at": enq_at,
                            })
                            existing_keys.add(k)
                            enq_n += 1
                        if enq_n > 0:
                            self._persist_overflow_queue_locked()
                    if enq_n > 0:
                        self.events.publish("state", {"overflow_queue": self._get_overflow_snapshot()})
                        self._trigger_handoff_if_waiting_async("single_slot_enqueue")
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

    def _select_desks_for_scan_round(
        self,
        problems: list[str],
        mode: str,
        interval_seconds: int = 60,
    ) -> tuple[list[str], bool, float]:
        """按平台稳态限流（10 req/min、无延迟突发 2，客户端按 9 req/min & 桶 2 留余量）自适应计算本轮扫描研究台。

        返回 (本轮扫描研究台列表, 是否启用轮转分片, 若处于429/慢队列冷却时的剩余冷却秒数)。
        - interval=10s -> 1台/轮；interval>=15s -> 2台/轮（单轮 ~0.2~0.4s，彻底避免 Nginx 5~6s 排队）。
        - 高频核心台与当前活跃/排队台优先覆盖，冷门台按游标平滑轮转全覆盖，保证长期挂机零 429 与零慢排队。
        """
        if mode != "catalogue":
            return list(problems), False, 0.0

        avail_tokens, cooldown_rem = _CATALOGUE_FAST_CLIENT.available_tokens()
        if cooldown_rem > 0.0:
            return [], True, cooldown_rem

        steady_limit = max(1, min(CATALOGUE_SAFE_BATCH_LIMIT, int(max(10, int(interval_seconds)) * CATALOGUE_RATE_PER_SECOND)))
        # 若刚经历高频点击或启动，同时受当前实际令牌余量约束
        token_cap = max(1, int(avail_tokens + 1e-6)) if avail_tokens >= 1.0 else 0
        if token_cap <= 0:
            return [], True, max(1.0, (1.0 - avail_tokens) / CATALOGUE_RATE_PER_SECOND)

        with self._seen_lock:
            uninitialized = [p for p in problems if p not in self._seen_by_problem]
        if uninitialized:
            # 首次建立基线时可用完当前突发桶（最多 9 台），加快建基线且不撞 429
            init_limit = min(len(problems), CATALOGUE_SAFE_BATCH_LIMIT, token_cap)
            picked = uninitialized[:init_limit]
            if len(picked) < init_limit:
                for p in problems:
                    if p not in picked:
                        picked.append(p)
                        if len(picked) >= init_limit:
                            break
            return picked, len(picked) < len(problems), 0.0

        limit = min(steady_limit, token_cap)
        if len(problems) <= limit:
            return list(problems), False, 0.0

        # 收集当前有活跃槽位或排队题的研究台，确保它们每轮必扫
        busy_desks: set[str] = set()
        for s in self.guard.get_slots_snapshot(self.get_wait_timeout()):
            st_base = str(s.get("status") or "").split(":", 1)[0]
            if s.get("problem") and st_base in ("working", "status_waiting"):
                busy_desks.add(str(s["problem"]))
        with self._overflow_lock:
            for item in self._overflow_queue:
                if item.get("problem"):
                    busy_desks.add(str(item["problem"]))

        # 保证冷门台不会饿死：limit=1 时采用 2:1 核心/冷门交替，limit>=2 时每轮至少留 1 个名额给冷门台
        if limit == 1:
            self._desk_rotate_cursor += 1
            if self._desk_rotate_cursor % 3 == 0:
                hot_first = [p for p in problems if p in busy_desks or p in _HOT_CATALOGUE_DESKS[:2]]
                non_hot = [p for p in problems if p not in hot_first] or list(problems)
                pick = non_hot[(self._desk_rotate_cursor // 3 - 1) % len(non_hot)]
                return [pick], True, 0.0
            for p in problems:
                if p in busy_desks:
                    return [p], True, 0.0
            for hot in _HOT_CATALOGUE_DESKS:
                if hot in problems:
                    return [hot], True, 0.0
            return [problems[0]], True, 0.0

        reserve_cold = 2 if limit >= 5 else (1 if limit >= 2 else 0)
        core_cap = max(1, limit - reserve_cold)
        core: list[str] = []
        for p in problems:
            if p in busy_desks and p not in core and len(core) < core_cap:
                core.append(p)
        for hot in _HOT_CATALOGUE_DESKS:
            if hot in problems and hot not in core and len(core) < core_cap:
                core.append(hot)
        for p in problems:
            if p not in core and len(core) < core_cap:
                core.append(p)

        cold = [p for p in problems if p not in core]
        need_cold = min(len(cold), limit - len(core))
        rotated: list[str] = []
        if cold and need_cold > 0:
            start = self._desk_rotate_cursor % len(cold)
            for i in range(need_cold):
                rotated.append(cold[(start + i) % len(cold)])
            self._desk_rotate_cursor = (start + need_cold) % len(cold)

        picked_set = set(core) | set(rotated)
        return [p for p in problems if p in picked_set], True, 0.0

    def _maybe_add_to_watch_pool(self, problem: str, task_id: str, reason: str) -> str | None:
        """仅将临时跳过项（前置依赖未证完 / 他人待核验）写入有界观察池；永久红线或失败项绝不入池。"""
        kind = _classify_watch_pool_skip_reason(reason)
        if kind is None:
            return None
        prob = str(problem or "").strip()
        tid = str(task_id or "").strip()
        if not prob or not tid:
            return None
        now_mono = time.monotonic()
        if kind == "pending":
            rem, _pv, _src = get_pending_cooldown_remaining(prob, tid)
            next_check = now_mono + max(rem, PENDING_COOLDOWN_SECONDS)
        else:
            next_check = now_mono + WATCH_POOL_AWAITING_FALLBACK_INTERVAL
        key = (prob, tid)
        with self._watch_pool_lock:
            # 顺便清理已过期项
            expired = [k for k, v in self._watch_pool.items() if float(v.get("expires_mono") or 0.0) <= now_mono]
            for k in expired:
                self._watch_pool.pop(k, None)
            prev = self._watch_pool.get(key)
            if prev is not None:
                prev["kind"] = kind
                prev["last_reason"] = str(reason or "")[:160]
                prev["next_check_mono"] = next_check
                prev["expires_mono"] = now_mono + WATCH_POOL_ENTRY_TTL_SECONDS
                self._watch_pool.move_to_end(key)
            else:
                self._watch_pool[key] = {
                    "problem": prob,
                    "task_id": tid,
                    "kind": kind,
                    "added_mono": now_mono,
                    "expires_mono": now_mono + WATCH_POOL_ENTRY_TTL_SECONDS,
                    "next_check_mono": next_check,
                    "last_reason": str(reason or "")[:160],
                    "checks": 0,
                }
                while len(self._watch_pool) > WATCH_POOL_MAX_ENTRIES:
                    self._watch_pool.popitem(last=False)
        return kind

    def _mark_desk_proved_progress(self, problem: str, proved_ids: set[str] | None) -> bool:
        """检测研究台是否有新引理变为 proved；若有，立即唤醒该台观察池中的 awaiting_premises 项。"""
        if proved_ids is None:
            return False
        prob = str(problem or "").strip()
        if not prob:
            return False
        cur_cnt = len(proved_ids)
        now_mono = time.monotonic()
        had_new_proved = False
        with self._watch_pool_lock:
            prev_cnt = self._known_proved_count_by_problem.get(prob)
            self._known_proved_count_by_problem[prob] = cur_cnt
            if prev_cnt is not None and cur_cnt > prev_cnt:
                had_new_proved = True
                for entry in self._watch_pool.values():
                    if entry.get("problem") == prob and entry.get("kind") == "awaiting_premises":
                        entry["next_check_mono"] = min(float(entry.get("next_check_mono") or now_mono), now_mono)
        return had_new_proved

    def recheck_watch_pool(
        self,
        *,
        scan_results: dict[str, tuple[set[str], list[dict[str, Any]], set[str] | None]] | None = None,
    ) -> list[tuple[str, str, str]]:
        """低开销按需复查观察池（仅空闲槽位 + 非限流冷却态执行，单轮串行最多 2 题，不消耗 catalogue-status 限流配额）。"""
        if self._stop_event.is_set() or self.status != "running":
            return []
        if self.guard.free_slots <= 0:
            return []
        # 若 catalogue 客户端或官网公开接口正处于限流冷却期，本轮跳过复查
        _toks, cat_cd = _CATALOGUE_FAST_CLIENT.available_tokens()
        if cat_cd > 0.0:
            return []
        cfg = self.get_config()
        site = str(cfg.get("site") or DEFAULT_SITE).strip().rstrip("/")
        with _PUBLIC_TASK_STATUS_LOCK:
            if _PUBLIC_TASK_API_COOLDOWN_UNTIL.get(site, 0.0) > time.monotonic():
                return []

        allow_pending = bool(cfg.get("allow_pending"))
        in_flight = self._all_in_flight_task_keys(include_overflow=True)
        now_mono = time.monotonic()
        due_entries: list[dict[str, Any]] = []

        with self._watch_pool_lock:
            drop_keys: list[tuple[str, str]] = []
            for key, entry in list(self._watch_pool.items()):
                prob, tid = key
                if float(entry.get("expires_mono") or 0.0) <= now_mono or key in in_flight:
                    drop_keys.append(key)
                    continue
                # 若本轮扫描快照已知该题已 proved 或消失，直接移除
                if scan_results and prob in scan_results:
                    all_ids, _cands, proved_ids = scan_results[prob]
                    if (proved_ids and tid in proved_ids) or (all_ids and tid not in all_ids):
                        drop_keys.append(key)
                        continue
                if float(entry.get("next_check_mono") or 0.0) > now_mono:
                    continue
                if entry.get("kind") == "pending" and not allow_pending:
                    rem_cd, _pv, _src = get_pending_cooldown_remaining(prob, tid)
                    if rem_cd > 0.0:
                        entry["next_check_mono"] = now_mono + rem_cd
                        continue
                due_entries.append(dict(entry))
                if len(due_entries) >= WATCH_POOL_MAX_RECHECKS_PER_ROUND:
                    break
            for k in drop_keys:
                self._watch_pool.pop(k, None)

        if not due_entries:
            return []

        re_dispatched: list[tuple[str, str, str]] = []
        for entry in due_entries:
            if self._stop_event.is_set() or self.status != "running" or self.guard.free_slots <= 0:
                break
            prob = str(entry["problem"])
            tid = str(entry["task_id"])
            kind = str(entry["kind"])
            key = (prob, tid)

            pub = fetch_public_task_live_status(prob, tid, site, force=True)
            if not isinstance(pub, dict):
                # 网络波动或 429：温和顺延 60s，不丢失也不刷请求
                with self._watch_pool_lock:
                    cur = self._watch_pool.get(key)
                    if cur is not None:
                        cur["next_check_mono"] = time.monotonic() + 60.0
                        cur["checks"] = int(cur.get("checks") or 0) + 1
                continue

            st_pub = str(pub.get("status") or "").strip().lower()
            if pub.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES or _has_hard_flag(pub):
                with self._watch_pool_lock:
                    self._watch_pool.pop(key, None)
                continue

            if kind == "awaiting_premises":
                rd = str(pub.get("readiness") or "").strip().lower()
                blk = _safe_int_val(pub.get("blocking_count"))
                if rd in _UNREADY_READINESS_VALUES or (blk is not None and blk > 0):
                    with self._watch_pool_lock:
                        cur = self._watch_pool.get(key)
                        if cur is not None:
                            cur["next_check_mono"] = time.monotonic() + WATCH_POOL_AWAITING_FALLBACK_INTERVAL
                            cur["checks"] = int(cur.get("checks") or 0) + 1
                            self._watch_pool.move_to_end(key)
                    continue
            elif kind == "pending" and not allow_pending:
                pv_now = _safe_int_val(pub.get("pending_verifications"))
                if pv_now is not None and pv_now > 0:
                    record_pending_cooldown(prob, tid, pv_now, source="watch_pool_recheck")
                    with self._watch_pool_lock:
                        cur = self._watch_pool.get(key)
                        if cur is not None:
                            cur["next_check_mono"] = time.monotonic() + PENDING_COOLDOWN_SECONDS
                            cur["checks"] = int(cur.get("checks") or 0) + 1
                            self._watch_pool.move_to_end(key)
                    continue

            # 满足解锁或待核验回零条件：先移出观察池，再重走完整预筛（含 hard_flag、方案 A 研究级、期望分与待核验）
            with self._watch_pool_lock:
                self._watch_pool.pop(key, None)

            proved_ids_for_prob = scan_results[prob][2] if (scan_results and prob in scan_results) else None
            ok, reason, gap = prefilter_candidate(
                prob,
                tid,
                site,
                proved_ids=proved_ids_for_prob,
                allow_research=bool(cfg["allow_research"]),
                allow_low_point_research=bool(cfg.get("allow_low_point_research", True)),
                research_max_dim_l=int(cfg.get("research_max_dim_l", DEFAULT_RESEARCH_MAX_DIM_L)),
                allow_target=bool(cfg["allow_target"]),
                allow_pending=allow_pending,
                max_points=int(cfg["max_points"]),
                live_points=pub.get("points") if isinstance(pub.get("points"), int) else None,
                live_meta=pub,
                allow_zero_expected_points=bool(cfg.get("allow_zero_expected_points", False)),
                min_expected_points=int(cfg.get("min_expected_points", 0) or 0),
            )
            if not ok:
                new_kind = self._maybe_add_to_watch_pool(prob, tid, reason)
                if new_kind:
                    log(f"[观察池] [{prob}] {tid} 复查仍暂不可做（{reason}），保留观察({new_kind})")
                else:
                    log(f"[观察池] [{prob}] {tid} 复查命中过滤条件（{reason}），已永久移出观察池")
                continue

            kind_zh = "前置依赖解锁" if kind == "awaiting_premises" else "待核验回零回流"
            log(f"[观察池] [{prob}] {tid} 观察池解锁/回流重派（{kind_zh}｜{reason}）")
            snap = _build_prepare_snapshot(gap) if isinstance(gap, dict) else None
            pts = (
                pub.get("points")
                if isinstance(pub.get("points"), int)
                else (gap.get("points_base") if isinstance(gap, dict) and isinstance(gap.get("points_base"), int) else None)
            )
            fp_tag = (
                (match_exact_fastpass_difficulty_tag(gap) or (RESEARCH_DIFFICULTY_TAG_LABEL if match_research_difficulty_tag(gap) else ""))
                if isinstance(gap, dict)
                else ""
            )
            enriched = {
                "id": tid,
                "points": pts,
                "expected_points": gap.get("_expected_points") if isinstance(gap, dict) and isinstance(gap.get("_expected_points"), int) else None,
                "raw_points": gap.get("_raw_points") if isinstance(gap, dict) and isinstance(gap.get("_raw_points"), int) else pts,
                "multiplier": gap.get("_multiplier") if isinstance(gap, dict) and isinstance(gap.get("_multiplier"), (int, float)) else None,
                "role": str((gap or {}).get("role") or ""),
                "reported_users": pub.get("reported_users"),
                "pending_verifications": pub.get("pending_verifications"),
                "plain_zh": (snap or {}).get("plain_zh") or "",
                "fastpass_difficulty_tag": fp_tag,
                "prepare_snapshot": snap,
                "prefilter_reason": reason,
            }
            self._dispatch_passed(prob, [enriched])
            re_dispatched.append((prob, tid, kind))

        return re_dispatched

    def run_single_scan(self) -> dict[str, Any]:
        """执行一轮全研究台并发扫描、增量更新基线、预筛并分发通过的新候选。"""
        cfg = self.get_config()
        ns = self._cfg_namespace(cfg)
        problems: list[str] = list(cfg["problems"])
        round_problems, is_rotated, cooldown_rem = self._select_desks_for_scan_round(
            problems, cfg["mode"], int(cfg.get("interval") or 60)
        )
        if not round_problems:
            log(f"[限流保护] /api/catalogue-status 配额恢复中（剩余 {cooldown_rem:.1f}s），本轮已跳过防撞 429。")
            return dict(self._last_scan)
        with self._status_lock:
            self._scanning = True
        self.events.publish("scan", {"scanning": True, "started_at": now_str()})

        t0 = time.monotonic()
        scan_summary: dict[str, Any] = {}
        try:
            results, errors = poll_all_problems(round_problems, ns)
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

            for prob in round_problems:
                if prob not in results:
                    continue
                all_ids, candidates, proved_ids = results[prob]
                self._mark_desk_proved_progress(prob, proved_ids)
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
                        wp_kind = self._maybe_add_to_watch_pool(prob, stid, sreason)
                        wp_note = f" [已入观察池:{wp_kind}]" if wp_kind else ""
                        log(f"[预筛跳过] [{prob}] {stid} | 原因: {sreason}{wp_note}")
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

            # 本轮扫描末尾：复用本轮快照执行溢出队列清理、未提交在途题目巡检与空闲观察池按需复查
            self.reconcile_pending_and_inflight(scan_results=results, mode=cfg["mode"])
            watch_dispatched = self.recheck_watch_pool(scan_results=results)
            if watch_dispatched:
                triggered_count += len(watch_dispatched)

            if initialized:
                log(f"已为 {len(initialized)} 个新研究台建立基线（耗时 {elapsed:.1f}s）：{', '.join(initialized)}")
            elif triggered_count == 0:
                with self._seen_lock:
                    total_seen = sum(len(v) for v in self._seen_by_problem.values())
                rot_hint = f"，共启用 {len(problems)} 台·防429轮转错峰" if is_rotated else ""
                log(
                    f"本轮扫描 {len(results)}/{len(round_problems)} 个研究台完成（耗时 {elapsed:.1f}s{rot_hint}）："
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
        with self._worker_lifecycle_lock:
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
        with self._pending_receipts_lock:
            restored_pr = len(self._pending_receipts)
        if restored_pr > 0:
            log(f"[后台追踪] 已从本地恢复 {restored_pr} 条未结案提交收据，将继续 0-Token 低频追踪最终裁决。")
            self._ensure_bg_verify_worker_started()
            self._bg_verify_wake.set()
        self._trigger_periodic_prewarms(initial=True)
        if self.agy_bin:
            threading.Thread(target=self.refresh_models, daemon=True, name="standby-models-fetch").start()
        if fetch_initial_quota and self.agy_bin:
            threading.Thread(target=self.refresh_quota, daemon=True, name="standby-quota-fetch").start()
        threading.Thread(target=self.check_for_updates, kwargs={"force": False}, daemon=True, name="standby-update-check").start()
        threading.Thread(target=self.refresh_github_status, daemon=True, name="standby-github-status").start()
        threading.Thread(target=self.check_platform_rules, kwargs={"force": False}, daemon=True, name="standby-rule-sentinel").start()
        log("[控制台] 监控引擎已就绪待命（未自动轮询，点击「开始轮询」后将立即执行首轮扫描）。")
        self.events.publish("state", {"status": self.status, "prewarm": get_prewarm_status()})
        return {"ok": True, "status": self.status, "message": "已进入待命状态"}

    def start(self, *, fetch_initial_quota: bool = True) -> dict[str, Any]:
        """启动后台监控循环、2 秒看门狗与预热引擎（若处于暂停态则直接恢复）。"""
        with self._worker_lifecycle_lock:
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

            self._poll_thread = threading.Thread(target=self._poll_loop, daemon=True, name="monitor-poll-loop")
            self._poll_thread.start()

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
        with self._pending_receipts_lock:
            restored_pr = len(self._pending_receipts)
        if restored_pr > 0:
            self._ensure_bg_verify_worker_started()
            self._bg_verify_wake.set()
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
        with self._github_lock:
            gh_checked = bool(self._github_state.get("updated_at"))
        if not gh_checked:
            threading.Thread(target=self.refresh_github_status, daemon=True, name="init-github-status").start()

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
        """从暂停态恢复监控并立即唤醒扫描（若处于待命态则在锁外调用 start，彻底避免自死锁）。"""
        need_start = False
        with self._status_lock:
            if self._status == "stopped":
                need_start = True
            else:
                self._status = "running"
                self._wake_event.set()
        if need_start:
            return self.start()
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
        """安全停止监控循环、独立后台巡检、后台静默核验、看门狗并级联清理全部 agy / 补交进程树与残留 status --wait 进程。"""
        self._patrol_stop.set()
        self._patrol_wake.set()
        self._resubmit_stop.set()
        self._resubmit_wake.set()
        self._bg_verify_stop.set()
        self._bg_verify_wake.set()
        _CATALOGUE_FAST_CLIENT.set_throttle_alert_callback(None)
        with self._status_lock:
            was_stopped = self._status == "stopped"
            self._status = "stopping"
            self._next_scan_mono = None
        if not was_stopped:
            self.events.publish("state", {"status": "stopping"})
        self._stop_event.set()
        self._wake_event.set()
        self._watchdog_stop.set()
        self.cancel_github_login(silent=True)
        with self._active_aux_procs_lock:
            aux_procs = list(self._active_aux_procs)
        for p in aux_procs:
            _kill_proc_tree_fast(p)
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

    def has_busy_slots_for_update(self, *, include_bg_verify: bool = False) -> list[dict[str, Any]]:
        """防误杀护栏：返回当前处于攻关/核验等待/终止中/外部占用/提交中补交（及可选后台静默核验）的活跃条目列表。"""
        slots = self.guard.get_slots_snapshot(self.get_wait_timeout())
        busy: list[dict[str, Any]] = [
            s for s in slots
            if bool(s.get("external"))
            or str(s.get("status") or "").split(":", 1)[0] in ("working", "status_waiting", "terminating")
        ]
        with self._rate_lock:
            for item in self._resubmit_queue:
                if str(item.get("status") or "") == "submitting":
                    busy.append({
                        "slot": f"补交:{item.get('task_id') or ''}",
                        "status": "submitting",
                        "problem": item.get("problem") or "",
                        "task_id": item.get("task_id") or "",
                    })
        if include_bg_verify:
            with self._bg_verify_lock:
                for (prob, tid) in self._bg_verifications.keys():
                    busy.append({
                        "slot": f"后台核验:{tid}",
                        "status": "bg_verifying",
                        "problem": prob,
                        "task_id": tid,
                    })
        return busy

    # ---------- GitHub 账号管理与全链路同步 ----------

    def get_github_snapshot(self) -> dict[str, Any]:
        """返回严格脱敏的 GitHub 账号、全研究台总分档位与 Device Flow 登录进度快照（绝不含任何 Token）。"""
        cached_tier = get_cached_user_tier_profile()
        with self._github_lock:
            snap = dict(self._github_state)
            snap["accounts"] = [dict(a) for a in (self._github_state.get("accounts") or [])]
            snap["login_flow"] = dict(self._github_login_flow)
            if snap.get("logged_in"):
                st_tier = snap.get("tier_profile") if isinstance(snap.get("tier_profile"), dict) else {}
                if cached_tier.get("available"):
                    snap["tier_profile"] = dict(cached_tier)
                elif st_tier.get("available"):
                    snap["tier_profile"] = dict(st_tier)
                else:
                    snap["tier_profile"] = default_tier_profile_dict()
            else:
                snap["tier_profile"] = default_tier_profile_dict()
        return snap

    def _publish_github_state(self) -> dict[str, Any]:
        snap = self.get_github_snapshot()
        self.events.publish("state", {"github": snap})
        return snap

    def refresh_user_tier_profile(self, *, force: bool = False) -> dict[str, Any]:
        """只读拉取当前登录账号的全研究台个人总分与档位，合并进 github 状态并广播 SSE。"""
        with self._github_lock:
            logged_in = bool(self._github_state.get("logged_in"))
            login = str(self._github_state.get("login") or "")
        if not logged_in or not login:
            reset_cached_user_tier_profile()
            with self._github_lock:
                self._github_state["tier_profile"] = default_tier_profile_dict()
            return default_tier_profile_dict()
        site = str(self.get_config().get("site") or DEFAULT_SITE)
        tp = fetch_user_tier_profile(site, login=login, force=force)
        with self._github_lock:
            self._github_state["tier_profile"] = dict(tp)
        self._publish_github_state()
        return tp

    def refresh_user_tier_profile_async(self, *, force: bool = False) -> None:
        threading.Thread(
            target=self.refresh_user_tier_profile,
            kwargs={"force": force},
            daemon=True,
            name="tier-profile-refresh",
        ).start()

    def _check_busy_slots_for_account_change(self, action_label: str = "切换账号") -> dict[str, Any] | None:
        """防撞车守卫：存在任何 working / status_waiting / terminating / external 活跃槽位时拦截切号或退出。"""
        busy = self.has_busy_slots_for_update()
        if not busy:
            return None
        busy_desc = "、".join(f"槽位 #{s.get('slot')}" for s in busy)
        return {
            "ok": False,
            "busy": True,
            "error": f"当前仍有槽位在攻关/核验中（{busy_desc}），请等待空闲或释放后再{action_label}。",
            "github": self.get_github_snapshot(),
        }

    def refresh_github_status(self, *, auth_store_path: Path | None = None, refresh_tier: bool = True) -> dict[str, Any]:
        """静默刷新当前 GitHub 账号状态并第一时间推送 SSE；档位与总分异步刷新避免阻塞顶栏头像显示。"""
        info = fetch_github_account_status(auth_store_path=auth_store_path)
        if not info.get("logged_in"):
            reset_cached_user_tier_profile()
            info["tier_profile"] = default_tier_profile_dict()
        else:
            info["tier_profile"] = get_cached_user_tier_profile()
        with self._github_lock:
            self._github_state = info
        snap = self._publish_github_state()
        if info.get("logged_in") and refresh_tier:
            self.refresh_user_tier_profile_async(force=True)
        return snap

    def sync_github_account(
        self,
        *,
        work_dir: Path = WORK_DIR,
        worktrees_dir: Path = WORKTREES_DIR,
        auth_store_path: Path | None = None,
    ) -> dict[str, Any]:
        """将当前已登录 GitHub 账号全链路同步至 gh setup-git、goldbach-proofs-cli 通行证与仓库 Git 署名，并刷新档位总分。"""
        busy_dirs = {
            Path(str(s.get("work_dir")))
            for s in self.has_busy_slots_for_update()
            if s.get("work_dir")
        }
        reset_cached_user_tier_profile()
        res = sync_github_account_to_worker(
            work_dir=work_dir,
            worktrees_dir=worktrees_dir,
            auth_store_path=auth_store_path,
            active_slot_dirs=busy_dirs,
        )
        if isinstance(res.get("account"), dict):
            acc = dict(res["account"])
            if acc.get("logged_in"):
                site = str(self.get_config().get("site") or DEFAULT_SITE)
                acc["tier_profile"] = fetch_user_tier_profile(site, login=str(acc.get("login") or ""), force=True)
            else:
                acc["tier_profile"] = default_tier_profile_dict()
            with self._github_lock:
                self._github_state = acc
        snap = self._publish_github_state()
        if res.get("ok"):
            login = snap.get("login") or ""
            sync_note = "做题程序认证已就绪" if res.get("cli_synced") else "需完成一次做题平台通行证授权"
            log(f"[账号] 已同步 GitHub 账号: @{login}（{sync_note}）")
        return {**res, "github": snap}

    def switch_github_account(
        self,
        login: str,
        *,
        work_dir: Path = WORK_DIR,
        worktrees_dir: Path = WORKTREES_DIR,
        auth_store_path: Path | None = None,
    ) -> dict[str, Any]:
        """一键切换至本机 gh 已保存的指定 GitHub 账号并执行全链路同步。"""
        target = str(login or "").strip().lstrip("@")
        if not target or not _GH_LOGIN_SAFE_RE.match(target):
            return {"ok": False, "error": "无效的 GitHub 用户名。", "github": self.get_github_snapshot()}
        if blocked := self._check_busy_slots_for_account_change("切换账号"):
            return blocked

        exe = find_gh_executable()
        if not exe:
            return {"ok": False, "error": "未检测到 GitHub CLI (`gh`)。", "github": self.get_github_snapshot()}

        try:
            proc = _run_cmd([exe, "auth", "switch", "--hostname", "github.com", "--user", target], timeout=15)
        except Exception as exc:
            return {"ok": False, "error": sanitize_github_text(f"切换账号失败: {exc}")[:200], "github": self.get_github_snapshot()}

        if proc.returncode != 0:
            err = sanitize_github_text((proc.stderr or proc.stdout or f"exit={proc.returncode}").strip())[:200]
            return {"ok": False, "error": f"切换至 @{target} 失败：{err}", "github": self.get_github_snapshot()}

        sync_res = self.sync_github_account(
            work_dir=work_dir, worktrees_dir=worktrees_dir, auth_store_path=auth_store_path
        )
        snap = sync_res.get("github") or self.get_github_snapshot()
        log(f"[账号] 已切换并同步 GitHub 账号: @{snap.get('login') or target}")
        return {
            "ok": True,
            "message": f"已切换至 @{snap.get('login') or target}" + ("" if sync_res.get("cli_synced") else "，请点击「同步做题平台授权」完成首次通行证绑定"),
            "cli_synced": bool(sync_res.get("cli_synced")),
            "needs_cli_auth": bool(sync_res.get("needs_cli_auth")),
            "github": snap,
        }

    def logout_github_account(
        self,
        login: str | None = None,
        *,
        auth_store_path: Path | None = None,
    ) -> dict[str, Any]:
        """安全退出指定（或当前活跃）GitHub 账号，并同步清理 goldbach-proofs-cli 本地通行证。"""
        if blocked := self._check_busy_slots_for_account_change("退出登录"):
            return blocked

        self.cancel_github_login(silent=True)
        exe = find_gh_executable()
        if not exe:
            return {"ok": False, "error": "未检测到 GitHub CLI (`gh`)。", "github": self.get_github_snapshot()}

        cur = self.get_github_snapshot()
        target = str(login or cur.get("login") or "").strip().lstrip("@")
        if not target:
            return {"ok": False, "error": "当前未登录 GitHub 账号。", "github": cur}
        if not _GH_LOGIN_SAFE_RE.match(target):
            return {"ok": False, "error": "无效的 GitHub 用户名。", "github": cur}

        try:
            proc = subprocess.run(
                [exe, "auth", "logout", "--hostname", "github.com", "--user", target],
                input="y\n",
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=20,
                **_hidden_subprocess_kwargs(),
            )
        except Exception as exc:
            return {"ok": False, "error": sanitize_github_text(f"退出登录失败: {exc}")[:200], "github": self.get_github_snapshot()}

        if proc.returncode != 0:
            err = sanitize_github_text((proc.stderr or proc.stdout or f"exit={proc.returncode}").strip())[:200]
            return {"ok": False, "error": f"退出 @{target} 失败：{err}", "github": self.get_github_snapshot()}

        removed_pass = remove_cli_contributor_pass(target, auth_store_path=auth_store_path)
        reset_cached_user_tier_profile()
        snap = self.refresh_github_status(auth_store_path=auth_store_path)
        log(f"[账号] 已退出 GitHub 账号: @{target}" + ("（已清理本地做题通行证）" if removed_pass else ""))
        return {
            "ok": True,
            "message": f"已安全退出 @{target}",
            "removed_cli_pass": removed_pass,
            "github": snap,
        }

    def cancel_github_login(self, *, silent: bool = False) -> dict[str, Any]:
        """安全终止正在进行的 GitHub Device Flow 登录子进程并回收句柄。"""
        proc: subprocess.Popen[str] | None = None
        was_active = False
        with self._github_lock:
            proc = self._github_login_proc
            self._github_login_proc = None
            was_active = bool(self._github_login_flow.get("active"))
            if was_active:
                self._github_login_flow = {
                    **default_github_login_flow_dict(),
                    "phase": "cancelled",
                    "message": "已取消授权登录",
                }
        if proc is not None and proc.poll() is None:
            _terminate_process_tree(proc)
        snap = self._publish_github_state() if (was_active and not silent) else self.get_github_snapshot()
        return {"ok": True, "cancelled": was_active, "github": snap}

    def start_github_login(
        self,
        *,
        mode: str = "gh",
        work_dir: Path = WORK_DIR,
        worktrees_dir: Path = WORKTREES_DIR,
        auth_store_path: Path | None = None,
    ) -> dict[str, Any]:
        """后台静默启动 GitHub Device Flow 授权（mode='gh' 绑定/新增账号，mode='cli' 同步做题平台 90 天通行证）。"""
        norm_mode = "cli" if str(mode or "").strip().lower() == "cli" else "gh"
        with self._github_op_lock:
            if blocked := self._check_busy_slots_for_account_change("绑定/切换账号或同步授权"):
                return blocked
            exe = find_gh_executable()
            if not exe:
                return {"ok": False, "error": "未检测到 GitHub CLI (`gh`)，请先安装 `gh`。", "github": self.get_github_snapshot()}

            cur = self.get_github_snapshot()
            if norm_mode == "cli" and not cur.get("logged_in"):
                return {"ok": False, "error": "请先绑定 GitHub 账号，再同步做题平台通行证。", "github": cur}

            # 若已有进行中的登录流，先安全取消旧流程再开启新流程
            self.cancel_github_login(silent=True)

            target_login = str(cur.get("login") or "") if norm_mode == "cli" else ""
            with self._github_lock:
                self._github_login_flow = {
                    "active": True,
                    "mode": norm_mode,
                    "phase": "starting",
                    "user_code": "",
                    "verification_uri": "https://github.com/login/device",
                    "target_login": target_login,
                    "message": "正在向 GitHub 请求一次性授权码..." if norm_mode == "gh" else f"正在为 @{target_login} 请求做题平台设备授权码...",
                    "started_at": now_str(),
                }
            self._publish_github_state()

            if norm_mode == "gh":
                cmd = [
                    exe, "auth", "login",
                    "--hostname", "github.com",
                    "--git-protocol", "https",
                    "--web",
                    "--scopes", "gist,read:org,repo,workflow",
                ]
                env = os.environ.copy()
                # 禁止 gh 自己重复弹出系统浏览器，统一由控制台引导页让用户一键复制验证码并打开
                env["GH_BROWSER"] = "cmd /c rem" if os.name == "nt" else "true"
                env["BROWSER"] = env["GH_BROWSER"]
                cwd = str(SCRIPT_DIR)
            else:
                site = str(self.get_config().get("site") or DEFAULT_SITE)
                cmd = [_cli_python_executable(), str(CLI_SCRIPT), "auth", "--problem", "goldbach"]
                env = build_cli_env(site)
                cwd = str(work_dir if work_dir.is_dir() else SCRIPT_DIR)

            def _worker() -> None:
                proc: subprocess.Popen[str] | None = None
                enter_timer: threading.Timer | None = None
                timeout_timer: threading.Timer | None = None
                timed_out = False
                try:
                    proc = subprocess.Popen(
                        cmd,
                        cwd=cwd,
                        env=env,
                        stdin=subprocess.PIPE if norm_mode == "gh" else subprocess.DEVNULL,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,
                        text=True,
                        encoding="utf-8",
                        errors="replace",
                        bufsize=1,
                        **_hidden_subprocess_kwargs(),
                    )
                    with self._github_lock:
                        self._github_login_proc = proc

                    pressed_enter = False

                    def _auto_press_enter() -> None:
                        nonlocal pressed_enter
                        if norm_mode != "gh" or pressed_enter or proc is None or proc.stdin is None:
                            return
                        pressed_enter = True
                        try:
                            proc.stdin.write("\n")
                            proc.stdin.flush()
                            proc.stdin.close()
                        except Exception:
                            pass

                    def _on_login_timeout() -> None:
                        nonlocal timed_out
                        if proc is not None and proc.poll() is None:
                            timed_out = True
                            _kill_proc_tree_fast(proc)

                    timeout_timer = threading.Timer(900.0, _on_login_timeout)
                    timeout_timer.daemon = True
                    timeout_timer.start()

                    # 兜底 1.8 秒后发送回车推进 `Press Enter to open...`，防止等待按键卡住
                    if norm_mode == "gh":
                        enter_timer = threading.Timer(1.8, _auto_press_enter)
                        enter_timer.daemon = True
                        enter_timer.start()

                    tail_lines: deque[str] = deque(maxlen=12)
                    if proc.stdout is not None:
                        for raw_line in proc.stdout:
                            line = sanitize_github_text(raw_line.strip())
                            if line:
                                tail_lines.append(line)
                            code, uri = parse_device_flow_output(raw_line)
                            if "press enter" in raw_line.lower():
                                _auto_press_enter()
                            if code or uri:
                                with self._github_lock:
                                    if not self._github_login_flow.get("active"):
                                        break
                                    if code:
                                        self._github_login_flow["user_code"] = code
                                    if uri:
                                        self._github_login_flow["verification_uri"] = uri
                                    self._github_login_flow["phase"] = "waiting_approval"
                                    self._github_login_flow["message"] = (
                                        "请复制上方 8 位验证码，前往 GitHub 授权页面粘贴确认；授权完成后此处将自动同步。"
                                    )
                                self._publish_github_state()

                    rc = proc.wait(timeout=30)
                    with self._github_lock:
                        still_mine = self._github_login_proc is proc
                        if still_mine:
                            self._github_login_proc = None
                        was_cancelled = (self._github_login_flow.get("phase") == "cancelled") or (not still_mine)
                    if was_cancelled:
                        return

                    if timed_out:
                        with self._github_lock:
                            self._github_login_flow = {
                                **default_github_login_flow_dict(),
                                "active": False,
                                "mode": norm_mode,
                                "phase": "error",
                                "message": "授权超时（15 分钟未完成确认），请重新发起授权。",
                            }
                        self._publish_github_state()
                        return

                    if rc == 0:
                        with self._github_lock:
                            self._github_login_flow["phase"] = "syncing"
                            self._github_login_flow["message"] = "网页授权成功，正在全链路同步至做题程序与 Git 配置..."
                        self._publish_github_state()

                        sync_res = self.sync_github_account(
                            work_dir=work_dir, worktrees_dir=worktrees_dir, auth_store_path=auth_store_path
                        )
                        new_login = str((sync_res.get("github") or {}).get("login") or target_login)
                        cli_ok = bool(sync_res.get("cli_synced"))
                        with self._github_lock:
                            self._github_login_flow = {
                                **default_github_login_flow_dict(),
                                "active": False,
                                "mode": norm_mode,
                                "phase": "success",
                                "target_login": new_login,
                                "message": (
                                    f"已成功绑定并全链路同步 @{new_login}！"
                                    if cli_ok
                                    else f"已登录 GitHub @{new_login}；请点击下方「同步做题平台授权」完成首次贡献者通行证确认。"
                                ),
                            }
                        self._publish_github_state()
                    else:
                        err_summary = sanitize_github_text(" | ".join(list(tail_lines)[-2:]))[:180] or f"授权进程退出 (exit={rc})"
                        with self._github_lock:
                            self._github_login_flow = {
                                **default_github_login_flow_dict(),
                                "active": False,
                                "mode": norm_mode,
                                "phase": "error",
                                "message": f"授权未完成：{err_summary}",
                            }
                        self._publish_github_state()
                except Exception as exc:
                    if proc is not None and proc.poll() is None:
                        _terminate_process_tree(proc)
                    with self._github_lock:
                        if self._github_login_proc is proc:
                            self._github_login_proc = None
                        if self._github_login_flow.get("phase") != "cancelled":
                            self._github_login_flow = {
                                **default_github_login_flow_dict(),
                                "active": False,
                                "mode": norm_mode,
                                "phase": "error",
                                "message": sanitize_github_text(f"启动授权流程失败：{exc}")[:180],
                            }
                    self._publish_github_state()
                finally:
                    if enter_timer is not None:
                        enter_timer.cancel()
                    if timeout_timer is not None:
                        timeout_timer.cancel()
                    if proc is not None:
                        for stream in (proc.stdout, proc.stdin):
                            if stream is not None:
                                try:
                                    stream.close()
                                except Exception:
                                    pass

            t = threading.Thread(target=_worker, daemon=True, name=f"github-login-{norm_mode}")
            with self._github_lock:
                self._github_login_thread = t
            t.start()
            return {"ok": True, "message": "已启动 GitHub 网页授权流程", "github": self.get_github_snapshot()}

    def apply_update_and_restart(
        self,
        *,
        port: int = DEFAULT_WEB_PORT,
        request_shutdown_fn: Callable[[], None] | None = None,
        zip_url: str | None = None,
        target_version: str | None = None,
        download_timeout: int = 45,
    ) -> dict[str, Any]:
        """下载最新 Release Zip，校验官方来源、大小与完整性并按白名单备份覆盖核心文件，随后静默重启本控制台。"""
        busy = self.has_busy_slots_for_update(include_bg_verify=True)
        if busy:
            busy_desc = "、".join(f"槽位 #{s.get('slot')}" if isinstance(s.get("slot"), int) else str(s.get("slot")) for s in busy)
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
        restarting = False
        try:
            eff_url = str(zip_url or "").strip()
            eff_ver = str(target_version or "").strip()
            if eff_url and not is_trusted_update_url(eff_url):
                return {"ok": False, "error": "拒绝非官方 GitHub HTTPS 来源的更新包地址"}
            if not eff_url:
                info = self.check_for_updates(force=True)
                if not info.get("ok"):
                    return {"ok": False, "error": info.get("error") or "无法获取最新 Release 信息"}
                eff_url = str(info.get("zip_url") or "").strip()
                eff_ver = eff_ver or str(info.get("latest_version") or "")
            if not eff_url:
                return {"ok": False, "error": "最新 Release 未提供可下载的压缩包地址"}
            if not is_trusted_update_url(eff_url):
                return {"ok": False, "error": "Release 压缩包地址未通过官方域名白名单校验"}

            staging_dir = Path(tempfile.mkdtemp(prefix="goldbach_watch_update_"))
            zip_path = staging_dir / "release.zip"
            log(f"[版本更新] 正在下载更新包（v{eff_ver or 'latest'}）...")
            req = urllib.request.Request(
                eff_url,
                headers={"User-Agent": f"Goldbach-Watch-Console/{APP_VERSION}"},
                method="GET",
            )
            chunks: list[bytes] = []
            total_bytes = 0
            with urllib.request.urlopen(req, timeout=max(10, int(download_timeout))) as resp:
                final_url = str(resp.geturl() or eff_url)
                if not is_trusted_update_url(final_url):
                    raise ValueError("更新包重定向到了非官方受信任域名，已中止下载")
                while True:
                    chunk = resp.read(65536)
                    if not chunk:
                        break
                    total_bytes += len(chunk)
                    if total_bytes > UPDATE_MAX_ZIP_BYTES:
                        raise ValueError(f"更新包体积超过安全上限 ({UPDATE_MAX_ZIP_BYTES // (1024 * 1024)} MiB)")
                    chunks.append(chunk)
            zip_bytes = b"".join(chunks)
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
            restarting = True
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
            msg = _truncate_error_summary(f"热更新失败：{exc}", 180)
            log(f"[版本更新] {msg}")
            return {"ok": False, "error": msg}
        finally:
            if not restarting:
                with self._update_lock:
                    self._update_applying = False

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

        # 轻量状态复核：先查冷却表与官网只读实时待核验接口，再查实时 tasks 元数据
        if not allow_pending:
            cd_rem, cd_pv, _cd_src = get_pending_cooldown_remaining(prob, tid_clean)
            if cd_rem > 0.0:
                return _drop_invalid_from_queue(f"待核验冷却中（此前 pending={cd_pv}，剩余 {int(round(cd_rem))}s）")
            pub_live = fetch_public_task_live_status(prob, tid_clean, site)
            if isinstance(pub_live, dict):
                st_pub = str(pub_live.get("status") or "").strip().lower()
                if pub_live.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES:
                    return _drop_invalid_from_queue(f"已通过或关闭（status={st_pub or 'proved'}）")
                pv_pub = _safe_int_val(pub_live.get("pending_verifications"))
                if pv_pub is not None and pv_pub > 0:
                    record_pending_cooldown(prob, tid_clean, pv_pub, source="manual_dispatch")
                    return _drop_invalid_from_queue(f"已有待核验提交 pending={pv_pub}（已入 5 分钟冷却）")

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
                        record_pending_cooldown(prob, tid_clean, pv, source="manual_dispatch")
                        return _drop_invalid_from_queue(f"已有待核验提交 pending={pv}")
            elif len(tasks_map) < limit:
                return _drop_invalid_from_queue("已通过或关闭（已从开放任务池消失）")

        # 若已拿到实时开放元数据且本地已有完整 prepare 快照，直接复用快照免去一次串行 prepare 往返
        cached_snap = item.get("prepare_snapshot") if isinstance(item.get("prepare_snapshot"), dict) else None
        live_ready_ok = (
            isinstance(live_meta, dict)
            and str(live_meta.get("readiness") or "").strip().lower() == "ready"
            and cached_snap is not None
            and bool(cached_snap.get("template") or cached_snap.get("statement"))
        )
        gap: dict[str, Any] | None = None
        if not live_ready_ok:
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
                if not cached_snap:
                    return {"ok": False, "error": f"复核题目状态失败，请稍后重试：{reason_pre}"}

        snap = _build_prepare_snapshot(gap) if isinstance(gap, dict) else cached_snap
        fp_tag = (match_exact_fastpass_difficulty_tag(gap) or "") if isinstance(gap, dict) else str(item.get("fastpass_difficulty_tag") or "")
        pts = (
            live_meta.get("points")
            if isinstance(live_meta, dict) and isinstance(live_meta.get("points"), int)
            else (item.get("points") if isinstance(item.get("points"), int) else (gap.get("points_base") if isinstance(gap, dict) and isinstance(gap.get("points_base"), int) else None))
        )
        exp_pts = gap.get("_expected_points") if isinstance(gap, dict) and isinstance(gap.get("_expected_points"), int) else (item.get("expected_points") if isinstance(item.get("expected_points"), int) else None)
        raw_pts = gap.get("_raw_points") if isinstance(gap, dict) and isinstance(gap.get("_raw_points"), int) else (item.get("raw_points") if isinstance(item.get("raw_points"), int) else pts)
        mult = gap.get("_multiplier") if isinstance(gap, dict) and isinstance(gap.get("_multiplier"), (int, float)) else (item.get("multiplier") if isinstance(item.get("multiplier"), (int, float)) else None)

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
                expected_points=exp_pts,
                raw_points=raw_pts,
                multiplier=mult,
                enforce_points_gate=False,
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
        if not allow_pending:
            cd_rem, cd_pv, _cd_src = get_pending_cooldown_remaining(prob, tid_clean)
            if cd_rem > 0.0:
                return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 处于待核验冷却期（剩余 {int(round(cd_rem))}s，此前 pending={cd_pv}），已按防撞车规则拦截"}
            if pv is None:
                pub_live = fetch_public_task_live_status(prob, tid_clean, site)
                if isinstance(pub_live, dict):
                    st_pub = str(pub_live.get("status") or "").strip().lower()
                    if pub_live.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES:
                        return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 已通过或已关闭（status={st_pub or 'proved'}），未入队"}
                    pv = _safe_int_val(pub_live.get("pending_verifications"))
            if pv is not None and pv > 0:
                record_pending_cooldown(prob, tid_clean, pv, source="manual_enqueue")
                return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 已有待核验提交（pending={pv}，已入 5 分钟冷却），已按防撞车规则拦截"}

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
        # 4. 只读查询 v3 show 预览预期实得分（手动代号入队不强制拦死 0 分题，但明确提示预期实得分）
        v3_prev = fetch_v3_task_preview(tid_clean, site)
        if isinstance(v3_prev, dict):
            st_v3 = str(v3_prev.get("status") or "").strip().lower()
            if v3_prev.get("proved") is True or st_v3 in _CLOSED_TASK_STATUSES:
                return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 已通过或已关闭（status={st_v3 or 'proved'}），未入队"}
            pv_v3 = _safe_int_val(v3_prev.get("pending_verifications"))
            if not allow_pending and pv_v3 is not None and pv_v3 > 0:
                return {"ok": False, "error": f"题目 [{prob}] {tid_clean} 已有 {pv_v3} 份待核验提交，已按防撞车规则拦截"}
        pts = (
            (v3_prev.get("points") if isinstance(v3_prev, dict) and isinstance(v3_prev.get("points"), int) else None)
            if isinstance(v3_prev, dict) and isinstance(v3_prev.get("points"), int)
            else (
                live_meta.get("points") if isinstance(live_meta, dict) and isinstance(live_meta.get("points"), int) else (
                    gap_detail.get("points") if isinstance(gap_detail.get("points"), int) else (
                        gap_detail.get("points_base") if isinstance(gap_detail.get("points_base"), int) else None
                    )
                )
            )
        )
        exp_pts = v3_prev.get("expected_points") if isinstance(v3_prev, dict) and isinstance(v3_prev.get("expected_points"), int) else None
        raw_pts = v3_prev.get("raw_points") if isinstance(v3_prev, dict) and isinstance(v3_prev.get("raw_points"), int) else pts
        mult = v3_prev.get("multiplier") if isinstance(v3_prev, dict) and isinstance(v3_prev.get("multiplier"), (int, float)) else None
        rep = self._extract_reported_users(live_meta)
        if rep is None:
            rep = self._extract_reported_users(gap_detail)

        item = {
            "id": tid_clean,
            "points": pts,
            "expected_points": exp_pts,
            "raw_points": raw_pts,
            "multiplier": mult,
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
        if isinstance(exp_pts, int) and isinstance(raw_pts, int) and exp_pts != raw_pts:
            mult_part = f" × {mult:g}" if isinstance(mult, (int, float)) else ""
            pts_note = f"，预期实得 {exp_pts} 分（原分 {raw_pts}{mult_part}）"
        elif isinstance(exp_pts, int):
            pts_note = f"，预期实得 {exp_pts} 分"
        else:
            pts_note = f"，{pts} 分" if isinstance(pts, int) else ""
        tag_note = f"，{fp_tag}" if fp_tag else ""
        log(f"[手动入队] 已将 [{prob}] {tid_clean} 加入溢出接力队列（当前待补位 {len(ov_snap)} 题{pts_note}{tag_note}）。")
        self.events.publish("state", {"overflow_queue": ov_snap})
        self._trigger_handoff_if_waiting_async("manual_enqueue")
        added_view = next((x for x in ov_snap if x.get("problem") == prob and x.get("task_id") == tid_clean), None)
        return {
            "ok": True,
            "task": added_view or {"problem": prob, "task_id": tid_clean, "points": pts, "expected_points": exp_pts, "raw_points": raw_pts, "multiplier": mult, "fastpass_tag": fp_tag},
            "queue_length": len(ov_snap),
            "overflow_queue": ov_snap,
            "message": f"已将 [{prob}] {tid_clean} 加入排队{pts_note}",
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

    def _all_in_flight_task_keys(self, *, include_overflow: bool = True) -> set[tuple[str, str]]:
        """统一收集当前活跃槽位、后台静默核验池（及可选溢出接力队列）的 (problem, task_id) 去重集合。"""
        keys: set[tuple[str, str]] = set(self.guard.active_task_keys()) | self.bg_verifying_task_keys()
        if include_overflow:
            with self._overflow_lock:
                for e in self._overflow_queue:
                    ep = str(e.get("problem") or "")
                    etid = str((e.get("item") or {}).get("id") or "")
                    if ep and etid:
                        keys.add((ep, etid))
        return keys

    def _run_backlog_scan_and_dispatch(self, *, dry_run: bool = False) -> dict[str, Any]:
        """执行存量开放题检索（简单/中等/困难不限积分 + 可选低分可做研究级方案 A，严查 hard_flag、前置依赖与待核验）。"""
        t0 = time.monotonic()
        cfg = self.get_config()
        mcfg = self.get_resolved_model()
        problems: list[str] = list(cfg["problems"])
        site = str(cfg.get("site") or DEFAULT_SITE)
        allow_pending = bool(cfg.get("allow_pending"))
        allow_research = bool(cfg.get("allow_research"))
        allow_low_point_research = bool(cfg.get("allow_low_point_research", True))
        research_max_dim_l = int(cfg.get("research_max_dim_l", DEFAULT_RESEARCH_MAX_DIM_L))
        max_points = int(cfg.get("max_points") or 450)
        include_conjectures = bool(cfg.get("include_conjectures"))
        ov_enabled = bool(cfg.get("overflow_enabled", True))
        ov_max = int(cfg.get("overflow_max_size", 0) or 0)
        workers = max(1, min(int(cfg.get("workers") or 6), 8))

        res_hint = (
            f" + 低分可做研究级(pts<{max_points}, L<={research_max_dim_l})"
            if allow_low_point_research
            else ""
        )
        log(
            f"[存量扫荡] 开始全量扫描 {len(problems)} 个已启用研究台的存量开放题"
            f"（匹配中文题面：难度：简单 / 难度：中等 / 难度：困难{res_hint}，严查 hard_flag 与前置依赖已证完）..."
        )

        # 收集当前活跃槽位、后台静默核验池与排队区已有题目，严格去重（绝不触碰 self._seen_by_problem 基线）
        existing_keys = self._all_in_flight_task_keys(include_overflow=True)

        # 1. 并发全量拉取各已启用研究台的 ready 开放任务池并做轻量粗筛
        coarse_candidates: list[tuple[str, dict[str, Any]]] = []
        ok_desks = 0
        total_open_fetched = 0
        dep_skipped_count = 0
        dep_skip_lock = threading.Lock()
        hard_flag_skipped_count = 0
        hard_flag_skip_lock = threading.Lock()
        pending_skipped_count = 0
        pending_skip_lock = threading.Lock()
        research_skipped_count = 0
        research_skip_lock = threading.Lock()
        research_passed_count = 0
        research_pass_lock = threading.Lock()
        points_gate_skipped_count = 0
        points_gate_skip_lock = threading.Lock()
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
                    if _has_hard_flag(meta):
                        hard_flag_skipped_count += 1
                        continue
                    if meta.get("challenge_only"):
                        continue
                    if not is_candidate_id(tid, include_conjectures=include_conjectures):
                        continue
                    if check_unproved_dependencies(meta, meta) is not None:
                        dep_skipped_count += 1
                        continue
                    if not allow_pending:
                        cd_rem, cd_pv, _cd_src = get_pending_cooldown_remaining(prob, tid)
                        if cd_rem > 0.0:
                            pending_skipped_count += 1
                            continue
                        pv = _extract_pending_verifications(meta)
                        if pv is not None and pv > 0:
                            record_pending_cooldown(prob, tid, pv, source="backlog_coarse")
                            pending_skipped_count += 1
                            continue
                    rep = self._extract_reported_users(meta)
                    if rep is not None and rep > 0:
                        continue
                    desk_items.append(meta)
                # 阶段一前置提速：
                # 1) 仅将低分开放题（points < max_points，或未知分值）直接纳入候选，避免数百道 1000~5000 分的高分研究级老题白跑阶段二详情拉取；
                # 2) 对大池或含高分题的研究台，通过服务端 v3 -q 精准召回全分值段的“难度：简单/中等/困难”开放题（自带中文题面，零浪费）。
                desk_items.sort(key=lambda m: (m.get("points") if isinstance(m.get("points"), int) else 999999, str(m.get("id") or "")))
                low_items: list[dict[str, Any]] = []
                high_items_skipped = 0
                for m in desk_items:
                    m_pts = m.get("points") if isinstance(m.get("points"), int) and not isinstance(m.get("points"), bool) else None
                    # 若已带有中文题面且直接命中简单/中等/困难，无论分值都保留
                    if match_exact_zh_difficulty_tag(m):
                        low_items.append(m)
                        continue
                    if max_points > 0 and m_pts is not None and m_pts >= max_points:
                        high_items_skipped += 1
                        continue
                    low_items.append(m)
                if high_items_skipped > 0:
                    research_skipped_count += high_items_skipped
                low_pt_cap = 80 if allow_low_point_research else 40
                selected_by_id: dict[str, dict[str, Any]] = {str(m["id"]): m for m in low_items[:low_pt_cap]}
                if high_items_skipped > 0 or len(low_items) > low_pt_cap:
                    for tid, v3_meta in self._fetch_backlog_v3_difficulty_tasks(prob, site).items():
                        if (prob, tid) in existing_keys:
                            continue
                        base_meta = tmap.get(tid) if isinstance(tmap.get(tid), dict) else {}
                        merged_meta = {**base_meta, **v3_meta}
                        if _has_hard_flag(v3_meta, base_meta, merged_meta):
                            if tid in selected_by_id:
                                selected_by_id.pop(tid, None)
                            if not _has_hard_flag(base_meta):
                                hard_flag_skipped_count += 1
                            continue
                        if merged_meta.get("challenge_only"):
                            selected_by_id.pop(tid, None)
                            continue
                        if not is_candidate_id(tid, include_conjectures=include_conjectures):
                            continue
                        st_v3 = str(merged_meta.get("status") or "open").strip().lower()
                        if merged_meta.get("proved") is True or st_v3 in _CLOSED_TASK_STATUSES or (st_v3 and st_v3 != "open"):
                            continue
                        if check_unproved_dependencies(merged_meta, merged_meta) is not None:
                            dep_skipped_count += 1
                            continue
                        if not allow_pending:
                            cd_rem, cd_pv, _cd_src = get_pending_cooldown_remaining(prob, tid)
                            if cd_rem > 0.0:
                                pending_skipped_count += 1
                                continue
                            pv = _extract_pending_verifications(merged_meta)
                            if pv is not None and pv > 0:
                                record_pending_cooldown(prob, tid, pv, source="backlog_v3_coarse")
                                pending_skipped_count += 1
                                continue
                        rep = self._extract_reported_users(merged_meta)
                        if rep is not None and rep > 0:
                            continue
                        # 若该高分题此前被计入 high_items_skipped，现经简单/中等/困难召回，修正跳过计数
                        base_pts = base_meta.get("points") if isinstance(base_meta.get("points"), int) and not isinstance(base_meta.get("points"), bool) else None
                        if tid not in selected_by_id and max_points > 0 and base_pts is not None and base_pts >= max_points and research_skipped_count > 0:
                            research_skipped_count -= 1
                        selected_by_id[tid] = merged_meta
                for meta in selected_by_id.values():
                    coarse_candidates.append((prob, meta))

        coarse_count = len(coarse_candidates)

        # 2. 对粗筛候选精确检查中文题面难度标签（含可选方案 A 低分可做研究级）+ hard_flag + 前置依赖 + 待核验
        def _inspect_candidate(prob: str, meta: dict[str, Any]) -> tuple[str, dict[str, Any]] | None:
            nonlocal dep_skipped_count, hard_flag_skipped_count, pending_skipped_count, research_skipped_count, research_passed_count, points_gate_skipped_count
            if self._stop_event.is_set() or self.status == "stopping":
                return None
            tid = str(meta.get("id") or "").strip()
            if not tid:
                return None
            if _has_hard_flag(meta):
                with hard_flag_skip_lock:
                    hard_flag_skipped_count += 1
                return None
            if meta.get("challenge_only"):
                return None
            meta_pts = meta.get("points") if isinstance(meta.get("points"), int) and not isinstance(meta.get("points"), bool) else None
            gap_detail: dict[str, Any] | None = None
            has_inline_zh = bool(
                (isinstance(meta.get("plain_statement"), dict) and meta["plain_statement"].get("zh"))
                or (isinstance(meta.get("plain_statement"), str) and meta.get("plain_statement"))
                or meta.get("plain_zh")
            )
            is_low_pt_research_candidate = False
            if has_inline_zh:
                fp_tag = match_exact_zh_difficulty_tag(meta)
                if not fp_tag:
                    if allow_low_point_research and match_research_difficulty_tag(meta):
                        if max_points > 0 and meta_pts is not None and meta_pts >= max_points:
                            with research_skip_lock:
                                research_skipped_count += 1
                            return None
                        is_low_pt_research_candidate = True
                    else:
                        return None
                gap_detail = dict(meta) if dry_run else (self._fetch_backlog_task_detail(prob, tid, site) or dict(meta))
            else:
                gap_detail = self._fetch_backlog_task_detail(prob, tid, site)
                if gap_detail is None:
                    return None
                fp_tag = match_exact_zh_difficulty_tag(gap_detail)
                if not fp_tag:
                    if allow_low_point_research and match_research_difficulty_tag(gap_detail):
                        is_low_pt_research_candidate = True
                    else:
                        return None

            # 结合详情再次确认开放、非 hard_flag / challenge_only、无人做、无待核验与前置依赖全部已证完
            st_detail = str(gap_detail.get("status") or meta.get("status") or "").strip().lower()
            if gap_detail.get("proved") is True or st_detail in _CLOSED_TASK_STATUSES:
                return None
            if _has_hard_flag(gap_detail, meta):
                with hard_flag_skip_lock:
                    hard_flag_skipped_count += 1
                return None
            if gap_detail.get("challenge_only") or meta.get("challenge_only"):
                return None
            pts = meta_pts if isinstance(meta_pts, int) else (
                gap_detail.get("points") if isinstance(gap_detail.get("points"), int) and not isinstance(gap_detail.get("points"), bool) else (
                    gap_detail.get("points_base") if isinstance(gap_detail.get("points_base"), int) and not isinstance(gap_detail.get("points_base"), bool) else None
                )
            )
            # 研究级候选提前按积分上限短路，避免再浪费公开接口与 v3 show 往返
            if is_low_pt_research_candidate and isinstance(pts, int) and max_points > 0 and pts >= max_points:
                with research_skip_lock:
                    research_skipped_count += 1
                return None
            proved_ids_for_dep: set[str] | None = None
            if _extract_dep_ids(gap_detail, meta):
                proved_ids_for_dep = _get_desk_proved_ids(prob)
            if check_unproved_dependencies(gap_detail, meta, proved_ids=proved_ids_for_dep) is not None:
                with dep_skip_lock:
                    dep_skipped_count += 1
                return None
            pub_live: dict[str, Any] | None = None
            if not allow_pending:
                cd_rem, _cd_pv, _cd_src = get_pending_cooldown_remaining(prob, tid)
                if cd_rem > 0.0:
                    with pending_skip_lock:
                        pending_skipped_count += 1
                    return None
                pv = _extract_pending_verifications(gap_detail, meta)
                if pv is None:
                    pub_live = fetch_public_task_live_status(prob, tid, site)
                    if isinstance(pub_live, dict):
                        st_pub = str(pub_live.get("status") or "").strip().lower()
                        if pub_live.get("proved") is True or st_pub in _CLOSED_TASK_STATUSES:
                            return None
                        if _has_hard_flag(pub_live):
                            with hard_flag_skip_lock:
                                hard_flag_skipped_count += 1
                            return None
                        pv = _safe_int_val(pub_live.get("pending_verifications"))
                if pv is not None and pv > 0:
                    record_pending_cooldown(prob, tid, pv, source="backlog_public_api")
                    with pending_skip_lock:
                        pending_skipped_count += 1
                    return None
            rep = self._extract_reported_users(gap_detail)
            if rep is None:
                rep = self._extract_reported_users(meta)
            if rep is not None and rep > 0:
                return None
            # 0-token v3 show 预览：拦截已关闭、hard_flag、待核验以及 0 分/低于最低预期实得分门槛的题
            v3_prev = fetch_v3_task_preview(tid, site)
            exp_pts: int | None = None
            raw_pts: int | None = pts
            mult: float | None = None
            if isinstance(v3_prev, dict):
                st_v3 = str(v3_prev.get("status") or "").strip().lower()
                if v3_prev.get("proved") is True or st_v3 in _CLOSED_TASK_STATUSES:
                    return None
                if _has_hard_flag(v3_prev):
                    with hard_flag_skip_lock:
                        hard_flag_skipped_count += 1
                    return None
                if v3_prev.get("challenge_only"):
                    return None
                if not allow_pending:
                    pv_v3 = _safe_int_val(v3_prev.get("pending_verifications"))
                    if pv_v3 is not None and pv_v3 > 0:
                        record_pending_cooldown(prob, tid, pv_v3, source="backlog_v3")
                        with pending_skip_lock:
                            pending_skipped_count += 1
                        return None
                exp_pts = v3_prev.get("expected_points")
                raw_pts = v3_prev.get("raw_points") if isinstance(v3_prev.get("raw_points"), int) else pts
                mult = v3_prev.get("multiplier")
                if isinstance(v3_prev.get("points"), int):
                    pts = v3_prev["points"]

            # 方案 A：低分可做【难度：研究级】严检（points < max_points + 强化版 evaluate_gap_prefilter + battle_rating.dims.L <= 阈值）
            if is_low_pt_research_candidate:
                if not (isinstance(pts, int) and max_points > 0 and pts < max_points):
                    with research_skip_lock:
                        research_skipped_count += 1
                    return None
                # 合并 battle_rating 供 dims.L 判定
                live_meta_merged = dict(meta)
                if isinstance(pub_live, dict) and isinstance(pub_live.get("battle_rating"), dict) and not isinstance(live_meta_merged.get("battle_rating"), dict):
                    live_meta_merged["battle_rating"] = pub_live.get("battle_rating")
                ok_res, res_reason = evaluate_gap_prefilter(
                    gap_detail,
                    proved_ids=proved_ids_for_dep,
                    allow_research=allow_research,
                    allow_low_point_research=allow_low_point_research,
                    research_max_dim_l=research_max_dim_l,
                    allow_target=bool(cfg.get("allow_target")),
                    allow_pending=allow_pending,
                    max_points=max_points,
                    live_points=pts,
                    live_meta=live_meta_merged,
                    allow_zero_expected_points=bool(cfg.get("allow_zero_expected_points", False)),
                    min_expected_points=int(cfg.get("min_expected_points", 0) or 0),
                    v3_preview=v3_prev,
                )
                if not ok_res:
                    with research_skip_lock:
                        research_skipped_count += 1
                    return None
                with research_pass_lock:
                    research_passed_count += 1
                fp_tag = RESEARCH_DIFFICULTY_TAG_LABEL
                log(f"[存量扫荡] 低分可做研究级放行 [{prob}] {tid}（{res_reason}）")

            ok_pts, _pts_reason = evaluate_expected_points_gate(
                exp_pts,
                raw_pts,
                mult,
                allow_zero_expected_points=bool(cfg.get("allow_zero_expected_points", False)),
                min_expected_points=int(cfg.get("min_expected_points", 0) or 0),
            )
            if not ok_pts:
                with points_gate_skip_lock:
                    points_gate_skipped_count += 1
                return None

            snap = _build_prepare_snapshot(gap_detail, template=str(gap_detail.get("_prepare_template") or ""))
            item = {
                "id": tid,
                "points": pts,
                "expected_points": exp_pts,
                "raw_points": raw_pts,
                "multiplier": mult,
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
                                    expected_points=item.get("expected_points") if isinstance(item.get("expected_points"), int) else None,
                                    raw_points=item.get("raw_points") if isinstance(item.get("raw_points"), int) else (item.get("points") if isinstance(item.get("points"), int) else None),
                                    multiplier=item.get("multiplier") if isinstance(item.get("multiplier"), (int, float)) else None,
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
                    should_drain = self._new_dispatch_active == 0
                    pending_slots = list(self._deferred_released_slots) if should_drain else []
                    if should_drain:
                        self._deferred_released_slots.clear()
                if should_drain and self.guard.free_slots > 0 and pending_slots:
                    self._resume_deferred_slots_async(pending_slots)
            if queued_count > 0:
                self._trigger_handoff_if_waiting_async("backlog_enqueue")

        elapsed = time.monotonic() - t0
        extra_note = ""
        if skipped_overflow > 0:
            if not ov_enabled:
                extra_note = f"，溢出接力已关闭故略过其余 {skipped_overflow} 题"
            else:
                extra_note = f"，达到排队上限（{ov_max}）略过其余 {skipped_overflow} 题"
        filter_notes: list[str] = []
        if research_passed_count > 0:
            filter_notes.append(f"含低分可做研究级放行 {research_passed_count} 题")
        if research_skipped_count > 0:
            filter_notes.append(f"因研究级超分/红线/复杂度过滤 {research_skipped_count} 题")
        if pending_skipped_count > 0:
            filter_notes.append(f"因待核验/冷却过滤 {pending_skipped_count} 题")
        if hard_flag_skipped_count > 0:
            filter_notes.append(f"因 hard_flag 过滤 {hard_flag_skipped_count} 题")
        if dep_skipped_count > 0:
            filter_notes.append(f"因前置依赖未证完过滤 {dep_skipped_count} 题")
        if points_gate_skipped_count > 0:
            filter_notes.append(f"因预期实得分过滤 {points_gate_skipped_count} 题")
        filter_note_str = f"（{'，'.join(filter_notes)}）" if filter_notes else ""
        log(
            f"[存量扫荡] 扫描完成（{ok_desks}/{len(problems)} 台，耗时 {elapsed:.1f}s）："
            f"拉取开放题 {total_open_fetched} 道 -> 粗筛候选 {coarse_count} 道 -> 匹配命中 {len(matched)} 题{filter_note_str}，"
            f"已派发 {dispatched_count} 题进入槽位攻关，{queued_count} 题加入溢出接力队列{extra_note}。"
        )
        return {
            "ok": True,
            "ok_desks": ok_desks,
            "total_desks": len(problems),
            "open_fetched": total_open_fetched,
            "coarse_candidates": coarse_count,
            "matched": len(matched),
            "research_passed": research_passed_count,
            "research_skipped": research_skipped_count,
            "pending_skipped": pending_skipped_count,
            "hard_flag_skipped": hard_flag_skipped_count,
            "dep_skipped": dep_skipped_count,
            "points_gate_skipped": points_gate_skipped_count,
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
            if new_slots != old_slots:
                ok_slots, busy_above = self.guard.try_set_max_slots(new_slots)
                if not ok_slots:
                    busy_text = "、".join(f"#{i}" for i in busy_above)
                    raise ValueError(f"槽位 {busy_text} 正在运行中，请等待完成或先手动终止后再减少槽位")
            self._config = merged
            self._model_cfg = mcfg
            cfg_copy = dict(merged)
            cfg_copy["problems"] = list(merged["problems"])
            mcfg_copy = dict(mcfg)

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
                "expected_points": item.get("expected_points"),
                "raw_points": item.get("raw_points"),
                "multiplier": item.get("multiplier"),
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
        stats_scopes = self._compute_stats_scopes()
        stats_copy = dict(stats_scopes["session"])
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
            "github": self.get_github_snapshot(),
            "rule_alert": self.get_active_rule_alert(),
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
            "pending_receipts": self._get_pending_receipts_snapshot(),
            "overflow_queue": self._get_overflow_snapshot(),
            "rate_limit": self.get_rate_limit_snapshot(),
            "resubmit_queue": self._get_resubmit_snapshot(),
            "prewarm": get_prewarm_status(),
            "quota": quota_copy,
            "stats": stats_copy,
            "stats_scopes": stats_scopes,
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
    if args.interval < 10:
        log("警告：为遵守平台频率规范，已将轮询间隔下限修正为 10 秒。")
        args.interval = 10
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
