#!/usr/bin/env python3
"""极速 Lean 4 证明单次校验工具：静态守卫 + 直调 lean.exe 类型检查 + #print axioms 审计。

相比 `lake build` + 单独 `lake env lean` 两次冷启动（通常 60~100s），本工具：
1. 0.05s 先运行官方 `goldbach_cli.lean_guard.local_check_proof` 静态守卫；
2. 直接定位 `.elan` 工具链的 `lean.exe` 与 `.lake/packages` 组装 `LEAN_PATH`（跳过 5.8s 的 `lake env` 启动与全量依赖扫描）；
3. 通过 `--stdin` 在单次 `lean.exe` 进程内同时完成内核类型检查与 `#print axioms` 审计，且不生成无用的 `.olean/.ilean/.c`；
4. 若证明 `import` 了尚无本地 `.olean` 的 `Conjectures.*` 前置模块，自动补跑该前置模块的 `lake build` 后再执行校验。
"""

from __future__ import annotations

import argparse
import ctypes
import errno
import hashlib
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from contextlib import contextmanager
from pathlib import Path
from typing import Iterator

if os.name == "nt":
    import msvcrt
else:
    import fcntl

SCRIPT_DIR = Path(__file__).resolve().parent
CLI_ROOT = SCRIPT_DIR / "goldbach-proofs-cli"
_ENV_MAIN_REPO = os.environ.get("FAST_CHECK_MAIN_REPO", "").strip()
MAIN_REPO_ROOT = Path(_ENV_MAIN_REPO).resolve() if _ENV_MAIN_REPO else (SCRIPT_DIR / "goldbach-work")
OLEAN_BUILD_LOCK_FILE = SCRIPT_DIR / ".fast_check_olean_build.lock"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SHARED_GRH_ROOTS = frozenset({"Main", "Statements"})
SHARED_GRH_PREFIXES = ("Lib.", "New.")
LOCAL_LIB_ROOTS = frozenset({"ResearchSupport"})
LOCAL_LIB_PREFIXES = ("Conjectures.", "ResearchSupport.")
DEFAULT_LEAN_TIMEOUT_SECONDS = int(os.environ.get("FAST_CHECK_TIMEOUT", "300") or "300")
DEFAULT_LAKE_BUILD_TIMEOUT_SECONDS = int(os.environ.get("FAST_CHECK_LAKE_TIMEOUT", "600") or "600")
DEFAULT_LOCK_WAIT_TIMEOUT_SECONDS = 600.0
_NO_WINDOW_FLAGS = getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0
_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$")
_THEOREM_DECL_RE = re.compile(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+(Conjectures\.[A-Za-z0-9_.]+)\b")
_LOCK_RETRY_ERRNOS = frozenset(
    getattr(errno, name)
    for name in ("EACCES", "EAGAIN", "EDEADLK", "EWOULDBLOCK")
    if hasattr(errno, name)
)
_IDENT_CHAR_RE = re.compile(r"[A-Za-z0-9_]")


def _hidden_subprocess_kwargs() -> dict[str, object]:
    """Windows 下同时启用 CREATE_NO_WINDOW 与 STARTF_USESHOWWINDOW/SW_HIDE，彻底消除子进程黑框闪烁。"""
    if os.name != "nt":
        return {}
    si = subprocess.STARTUPINFO()
    si.dwFlags |= getattr(subprocess, "STARTF_USESHOWWINDOW", 0)
    si.wShowWindow = getattr(subprocess, "SW_HIDE", 0)
    return {"creationflags": _NO_WINDOW_FLAGS, "startupinfo": si}


def _kill_process_tree(proc: subprocess.Popen[str]) -> None:
    """强杀子进程及其整棵子进程树，彻底防止超时或中断后残留 lean.exe 耗尽内存。"""
    pid = getattr(proc, "pid", None)
    if proc.poll() is not None:
        return
    if os.name == "nt" and pid:
        try:
            subprocess.run(
                ["taskkill", "/F", "/T", "/PID", str(pid)],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=5,
                **_hidden_subprocess_kwargs(),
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
            proc.kill()
        except Exception:
            pass
    try:
        proc.wait(timeout=3.0)
    except Exception:
        pass


def _run_cmd_tree_safe(
    cmd: list[str],
    *,
    cwd: str | Path | None = None,
    env: dict[str, str] | None = None,
    input_text: str | None = None,
    timeout: float | None = None,
    capture_output: bool = True,
) -> subprocess.CompletedProcess[str]:
    """统一无黑框子进程执行封装：超时或异常中断时强杀整棵进程树，绝不遗留孤儿 lean.exe / lake。"""
    kwargs: dict[str, object] = dict(_hidden_subprocess_kwargs())
    if os.name != "nt":
        kwargs["start_new_session"] = True
    stdin_arg = subprocess.PIPE if input_text is not None else subprocess.DEVNULL
    out_arg = subprocess.PIPE if capture_output else None
    err_arg = subprocess.PIPE if capture_output else None
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        env=env,
        stdin=stdin_arg,
        stdout=out_arg,
        stderr=err_arg,
        text=True,
        encoding="utf-8",
        errors="replace",
        **kwargs,
    )
    try:
        stdout, stderr = proc.communicate(input=input_text, timeout=timeout)
        return subprocess.CompletedProcess(cmd, proc.returncode, stdout or "", stderr or "")
    except subprocess.TimeoutExpired:
        _kill_process_tree(proc)
        try:
            proc.communicate(timeout=2.0)
        except Exception:
            pass
        raise
    except BaseException:
        _kill_process_tree(proc)
        raise
WARMUP_LEAN_SOURCE = (
    "import Mathlib.Basic.Real.Basic\n"
    "import Mathlib.Analysis.SpecialFunctions.Log.Basic\n"
    "import Mathlib.Data.Finset.Card\n"
    "import Mathlib.Data.Finset.Powerset\n"
    "import Mathlib.Algebra.BigOperators.Group.Finset.Basic\n"
    "import Mathlib.Algebra.Order.BigOperators.Group.Finset\n"
    "import Mathlib.Tactic.Linarith\n"
    "import Mathlib.Tactic.Ring\n"
    "example : (1 : ℝ) + 1 = 2 := by ring\n"
)


def find_repo_root(lean_file: Path) -> Path:
    for parent in [lean_file.parent, *lean_file.parents]:
        if (parent / "lean" / "lean-toolchain").is_file():
            return parent
    raise SystemExit(f"错误：无法从 {lean_file} 向上定位包含 lean/lean-toolchain 的仓库根目录。")


def resolve_lean_executable(lean_dir: Path) -> str:
    tc_file = lean_dir / "lean-toolchain"
    if tc_file.is_file():
        tc_raw = tc_file.read_text(encoding="utf-8", errors="replace").strip()
        # 例如 leanprover/lean4:v4.36.0 -> leanprover--lean4---v4.36.0
        tc_dir_name = tc_raw.replace("/", "--").replace(":", "---")
        elan_home = Path(os.environ.get("ELAN_HOME") or (Path.home() / ".elan"))
        exe_name = "lean.exe" if os.name == "nt" else "lean"
        cand = elan_home / "toolchains" / tc_dir_name / "bin" / exe_name
        if cand.is_file():
            return str(cand)
    found = shutil.which("lean")
    if found:
        return found
    raise SystemExit("错误：未找到匹配 lean-toolchain 的 lean 可执行文件。")


def is_shared_grh_module(mod: str) -> bool:
    """判断模块是否属于主仓库只读共享的 GRH 库（Main / Statements / Lib.* / New.*）。"""
    return mod in SHARED_GRH_ROOTS or mod.startswith(SHARED_GRH_PREFIXES)


def is_local_repo_module(mod: str) -> bool:
    """判断模块是否属于仓库本地模块（Conjectures.* / ResearchSupport*）。"""
    return mod in LOCAL_LIB_ROOTS or mod.startswith(LOCAL_LIB_PREFIXES)


def _recommended_lean_threads() -> int:
    """按物理内存与 CPU 核数返回温和的 lean -j 线程数，防止多槽并发时撑爆 16GB 内存。"""
    env_override = os.environ.get("FAST_CHECK_LEAN_THREADS", "").strip()
    if env_override.isdigit():
        return max(1, min(int(env_override), 16))
    cpu = os.cpu_count() or 4
    total_gb = 16.0
    if os.name == "nt":
        try:
            class _MEMORYSTATUSEX(ctypes.Structure):
                _fields_ = [
                    ("dwLength", ctypes.c_ulong),
                    ("dwMemoryLoad", ctypes.c_ulong),
                    ("ullTotalPhys", ctypes.c_ulonglong),
                    ("ullAvailPhys", ctypes.c_ulonglong),
                    ("ullTotalPageFile", ctypes.c_ulonglong),
                    ("ullAvailPageFile", ctypes.c_ulonglong),
                    ("ullTotalVirtual", ctypes.c_ulonglong),
                    ("ullAvailVirtual", ctypes.c_ulonglong),
                    ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
                ]
            st = _MEMORYSTATUSEX()
            st.dwLength = ctypes.sizeof(_MEMORYSTATUSEX)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st)):
                total_gb = st.ullTotalPhys / (1024 ** 3)
        except Exception:
            pass
    cap = 4 if total_gb <= 20.0 else 6
    return max(1, min(cpu, cap))


@contextmanager
def _global_olean_build_lock(
    lock_file: Path = OLEAN_BUILD_LOCK_FILE,
    *,
    timeout: float = DEFAULT_LOCK_WAIT_TIMEOUT_SECONDS,
) -> Iterator[None]:
    """跨进程 OS 内核级文件锁（无缓冲 fd + 精确 errno 退避 + 超时防死等，进程强杀后内核自动释放）。"""
    lock_file.parent.mkdir(parents=True, exist_ok=True)
    open_flags = os.O_CREAT | os.O_RDWR | getattr(os, "O_BINARY", 0)
    fd = os.open(str(lock_file), open_flags)
    locked = False
    announced_wait = False
    deadline = time.monotonic() + max(10.0, float(timeout))
    try:
        while True:
            try:
                os.lseek(fd, 0, os.SEEK_SET)
                if os.name == "nt":
                    msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
                else:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                locked = True
                break
            except OSError as exc:
                if exc.errno not in _LOCK_RETRY_ERRNOS:
                    raise
                if time.monotonic() >= deadline:
                    raise TimeoutError(f"等待全局 .olean 构建锁超过 {timeout:.0f}s，已中止防死等") from exc
                if not announced_wait:
                    print("[fast_check] 另一槽位正在构建共享前置模块，静默等待构建锁释放后直接复用...", flush=True)
                    announced_wait = True
                time.sleep(0.25)
        yield
    finally:
        if locked:
            try:
                os.lseek(fd, 0, os.SEEK_SET)
                if os.name == "nt":
                    msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)
                else:
                    fcntl.flock(fd, fcntl.LOCK_UN)
            except OSError:
                pass
        try:
            os.close(fd)
        except OSError:
            pass


def _candidate_shared_grh_lib_dirs(repo_root: Path) -> list[Path]:
    """返回主仓库中可能存放只读 GRH .olean 的候选目录（优先顶层 build，兼容官方 dep-lib 解压的 Migrated build）。"""
    return [
        repo_root / "lean" / ".lake" / "build" / "lib" / "lean",
        repo_root / "lean" / "Migrated" / "lsernau" / "grh-lean" / "grh_show_term" / ".lake" / "build" / "lib" / "lean",
    ]


def get_shared_grh_lib_dir(lean_dir: Path, *, main_repo_root: Path | None = None) -> Path | None:
    """动态探测主仓库是否已预编译 GRH 共享库（优先 Main.olean，兼容 Statements.olean）；若与当前槽位不同则返回只读目录。"""
    repo_root = main_repo_root if main_repo_root is not None else MAIN_REPO_ROOT
    local_lib = lean_dir / ".lake" / "build" / "lib" / "lean"
    try:
        local_norm = os.path.normcase(str(local_lib.resolve()))
    except OSError:
        local_norm = os.path.normcase(str(local_lib))

    for marker in ("Main.olean", "Statements.olean"):
        for shared_lib in _candidate_shared_grh_lib_dirs(repo_root):
            if not (shared_lib / marker).is_file():
                continue
            try:
                shared_norm = os.path.normcase(str(shared_lib.resolve()))
            except OSError:
                shared_norm = os.path.normcase(str(shared_lib))
            if shared_norm == local_norm:
                return None
            return shared_lib
    return None


_FAST_FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("检测到未完成证明占位符 sorry / admit", re.compile(r"\b(?:sorry|admit|sorryAx)\b")),
    ("禁止新增自定义 axiom 声明", re.compile(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*axiom\b")),
    ("禁止使用 unsafe / implemented_by / native_decide / trustCompiler 等非受信特性", re.compile(r"\b(?:native_decide|implemented_by|Lean\.ofReduceBool|Lean\.trustCompiler|skipKernelTC)\b|^\s*unsafe\b", re.MULTILINE)),
    ("禁止使用 #exit 提前截断文件校验", re.compile(r"(?m)^\s*#exit\b")),
)


def _strip_lean_comments_and_strings(source_text: str) -> str:
    """快速剥离 Lean 4 行注释、嵌套块注释、双引号字符串与字符字面量，防止注释或 '\"' 字符引起误报/漏报。"""
    out: list[str] = []
    i = 0
    n = len(source_text)
    block_depth = 0
    in_str = False
    while i < n:
        ch = source_text[i]
        nxt = source_text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            nl = source_text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
            continue
        if ch == '"':
            in_str = True
            out.append('""')
            i += 1
            continue
        # Lean 4 单引号字符字面量（如 '"' 或 '\''），避免前接标识符后缀 x' 被误判
        if ch == "'" and (i == 0 or not _IDENT_CHAR_RE.match(source_text[i - 1])):
            if i + 3 < n and nxt == "\\" and source_text[i + 3] == "'":
                out.append("''")
                i += 4
                continue
            if i + 2 < n and nxt not in ("'", "\n", "\\") and source_text[i + 2] == "'":
                out.append("''")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def run_fast_static_preflight(source_text: str, *, expected_theorem: str | None = None) -> list[str]:
    """<0.01s 极速纯静态前置拦截（在启动 lean.exe 之前完成），拦截 sorry/admit/禁用公理与缺失目标定理。"""
    if not source_text or not source_text.strip():
        return ["证明文件内容为空"]
    stripped = _strip_lean_comments_and_strings(source_text)
    errors: list[str] = []
    for msg, pat in _FAST_FORBIDDEN_PATTERNS:
        if pat.search(stripped):
            errors.append(msg)
    if expected_theorem:
        decl_pat = re.compile(rf"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def)\s+{re.escape(expected_theorem)}\b")
        if not decl_pat.search(stripped):
            errors.append(f"文件中未找到目标定理声明 `{expected_theorem}`")
    return errors


def build_lean_path(
    lean_dir: Path,
    *,
    main_repo_root: Path | None = None,
    include_main_top_lib: bool = True,
) -> str:
    """拼接 LEAN_PATH：packages -> 当前槽位 build -> 主仓顶层共享 build -> 主仓只读 GRH 目录（槽位本地永远优先）。"""
    pkg_root = lean_dir / ".lake" / "packages"
    repo_root = main_repo_root if main_repo_root is not None else MAIN_REPO_ROOT
    local_lib = lean_dir / ".lake" / "build" / "lib" / "lean"
    main_top_lib = repo_root / "lean" / ".lake" / "build" / "lib" / "lean"
    shared_grh_lib = get_shared_grh_lib_dir(lean_dir, main_repo_root=repo_root)

    entries: list[str] = []
    seen: set[str] = set()

    def _add(p: Path | str) -> None:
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

    if pkg_root.is_dir():
        for child in sorted(pkg_root.iterdir()):
            lib_dir = child / ".lake" / "build" / "lib" / "lean"
            if lib_dir.is_dir():
                _add(lib_dir)

    if entries:
        _add(local_lib)
        if include_main_top_lib and main_top_lib.is_dir():
            _add(main_top_lib)
        if shared_grh_lib is not None:
            _add(shared_grh_lib)
        return os.pathsep.join(entries)

    # 兜底：若本地目录结构异常，则回退一次 lake env printenv LEAN_PATH
    try:
        proc = _run_cmd_tree_safe(
            ["lake", "env", "printenv", "LEAN_PATH"],
            cwd=lean_dir,
            timeout=30,
        )
    except subprocess.TimeoutExpired:
        raise SystemExit("错误：执行 lake env printenv LEAN_PATH 超时（30s）。")
    if proc.returncode != 0 or not proc.stdout.strip():
        raise SystemExit(f"错误：无法确定 LEAN_PATH: {(proc.stderr or proc.stdout).strip()}")
    for part in proc.stdout.strip().split(os.pathsep):
        _add(part)
    if include_main_top_lib and main_top_lib.is_dir():
        _add(main_top_lib)
    if shared_grh_lib is not None:
        _add(shared_grh_lib)
    return os.pathsep.join(entries)


def classify_local_imports(source_text: str) -> tuple[list[str], list[str]]:
    """区分两类本地依赖：(仓库本地 Conjectures.*/ResearchSupport* 模块列表, 主仓库只读 GRH 共享模块列表)。"""
    slot_local: list[str] = []
    shared_grh: list[str] = []
    seen_local: set[str] = set()
    seen_shared: set[str] = set()
    stripped_src = _strip_lean_comments_and_strings(source_text)
    for line in stripped_src.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        m = _IMPORT_RE.match(stripped)
        if not m:
            break
        mod = m.group(1)
        if is_local_repo_module(mod):
            if mod not in seen_local:
                seen_local.add(mod)
                slot_local.append(mod)
        elif is_shared_grh_module(mod):
            if mod not in seen_shared:
                seen_shared.add(mod)
                shared_grh.append(mod)
    return slot_local, shared_grh


def _read_toolchain_tag(lean_dir: Path) -> str:
    tc_file = lean_dir / "lean-toolchain"
    try:
        if tc_file.is_file():
            return tc_file.read_text(encoding="utf-8", errors="replace").strip()
    except OSError:
        pass
    return ""


def _file_sha256(path: Path) -> str:
    try:
        return hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError:
        return ""


def _olean_fastsha_path(olean_path: Path) -> Path:
    return olean_path.with_name(olean_path.name + ".fastsha")


def _write_fastsha_atomic(olean_path: Path, digest: str) -> None:
    if not digest:
        return
    try:
        sha_path = _olean_fastsha_path(olean_path)
        sha_tmp = sha_path.with_suffix(f".fastsha.tmp.{os.getpid()}")
        sha_tmp.write_text(digest, encoding="utf-8")
        os.replace(sha_tmp, sha_path)
    except OSError:
        pass


def _remove_stale_slot_olean(slot_olean: Path, src_path: Path, expected_sha: str) -> None:
    """当主仓共享 .olean 已最新时，清理槽位本地残留的过期 .olean，防止 LEAN_PATH 顺序遮蔽（Shadowing）。"""
    if not slot_olean.is_file():
        return
    if _is_olean_fresh(slot_olean, src_path, expected_sha):
        return
    try:
        slot_olean.unlink(missing_ok=True)
    except OSError:
        pass
    try:
        _olean_fastsha_path(slot_olean).unlink(missing_ok=True)
    except OSError:
        pass


def _is_olean_fresh(olean_path: Path, src_path: Path, expected_sha: str) -> bool:
    """判断现有 .olean 是否有效且与当前复合指纹（toolchain + 源码 + 传递依赖）精确一致。"""
    try:
        st_o = olean_path.stat()
        if st_o.st_size <= 0:
            return False
    except OSError:
        return False
    sha_file = _olean_fastsha_path(olean_path)
    if sha_file.is_file():
        try:
            return sha_file.read_text(encoding="utf-8", errors="replace").strip() == expected_sha
        except OSError:
            return False
    try:
        st_s = src_path.stat()
        return st_o.st_mtime >= (st_s.st_mtime - 1.0)
    except OSError:
        return True


def _collect_local_dependency_dag(
    lean_dir: Path,
    root_local_mods: list[str],
    initial_shared_grh: list[str],
    main_lean_dir: Path,
) -> tuple[list[str], list[str], dict[str, list[str]], dict[Path, str]]:
    """纯静态 DFS 收集全部传递本地依赖的拓扑顺序、直接依赖边、传递 GRH 模块及已读源码 SHA 缓存。"""
    topo_local: list[str] = []
    shared_grh: list[str] = list(dict.fromkeys(initial_shared_grh))
    shared_seen = set(shared_grh)
    deps_map: dict[str, list[str]] = {}
    sha_cache: dict[Path, str] = {}
    state: dict[str, int] = {}  # 1=visiting, 2=visited

    def _visit(mod: str) -> None:
        st = state.get(mod, 0)
        if st != 0:
            return
        state[mod] = 1
        rel_lean = Path(*mod.split(".")).with_suffix(".lean")
        src = lean_dir / rel_lean
        if not src.is_file():
            src = main_lean_dir / rel_lean
        child_local: list[str] = []
        if src.is_file():
            try:
                raw = src.read_bytes()
                sha_cache[src] = hashlib.sha256(raw).hexdigest()
                text = raw.decode("utf-8", errors="replace")
            except OSError:
                text = ""
            child_local, child_grh = classify_local_imports(text)
            for g in child_grh:
                if g not in shared_seen:
                    shared_seen.add(g)
                    shared_grh.append(g)
            for c in child_local:
                _visit(c)
        deps_map[mod] = child_local
        state[mod] = 2
        topo_local.append(mod)

    for m in root_local_mods:
        _visit(m)
    return topo_local, shared_grh, deps_map, sha_cache


def _batch_git_clean_tracked_files(lean_dir: Path, src_paths: list[Path]) -> set[Path]:
    """用最多 2 次 git 子进程批量判定一组源码文件是否均为干净已跟踪的仓库公共文件（替代 2N 次串行 git）。"""
    if not src_paths:
        return set()
    repo_root = lean_dir.parent.resolve()
    rel_to_src: dict[str, Path] = {}
    rel_list: list[str] = []
    for sp in src_paths:
        try:
            rel_posix = sp.resolve().relative_to(repo_root).as_posix()
        except Exception:
            continue
        if rel_posix not in rel_to_src:
            rel_to_src[rel_posix] = sp
            rel_list.append(rel_posix)
    if not rel_list:
        return set()
    try:
        cp_tracked = _run_cmd_tree_safe(
            ["git", "ls-files", "-z", "--", *rel_list],
            cwd=repo_root,
            timeout=10,
        )
        if cp_tracked.returncode != 0:
            return set()
        tracked = {p.strip() for p in (cp_tracked.stdout or "").split("\0") if p.strip()}
        if not tracked:
            return set()

        cp_dirty = _run_cmd_tree_safe(
            ["git", "status", "--porcelain", "-z", "--", *rel_list],
            cwd=repo_root,
            timeout=10,
        )
        if cp_dirty.returncode != 0:
            return set()
        dirty: set[str] = set()
        tokens = [t for t in (cp_dirty.stdout or "").split("\0") if t]
        idx = 0
        while idx < len(tokens):
            entry = tokens[idx]
            if len(entry) >= 4:
                status_xy = entry[:2]
                path_part = entry[3:].replace("\\", "/")
                dirty.add(path_part)
                if "R" in status_xy or "C" in status_xy:
                    idx += 1
                    if idx < len(tokens):
                        dirty.add(tokens[idx].replace("\\", "/"))
            idx += 1
        return {rel_to_src[r] for r in tracked if r in rel_to_src and r not in dirty}
    except Exception:
        return set()


def _resolve_module_plan(
    mod: str,
    lean_dir: Path,
    main_lean_dir: Path,
    *,
    sha_cache: dict[Path, str] | None = None,
    clean_tracked_set: set[Path] | None = None,
) -> tuple[bool, Path, Path, Path, str]:
    """确定模块的构建目标：(是否可共享沉淀至主仓, build_lean_dir, src_path, target_olean, src_sha)。

    即使主仓工作树尚未 fast-forward 到最新 origin/main，只要槽位中的该模块是干净已跟踪文件，
    仍将编好的 .olean 与精确复合指纹 (.fastsha) 沉淀至主仓共享 build 目录，供全部槽位 0s 复用。
    """
    rel_parts = mod.split(".")
    slot_src = lean_dir.joinpath(*rel_parts).with_suffix(".lean")
    main_src = main_lean_dir.joinpath(*rel_parts).with_suffix(".lean")
    slot_olean = (lean_dir / ".lake" / "build" / "lib" / "lean").joinpath(*rel_parts).with_suffix(".olean")
    main_olean = (main_lean_dir / ".lake" / "build" / "lib" / "lean").joinpath(*rel_parts).with_suffix(".olean")

    cache = sha_cache if sha_cache is not None else {}

    def _get_sha(p: Path) -> str:
        if p in cache:
            return cache[p]
        val = _file_sha256(p) if p.is_file() else ""
        cache[p] = val
        return val

    slot_sha = _get_sha(slot_src)
    main_sha = _get_sha(main_src)

    # 1. 主仓与槽位源码完全一致（或仅主仓存在）-> 直接在主仓构建并共享
    if main_src.is_file() and main_sha and (not slot_src.is_file() or slot_sha == main_sha):
        return True, main_lean_dir, main_src, main_olean, main_sha

    # 2. 槽位已切到更新的 origin/main（主仓工作树落后）：若该文件在槽位是干净已跟踪文件，
    #    用槽位源码直编，但将 .olean + .fastsha 沉淀到主仓共享目录，其余同版本槽位凭复合指纹精确 0s 复用
    is_clean = (
        (slot_src in clean_tracked_set)
        if clean_tracked_set is not None
        else (slot_src in _batch_git_clean_tracked_files(lean_dir, [slot_src]))
    )
    if slot_src.is_file() and slot_sha and is_clean:
        return True, lean_dir, slot_src, main_olean, slot_sha

    # 3. 槽位私改或未跟踪模块 -> 仅编在槽位私有目录，绝不污染主仓共享缓存
    return False, lean_dir, slot_src, slot_olean, slot_sha


def _build_single_module_olean(
    lean_exe: str,
    mod: str,
    build_lean_dir: Path,
    src_path: Path,
    target_olean: Path,
    composite_sha: str,
    *,
    is_main_shared: bool,
    main_repo_root: Path,
    threads: int,
    timeout: float = DEFAULT_LEAN_TIMEOUT_SECONDS,
) -> float:
    """直接调用 lean.exe -R -j -o 原子生成单个前置模块的 .olean，完全绕过 lake 20k trace 扫描与锁冲突。"""
    t0 = time.monotonic()
    target_olean.parent.mkdir(parents=True, exist_ok=True)
    tmp_olean = target_olean.with_name(f"{target_olean.name}.tmp.{os.getpid()}")
    env = os.environ.copy()
    is_building_in_main = False
    try:
        is_building_in_main = os.path.normcase(str(build_lean_dir.resolve())) == os.path.normcase(str((main_repo_root / "lean").resolve()))
    except OSError:
        pass
    env["LEAN_PATH"] = build_lean_path(
        build_lean_dir,
        main_repo_root=main_repo_root,
        include_main_top_lib=not is_building_in_main,
    )
    try:
        try:
            proc = _run_cmd_tree_safe(
                [lean_exe, "-R", str(build_lean_dir), "-j", str(threads), "-o", str(tmp_olean), str(src_path)],
                cwd=build_lean_dir,
                env=env,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            print(f"[fast_check] 直编前置模块 {mod} 超时（>{timeout:.0f}s），已强杀 lean 进程树。", file=sys.stderr, flush=True)
            raise SystemExit(124)
        if proc.returncode != 0 or not tmp_olean.is_file():
            err_text = ((proc.stderr or "") + ("\n" + proc.stdout if proc.stdout else "")).strip()
            print(f"[fast_check] 直编前置模块 {mod} 失败 (exit={proc.returncode}):", file=sys.stderr, flush=True)
            if err_text:
                print(err_text[:1200], file=sys.stderr, flush=True)
            try:
                tmp_olean.unlink(missing_ok=True)
            except OSError:
                pass
            raise SystemExit(proc.returncode or 1)
        os.replace(tmp_olean, target_olean)
        _write_fastsha_atomic(target_olean, composite_sha)
        return time.monotonic() - t0
    finally:
        try:
            if tmp_olean.is_file():
                tmp_olean.unlink(missing_ok=True)
        except OSError:
            pass


def ensure_local_import_oleans(
    lean_dir: Path,
    mods: list[str],
    *,
    shared_grh_mods: list[str] | None = None,
    main_repo_root: Path | None = None,
    lock_file: Path = OLEAN_BUILD_LOCK_FILE,
    lean_timeout: float = DEFAULT_LEAN_TIMEOUT_SECONDS,
    lake_timeout: float = DEFAULT_LAKE_BUILD_TIMEOUT_SECONDS,
) -> bool:
    """递归检查并加全局锁串行直编缺失本地模块（公共前置沉淀至主仓，跨槽位 0 秒复用，彻底杜绝并发 lake OOM 与 trace 冲突）。"""
    local_lib = lean_dir / ".lake" / "build" / "lib" / "lean"
    repo_root = main_repo_root if main_repo_root is not None else MAIN_REPO_ROOT
    main_lean_dir = repo_root / "lean"

    slot_mods: list[str] = []
    shared_mods: list[str] = list(shared_grh_mods or [])
    for mod in mods:
        if is_shared_grh_module(mod):
            if mod not in shared_mods:
                shared_mods.append(mod)
        elif is_local_repo_module(mod):
            if mod not in slot_mods:
                slot_mods.append(mod)

    # 1. 递归扫描全部传递本地依赖、直接依赖边与 GRH 依赖（单次读盘缓存，纯文本扫描 <5ms）
    topo_local, all_shared_grh, deps_map, sha_cache = _collect_local_dependency_dag(
        lean_dir, slot_mods, shared_mods, main_lean_dir
    )

    # 2. 主仓库只读共享 GRH 库校验：严禁在 slot-* 槽位内触发 lake build Main
    candidate_main_libs = _candidate_shared_grh_lib_dirs(repo_root)
    missing_shared: list[str] = []
    for mod in all_shared_grh:
        rel_olean = Path(*mod.split(".")).with_suffix(".olean")
        if not (local_lib / rel_olean).is_file() and not any((ml / rel_olean).is_file() for ml in candidate_main_libs):
            missing_shared.append(mod)
    if missing_shared:
        print(
            f"[fast_check] 错误：引用了主仓库共享 GRH 模块 {', '.join(missing_shared)}，"
            f"但未检测到已预构建的 .olean（严禁在并发槽位内执行 lake build Main）。"
            f"请先在主仓库 {main_lean_dir} 执行一次 `lake build Main`。",
            file=sys.stderr,
            flush=True,
        )
        raise SystemExit(5)

    if not topo_local:
        return False

    # 3. 批量一次判定所有需检查的槽位源码是否干净已跟踪（将 2N 次 git 压缩为最多 2 次）
    need_git_check: list[Path] = []
    for m in topo_local:
        rel_parts = m.split(".")
        s_src = lean_dir.joinpath(*rel_parts).with_suffix(".lean")
        m_src = main_lean_dir.joinpath(*rel_parts).with_suffix(".lean")
        if s_src.is_file():
            s_sha = sha_cache.get(s_src) or _file_sha256(s_src)
            sha_cache[s_src] = s_sha
            m_sha = (sha_cache.get(m_src) or (_file_sha256(m_src) if m_src.is_file() else ""))
            sha_cache[m_src] = m_sha
            if not (m_src.is_file() and m_sha and s_sha == m_sha):
                need_git_check.append(s_src)
    clean_tracked_set = _batch_git_clean_tracked_files(lean_dir, need_git_check)

    # 4. 生成拓扑序构建计划与传递复合指纹（toolchain + 源码 SHA + 所有直接本地依赖复合指纹）
    toolchain_tag = _read_toolchain_tag(lean_dir)
    raw_plans = {
        m: _resolve_module_plan(
            m,
            lean_dir,
            main_lean_dir,
            sha_cache=sha_cache,
            clean_tracked_set=clean_tracked_set,
        )
        for m in topo_local
    }
    composite_shas: dict[str, str] = {}
    for m in topo_local:
        src_sha = raw_plans[m][4]
        dep_sig = ",".join(f"{d}:{composite_shas.get(d, '')}" for d in sorted(deps_map.get(m, [])))
        comp_payload = f"v2\n{toolchain_tag}\n{src_sha}\n{dep_sig}".encode("utf-8")
        composite_shas[m] = hashlib.sha256(comp_payload).hexdigest()

    plans = {
        m: (raw_plans[m][0], raw_plans[m][1], raw_plans[m][2], raw_plans[m][3], composite_shas[m])
        for m in topo_local
    }
    reused_main_local = any(plan[0] for plan in plans.values())

    def _module_ready(mod: str, rebuilt_set: set[str] | None = None) -> bool:
        if rebuilt_set and any(d in rebuilt_set for d in deps_map.get(mod, [])):
            return False
        can_share_main, _bdir, src_path, target_olean, comp_sha = plans[mod]
        slot_olean = (lean_dir / ".lake" / "build" / "lib" / "lean").joinpath(*mod.split(".")).with_suffix(".olean")
        if not src_path.is_file():
            return target_olean.is_file() or slot_olean.is_file()
        if can_share_main:
            main_fresh = _is_olean_fresh(target_olean, src_path, comp_sha)
            if main_fresh:
                # 若主仓共享 .olean 已最新，清除槽位本地残留过期 .olean，防止 LEAN_PATH 遮蔽
                if slot_olean != target_olean:
                    _remove_stale_slot_olean(slot_olean, src_path, comp_sha)
                return True
            return _is_olean_fresh(slot_olean, src_path, comp_sha)
        return _is_olean_fresh(target_olean, src_path, comp_sha)

    missing_initial = [m for m in topo_local if not _module_ready(m)]
    if not missing_initial:
        return reused_main_local

    # 5. 加跨进程全局锁串行构建缺失模块（Double-Checked Locking：等锁期间若其他槽位已编入主仓则直接跳过复用）
    lean_exe = resolve_lean_executable(lean_dir)
    threads = _recommended_lean_threads()
    DIRECT_BUILD_MAX_MODULES = 4
    with _global_olean_build_lock(lock_file):
        missing_now = [m for m in topo_local if not _module_ready(m)]
        if not missing_now:
            print("[fast_check] 已直接复用另一槽位刚沉淀至主仓的前置 .olean，0s 跳过重复构建。", flush=True)
            return reused_main_local

        t_all = time.monotonic()
        if len(missing_now) <= DIRECT_BUILD_MAX_MODULES:
            print(
                f"[fast_check] 检测到 {len(missing_now)} 个缺失前置模块，加锁直编（lean -j {threads}，跳过 lake 20k trace）："
                f"{', '.join(missing_now)}",
                flush=True,
            )
            rebuilt_mods: set[str] = set()
            for idx, mod in enumerate(missing_now, 1):
                can_share_main, build_lean_dir, src_path, target_olean, comp_sha = plans[mod]
                if not src_path.is_file():
                    print(f"[fast_check] 错误：缺失前置模块源码 {mod}（{src_path}）", file=sys.stderr, flush=True)
                    raise SystemExit(1)
                cost = _build_single_module_olean(
                    lean_exe,
                    mod,
                    build_lean_dir,
                    src_path,
                    target_olean,
                    comp_sha,
                    is_main_shared=can_share_main,
                    main_repo_root=repo_root,
                    threads=threads,
                    timeout=lean_timeout,
                )
                rebuilt_mods.add(mod)
                if can_share_main:
                    slot_olean = (lean_dir / ".lake" / "build" / "lib" / "lean").joinpath(*mod.split(".")).with_suffix(".olean")
                    if slot_olean != target_olean:
                        _remove_stale_slot_olean(slot_olean, src_path, comp_sha)
                scope_tag = "主仓共享" if can_share_main else "槽位私有"
                print(f"[fast_check] ({idx}/{len(missing_now)}) 已生成 {scope_tag} .olean: {mod} ({cost:.2f}s)", flush=True)
            print(f"[fast_check] 前置模块直编全部完成，共 {len(missing_now)} 个（总计 {time.monotonic() - t_all:.2f}s）。", flush=True)
        else:
            # 缺失传递模块 > 4 个时（整棵大依赖树）：按实际源码所在目录在全局锁内串行 lake build :olean，
            # 彻底杜绝多槽位并发 lake OOM 与共享 .trace 撞车 error code 22；编完后补写复合指纹 .fastsha 并沉淀公共 .olean 至主仓
            missing_set = set(missing_now)
            main_dir_targets = [m for m in slot_mods if m in missing_set and plans[m][1] == main_lean_dir]
            slot_dir_targets = [m for m in slot_mods if m in missing_set and plans[m][1] != main_lean_dir]
            if not main_dir_targets and not slot_dir_targets:
                for m in reversed(missing_now):
                    (main_dir_targets if plans[m][1] == main_lean_dir else slot_dir_targets).append(m)
            for scope_label, build_dir, targets, is_main_dir in (
                ("主仓共享", main_lean_dir, main_dir_targets, True),
                ("槽位", lean_dir, slot_dir_targets, False),
            ):
                if not targets:
                    continue
                facet_targets = [f"{m}:olean" for m in targets]
                print(
                    f"[fast_check] 检测到 {len(missing_now)} 个缺失传递前置模块，在{scope_label}目录加锁串行 lake build :olean："
                    f"{', '.join(targets)}",
                    flush=True,
                )
                env = os.environ.copy()
                env["LEAN_PATH"] = build_lean_path(
                    build_dir,
                    main_repo_root=repo_root,
                    include_main_top_lib=not is_main_dir,
                )
                try:
                    proc = _run_cmd_tree_safe(
                        ["lake", "build", *facet_targets],
                        cwd=build_dir,
                        env=env,
                        timeout=lake_timeout,
                        capture_output=False,
                    )
                except subprocess.TimeoutExpired:
                    print(f"[fast_check] lake build :olean 超时（>{lake_timeout:.0f}s），已强杀进程树。", file=sys.stderr, flush=True)
                    raise SystemExit(124)
                if proc.returncode != 0:
                    raise SystemExit(proc.returncode)
                if is_main_dir:
                    for m in missing_now:
                        can_share, _bdir, src_p, target_main_olean, comp_sha = plans[m]
                        if can_share and comp_sha and target_main_olean.is_file():
                            _write_fastsha_atomic(target_main_olean, comp_sha)
                            slot_ol = (lean_dir / ".lake" / "build" / "lib" / "lean").joinpath(*m.split(".")).with_suffix(".olean")
                            if slot_ol != target_main_olean:
                                _remove_stale_slot_olean(slot_ol, src_p, comp_sha)
                else:
                    # 将槽位中编出的干净公共模块 .olean 原子沉淀至主仓共享目录，供后续槽位按复合指纹 0s 复用
                    synced_cnt = 0
                    for m in missing_now:
                        can_share, _bdir, src_p, target_main_olean, comp_sha = plans[m]
                        if not can_share or not comp_sha:
                            continue
                        slot_built = (lean_dir / ".lake" / "build" / "lib" / "lean").joinpath(*m.split(".")).with_suffix(".olean")
                        if not slot_built.is_file():
                            continue
                        try:
                            target_main_olean.parent.mkdir(parents=True, exist_ok=True)
                            tmp_cp = target_main_olean.with_name(f"{target_main_olean.name}.sync.{os.getpid()}")
                            shutil.copy2(slot_built, tmp_cp)
                            os.replace(tmp_cp, target_main_olean)
                            _write_fastsha_atomic(target_main_olean, comp_sha)
                            _write_fastsha_atomic(slot_built, comp_sha)
                            synced_cnt += 1
                        except OSError:
                            pass
                    if synced_cnt > 0:
                        print(f"[fast_check] 已将 {synced_cnt} 个公共前置 .olean 沉淀至主仓共享缓存。", flush=True)
            print(f"[fast_check] 缺失大依赖树构建完成（总计 {time.monotonic() - t_all:.2f}s），后续槽位将 0s 复用。", flush=True)
    return reused_main_local


def detect_theorem_name(source_text: str) -> str | None:
    stripped = _strip_lean_comments_and_strings(source_text)
    matches = _THEOREM_DECL_RE.findall(stripped)
    return matches[-1] if matches else None


def run_static_guard(raw_bytes: bytes, repo_root: Path) -> None:
    if str(CLI_ROOT) not in sys.path:
        sys.path.insert(0, str(CLI_ROOT))
    try:
        from goldbach_cli.lean_guard import local_check_proof
    except Exception as exc:
        print(f"[fast_check] 警告：无法导入 lean_guard（跳过静态守卫）: {exc}", flush=True)
        return
    errs = local_check_proof(raw_bytes, {}, repo_root=repo_root)
    if errs:
        print("[fast_check] 静态守卫未通过：", file=sys.stderr)
        for e in (errs if isinstance(errs, (list, tuple)) else [errs]):
            print(f"  - {e}", file=sys.stderr)
        raise SystemExit(2)


def parse_axioms_from_output(output: str, theorem_name: str) -> tuple[bool, list[str] | None]:
    """解析 `#print axioms` 输出，返回 (是否命中公理行, 公理列表或 None)。"""
    m_none = re.search(
        rf"'{re.escape(theorem_name)}'\s+does not depend on any axioms",
        output,
    )
    if m_none:
        return True, []
    m_list = re.search(
        rf"'{re.escape(theorem_name)}'\s+depends on axioms:\s*\[([^\]]*)\]",
        output,
    )
    if m_list:
        raw = m_list.group(1).strip()
        items = [x.strip() for x in raw.split(",") if x.strip()] if raw else []
        return True, items
    return False, None


def run_warmup(repo_root: Path) -> int:
    """加载高频 Mathlib 核心 .olean 进入 OS 页面缓存，消除长时间挂机后的 Lean 冷启动卡顿。"""
    lean_dir = repo_root / "lean"
    if not (lean_dir / "lean-toolchain").is_file():
        print(f"[fast_check] 错误：未在 {repo_root} 找到 lean/lean-toolchain。", file=sys.stderr)
        return 1
    t0 = time.monotonic()
    lean_exe = resolve_lean_executable(lean_dir)
    env = os.environ.copy()
    env["LEAN_PATH"] = build_lean_path(lean_dir)
    try:
        proc = _run_cmd_tree_safe(
            [lean_exe, "--stdin"],
            cwd=lean_dir,
            env=env,
            input_text=WARMUP_LEAN_SOURCE,
            timeout=120,
        )
    except subprocess.TimeoutExpired:
        print(f"[fast_check] 预热超时 (>120s)，已强杀 lean 进程树。", file=sys.stderr)
        return 124
    cost = time.monotonic() - t0
    if proc.returncode != 0:
        err = ((proc.stderr or proc.stdout).strip().splitlines() or ["unknown error"])[0]
        print(f"[fast_check] 预热失败 (exit={proc.returncode}, {cost:.2f}s): {err}", file=sys.stderr)
        return proc.returncode
    print(f"FAST_CHECK_WARMUP_OK | lean={cost:.2f}s")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="极速 Lean 4 单次静态守卫 + 内核类型检查 + 公理审计")
    parser.add_argument("lean_file", nargs="?", default=None, help="待校验的 .lean 证明文件路径")
    parser.add_argument(
        "--warmup",
        action="store_true",
        help="预热 lean.exe 与高频 Mathlib .olean 至系统页缓存（不检查具体证明文件）",
    )
    parser.add_argument(
        "--repo",
        default=None,
        help="配合 --warmup 指定仓库根目录（默认同级 goldbach-work）",
    )
    parser.add_argument(
        "--theorem",
        default=None,
        help="要审计公理的定理全名（默认自动匹配文件中 `theorem Conjectures.*`）",
    )
    parser.add_argument(
        "--skip-guard",
        action="store_true",
        help="跳过官方 lean_guard 静态守卫（仅做内核类型检查与公理审计）",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=DEFAULT_LEAN_TIMEOUT_SECONDS,
        help=f"单次 lean 校验最大超时秒数（默认 {DEFAULT_LEAN_TIMEOUT_SECONDS}s，超时自动强杀进程树）",
    )
    args = parser.parse_args()

    if args.warmup:
        repo_root = Path(args.repo).resolve() if args.repo else MAIN_REPO_ROOT
        return run_warmup(repo_root)

    if not args.lean_file:
        parser.error("请提供待校验的 lean_file 路径，或使用 --warmup 执行缓存预热。")

    t0 = time.monotonic()
    lean_file = Path(args.lean_file).resolve()
    if not lean_file.is_file():
        print(f"[fast_check] 错误：文件不存在: {lean_file}", file=sys.stderr)
        return 1

    raw_bytes = lean_file.read_bytes()
    source_text = raw_bytes.decode("utf-8")

    # 1. <0.01s 极速内置前置静态拦截（绝不为含 sorry/admit/禁用公理/缺声明的文件启动 lean.exe）
    preflight_errs = run_fast_static_preflight(source_text, expected_theorem=args.theorem)
    if preflight_errs:
        print("[fast_check] 极速前置静态拦截未通过（未启动 lean.exe）：", file=sys.stderr)
        for e in preflight_errs:
            print(f"  - {e}", file=sys.stderr)
        return 2

    repo_root = find_repo_root(lean_file)
    lean_dir = repo_root / "lean"

    # 2. 官方静态守卫（约 0.05s）
    if not args.skip_guard:
        run_static_guard(raw_bytes, repo_root)

    theorem_name = args.theorem or detect_theorem_name(source_text)

    # 3. 区分槽位本地 Conjectures.* 模块与主仓库只读 GRH 共享库（严禁在槽位内 lake build Main）
    slot_local_mods, shared_grh_mods = classify_local_imports(source_text)
    lean_timeout = max(30, int(args.timeout or DEFAULT_LEAN_TIMEOUT_SECONDS))
    reused_main_local = ensure_local_import_oleans(
        lean_dir,
        slot_local_mods,
        shared_grh_mods=shared_grh_mods,
        lean_timeout=lean_timeout,
    )

    # 4. 组装 stdin 内容（单次 lean.exe 进程内同时完成类型检查 + #print axioms；统一 LF 防止 Windows CRLF 报错）
    payload = source_text.replace("\r\n", "\n")
    if theorem_name:
        if not payload.endswith("\n"):
            payload += "\n"
        payload += f"\n#print axioms {theorem_name}\n"

    lean_exe = resolve_lean_executable(lean_dir)
    env = os.environ.copy()
    lean_path = build_lean_path(lean_dir)
    if reused_main_local:
        main_top_lib = str(MAIN_REPO_ROOT / "lean" / ".lake" / "build" / "lib" / "lean")
        existing_norm = {os.path.normcase(p) for p in lean_path.split(os.pathsep) if p}
        if os.path.normcase(main_top_lib) not in existing_norm:
            lean_path = lean_path + os.pathsep + main_top_lib
    env["LEAN_PATH"] = lean_path

    t_lean = time.monotonic()
    threads = _recommended_lean_threads()
    try:
        proc = _run_cmd_tree_safe(
            [lean_exe, "-j", str(threads), "--stdin"],
            cwd=lean_dir,
            env=env,
            input_text=payload,
            timeout=lean_timeout,
        )
    except subprocess.TimeoutExpired:
        print(f"[fast_check] 校验超时 (>{lean_timeout}s)，已强杀 lean 进程树。", file=sys.stderr)
        return 124
    lean_cost = time.monotonic() - t_lean
    total_cost = time.monotonic() - t0

    combined = (proc.stdout or "") + (("\n" + proc.stderr) if proc.stderr else "")
    if proc.returncode != 0:
        if combined.strip():
            print(combined.strip(), file=sys.stderr)
        print(f"[fast_check] 校验失败 (exit={proc.returncode}, lean={lean_cost:.2f}s, total={total_cost:.2f}s)", file=sys.stderr)
        return proc.returncode

    if theorem_name:
        found, axioms = parse_axioms_from_output(combined, theorem_name)
        if not found or axioms is None:
            print(combined.strip(), file=sys.stderr)
            print(f"[fast_check] 错误：未在输出中检测到 `{theorem_name}` 的公理列表。", file=sys.stderr)
            return 3
        illegal = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if illegal:
            print(
                f"[fast_check] 公理审计失败：`{theorem_name}` 含禁用/非标准公理 {illegal}（全部={axioms}）",
                file=sys.stderr,
            )
            return 4
        print(
            f"FAST_CHECK_OK | guard=PASS | theorem={theorem_name} | "
            f"axioms={axioms} | lean={lean_cost:.2f}s | total={total_cost:.2f}s"
        )
    else:
        print(f"FAST_CHECK_OK | guard=PASS | axioms=SKIPPED | lean={lean_cost:.2f}s | total={total_cost:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
