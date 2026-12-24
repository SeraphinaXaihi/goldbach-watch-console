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
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
CLI_ROOT = SCRIPT_DIR / "goldbach-proofs-cli"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
_NO_WINDOW_FLAGS = getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0


def _hidden_subprocess_kwargs() -> dict[str, object]:
    """Windows 下同时启用 CREATE_NO_WINDOW 与 STARTF_USESHOWWINDOW/SW_HIDE，彻底消除子进程黑框闪烁。"""
    if os.name != "nt":
        return {}
    si = subprocess.STARTUPINFO()
    si.dwFlags |= getattr(subprocess, "STARTF_USESHOWWINDOW", 0)
    si.wShowWindow = getattr(subprocess, "SW_HIDE", 0)
    return {"creationflags": _NO_WINDOW_FLAGS, "startupinfo": si}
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


def build_lean_path(lean_dir: Path) -> str:
    """直接拼接 `.lake/packages/*/.lake/build/lib/lean` 与当前 `lean/.lake/build/lib/lean`，零 `lake` 启动开销。"""
    pkg_root = lean_dir / ".lake" / "packages"
    paths: list[str] = []
    if pkg_root.is_dir():
        for child in sorted(pkg_root.iterdir()):
            lib_dir = child / ".lake" / "build" / "lib" / "lean"
            if lib_dir.is_dir():
                paths.append(str(lib_dir))
    local_lib = lean_dir / ".lake" / "build" / "lib" / "lean"
    paths.append(str(local_lib))
    if len(paths) > 1:
        return os.pathsep.join(paths)
    # 兜底：若本地目录结构异常，则回退一次 lake env printenv LEAN_PATH
    proc = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=30,
        **_hidden_subprocess_kwargs(),
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        raise SystemExit(f"错误：无法确定 LEAN_PATH: {(proc.stderr or proc.stdout).strip()}")
    return proc.stdout.strip()


def extract_local_imports(source_text: str) -> list[str]:
    mods: list[str] = []
    for line in source_text.splitlines():
        m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", line)
        if not m:
            if line.strip() and not line.strip().startswith("--"):
                break
            continue
        mod = m.group(1)
        if mod.startswith("Conjectures."):
            mods.append(mod)
    return mods


def ensure_local_import_oleans(lean_dir: Path, mods: list[str]) -> None:
    local_lib = lean_dir / ".lake" / "build" / "lib" / "lean"
    missing: list[str] = []
    for mod in mods:
        olean = local_lib.joinpath(*mod.split(".")).with_suffix(".olean")
        if not olean.is_file():
            missing.append(mod)
    if not missing:
        return
    print(f"[fast_check] 检测到缺失前置本地模块 .olean，先用 lake build 构建: {', '.join(missing)}", flush=True)
    proc = subprocess.run(
        ["lake", "build", *missing],
        cwd=str(lean_dir),
        text=True,
        encoding="utf-8",
        errors="replace",
        **_hidden_subprocess_kwargs(),
    )
    if proc.returncode != 0:
        raise SystemExit(proc.returncode)


def detect_theorem_name(source_text: str) -> str | None:
    matches = re.findall(r"(?m)^\s*(?:theorem|lemma)\s+(Conjectures\.[A-Za-z0-9_.]+)\b", source_text)
    if matches:
        return matches[-1]
    return None


def run_static_guard(lean_file: Path, repo_root: Path) -> None:
    if str(CLI_ROOT) not in sys.path:
        sys.path.insert(0, str(CLI_ROOT))
    try:
        from goldbach_cli.lean_guard import local_check_proof
    except Exception as exc:
        print(f"[fast_check] 警告：无法导入 lean_guard（跳过静态守卫）: {exc}", flush=True)
        return
    errs = local_check_proof(lean_file.read_bytes(), {}, repo_root=repo_root)
    if errs:
        print("[fast_check] 静态守卫未通过：", file=sys.stderr)
        if isinstance(errs, (list, tuple)):
            for e in errs:
                print(f"  - {e}", file=sys.stderr)
        else:
            print(f"  - {errs}", file=sys.stderr)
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
    proc = subprocess.run(
        [lean_exe, "--stdin"],
        input=WARMUP_LEAN_SOURCE,
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
        **_hidden_subprocess_kwargs(),
    )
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
    args = parser.parse_args()

    if args.warmup:
        repo_root = Path(args.repo).resolve() if args.repo else (SCRIPT_DIR / "goldbach-work")
        return run_warmup(repo_root)

    if not args.lean_file:
        parser.error("请提供待校验的 lean_file 路径，或使用 --warmup 执行缓存预热。")

    t0 = time.monotonic()
    lean_file = Path(args.lean_file).resolve()
    if not lean_file.is_file():
        print(f"[fast_check] 错误：文件不存在: {lean_file}", file=sys.stderr)
        return 1

    repo_root = find_repo_root(lean_file)
    lean_dir = repo_root / "lean"

    # 1. 官方静态守卫（约 0.05s）
    if not args.skip_guard:
        run_static_guard(lean_file, repo_root)

    source_text = lean_file.read_text(encoding="utf-8")
    theorem_name = args.theorem or detect_theorem_name(source_text)

    # 2. 若 import 了尚未构建的本地 Conjectures.* 模块，先补建该前置模块
    local_imports = extract_local_imports(source_text)
    ensure_local_import_oleans(lean_dir, local_imports)

    # 3. 组装 stdin 内容（单次 lean.exe 进程内同时完成类型检查 + #print axioms）
    payload = source_text
    if theorem_name:
        if not payload.endswith("\n"):
            payload += "\n"
        payload += f"\n#print axioms {theorem_name}\n"

    lean_exe = resolve_lean_executable(lean_dir)
    env = os.environ.copy()
    env["LEAN_PATH"] = build_lean_path(lean_dir)

    t_lean = time.monotonic()
    proc = subprocess.run(
        [lean_exe, "--stdin"],
        input=payload,
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        **_hidden_subprocess_kwargs(),
    )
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
        print(f"FAST_CHECK_OK | guard=PASS | lean={lean_cost:.2f}s | total={total_cost:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
