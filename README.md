# Goldbach Watch Console

面向 [Goldbach Proofs](https://www.goldbach.tech) 多研究台的 **Lean 4 自动化攻关与实时监控本地 Web 控制台**（零第三方 Python/前端依赖、单机开箱即用、兼容纯 CLI 模式）。

## 核心功能亮点

- **11 研究台并发监控与智能预筛**：支持全研究台增量轮询与一键「扫存量题」，内置“难度：简单 / 中等 / 困难”直通放行、研究级/前沿难题拦截、以及预筛 + `report` 双层 `pending_verifications > 0` 熔断。
- **多槽位并行攻关与热槽位预热**：支持 1~8 槽位独立 `git worktree` 并行攻关（共享只读 Mathlib 缓存）、面板一键增减槽位数、后台 Git 同步与空闲 Lean / Mathlib 页缓存预热（配合 [fast_check.py](fast_check.py) 极速单次校验）。
- **实时在途熔断与溢出接力队列**：独立后台巡检线程在待命态/运行态均自动巡检未提交在途槽位与排队列表，发现题目已关闭或他人抢先提交立即止损或清理，并支持队列手动指定空闲槽位派发、置顶与上限控制。
- **429 限流保全与零 Token 自动补交**：遭遇 `429: network_submission_limit` 时自动本地保全成品至独立待补交槽并释放槽位；按近 60 分钟 12 题滑动窗口自动零 Token 静默补交（绝不调用大模型）。
- **优雅桌面控制台体验**：纯原生单文件前端 [dashboard.html](dashboard.html)（浅色/深色主题切换、动态拉取 `agy models`、双模型组剩余额度仪表盘、单题流式日志查看器与历史战报），Windows 下支持无黑框独立应用窗口运行。
- **程序内版本提醒与一键无感热更新**：自动检测 GitHub 最新 Release，点击顶栏版本徽章即可查看更新日志并一键备份白名单核心文件、完成无感替换与自动重启。

## 运行环境要求

- **操作系统**：Windows 10 / 11（推荐，提供无黑框双击启动器；核心 Python 脚本亦兼容常规 CLI 环境）
- **Python**：Python 3.10+（仅使用标准库，**无需安装任何 `pip` 依赖**）
- **Lean 4 与 Git**：已安装 `git`、`elan` / Lean 4 工具链，并在同目录完成主仓库初始化
- **自动化代理 CLI**：已安装并登录 `agy`（若未安装则自动降级为剪贴板提示模式）

## 目录准备（依赖工具）

将本仓库解压或克隆到任意不含特殊限制的目录（例如 `D:\goldbach-console`），并在**同级目录**准备好官方 CLI 与工作仓库：

```text
<项目目录>/
├── watch_tasks.py          # 调度与监控核心引擎（兼容直接 CLI 运行）
├── web_server.py           # 本地零依赖 Web 服务（仅绑定 127.0.0.1）
├── dashboard.html          # 单文件前端控制台
├── fast_check.py           # Lean 4 极速静态守卫 + 内核类型检查工具
├── 启动控制台.vbs          # Windows 无黑框双击启动器
├── goldbach-proofs-cli/    # 官方 CLI 仓库（需包含 goldbach_cli.py）
└── goldbach-work/          # 主 Lean 仓库（由官方 CLI 初始化/克隆）
```

> 所有脚本均基于自身所在目录动态相对定位，无任何个人或盘符硬编码路径；`.watch_tasks_*.json`、日志目录与工作区均留在本地，不会随仓库同步。

## 启动方式

### 1. 推荐：Windows 双击无黑框启动
直接双击项目根目录下的 **`启动控制台.vbs`**，将静默拉起本地服务（默认 `http://127.0.0.1:8765`）并以独立应用窗口打开控制台。
- 内置单实例防多开：若后台已在运行，再次双击会直接唤醒已有控制台窗口。
- 默认启动后停留在**待命状态**，点击顶栏「开始轮询」或「扫存量题」即可按需开工。

### 2. 命令行启动
```powershell
# 启动 Web 控制台（默认待命）
python web_server.py --port 8765

# 或通过 watch_tasks.py 委派启动 Web 模式
python watch_tasks.py --web --port 8765

# 纯命令行模式（保持原 CLI 全部参数与行为）
python watch_tasks.py --parallel --max-parallel 2
```

## 程序内一键热更新

1. 控制台启动后会在后台静默检查 GitHub Releases 最新版本；有新版本时顶栏版本号旁会出现 **「发现新版本 vX.Y.Z」** 胶囊。
2. 点击版本号或新版本胶囊打开更新弹窗，可查看更新日志、手动触发「立即检查更新」或点击 **「一键更新并重启」**。
3. **安全护栏**：
   - 若当前仍有槽位处于攻关（`working`）或核验等待（`status_waiting`）状态，系统将拒绝更新以防中断在途任务；
   - 更新前自动将旧版核心文件备份至 `.update_backup/`，且**严格仅覆盖白名单核心文件**（`watch_tasks.py`、`web_server.py`、`dashboard.html`、`fast_check.py`、`启动控制台.vbs`、`README.md`），绝不触碰本地配置、历史战报、日志或 Lean 工作区；
   - 后台通过静默无黑框脚本自动完成文件替换并按原端口重启，前端遮罩探测到新服务上线后自动刷新页面生效。
