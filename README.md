# Goldbach Watch Console

面向 [Goldbach Proofs](https://www.goldbach.tech) 多研究台的 **Lean 4 自动化抢题攻关与本地桌面/Web 控制台**（`v2.1.3`）。

核心引擎完全基于 **Python 3.10+ 标准库 + 原生单文件 HTML/CSS/JS** 实现，无需强制安装任何第三方 `pip` 或前端包，开箱即用，并 100% 兼容纯命令行（CLI）模式；Windows 下可选安装 `pywebview` 解锁系统原生 Edge WebView2 桌面窗口、专属紫色图标与 0ms 无感深浅标题栏变色。

---

## 目录

- [核心功能一览](#核心功能一览)
- [快速开始（新手开箱指南）](#快速开始新手开箱指南)
- [控制台界面与日常操作](#控制台界面与日常操作)
- [进阶机制详解](#进阶机制详解)
  - [防 429 自适应令牌桶与极速轮询](#防-429-自适应令牌桶与极速轮询)
  - [多层级预筛与实时止损熔断](#多层级预筛与实时止损熔断)
  - [跨槽位 `.olean` 共享、防 OOM 与 GRH 引擎](#跨槽位-olean-共享防-oom-与-grh-引擎)
  - [429 限流保全与零 Token 自动补交](#429-限流保全与零-token-自动补交)
  - [远程手机监控与公网穿透](#远程手机监控与公网穿透)
- [命令行参数速查](#命令行参数速查)
  - [Web 控制台服务 (`web_server.py`)](#web-控制台服务-web_serverpy)
  - [调度核心与纯 CLI 模式 (`watch_tasks.py`)](#调度核心与纯-cli-模式-watch_taskspy)
  - [Lean 4 极速校验工具 (`fast_check.py`)](#lean-4-极速校验工具-fast_checkpy)
- [环境变量与本地文件说明](#环境变量与本地文件说明)
- [本地 HTTP / SSE 接口概览](#本地-http--sse-接口概览)
- [程序内一键热更新](#程序内一键热更新)
- [常见问题排查 (FAQ)](#常见问题排查-faq)

---

## 核心功能一览

- **11 研究台极速防 429 轮询（支持 HTTP 代理隧道）**：进程内单连接 HTTPS Keep-Alive（原生支持 HTTP CONNECT 代理隧道，尊重 `NO_PROXY`）+ 内存 `manifest` 缓存（与官方 CLI 缓存互通）+ `9 req/min`（无延迟突发 `2`）自适应错峰令牌桶与慢排队自感知，单轮扫描仅 **~0.3~0.5s**，彻底告别 Nginx 6 秒排队与 `429`。
- **智能预筛、低分可做研究级精细放行、观察池回流与全链路 0-Token 待核验熔断**：
  - 支持“难度：简单 / 中等 / 困难”精确标签直通放行、前置依赖未完成硬过滤、`hard_flag` 超难题全链路过滤（常规轮询与一键「扫存量题」口径统一）；
  - 精细判定 `【难度：研究级】`：强化拦截高频无解研究级红线（`核心缺口`、`方法征集`、`研究猜想`、`奇异级数`、`L-函数零点`、无前置拆解的充分大偶数素数渐近问题等），同时支持默认开启、可配置地精准放行低分、无 `hard_flag`、低复杂度（`battle_rating.dims.L <= 22`）的自包含研究级题；存量扫荡前置拦截超分老题并收敛跳过日志；
  - 新增轻量有界 **解锁/回流观察池**（上限 128 条、6h 过期）：自动记录因前置依赖未证完或他人待核验而临时跳过的题，在空闲槽位且非限流态按需低开销复查，前置引理 `proved` 解锁或待核验回零后重走完整预筛自动重派；
  - 接入 `v3 show` 与平台分段计分规则，0-Token 拦截折算归零题与低于门槛的题目（可配置放行 0 分题或自定义最低预期实得分）；
  - 接入官网公开只读实时接口（`GET {site}{prefix}/api/task?lemma={id}`，内置 18s LRU 缓存与 429 自动冷却），实现预筛、派发前复核、排队巡检、在途巡检与存量扫荡全链路 **0-Token 拦截 `pending_verifications > 0`**，并配合 **5 分钟短期冷却表**防止短时间重复撞同一题；
- **多槽位并行攻关与极速 Lean 4 校验**：
  - 支持 `1~8` 槽位独立 `git worktree` 并行攻关，面板一键增减槽位数（防误删活跃槽位，扩容自动从队列补位），底层采用 OS 级跨进程槽位互斥锁；
  - [fast_check.py](fast_check.py) 内置 `<0.1s` 纯静态前置拦截（支持 Lean 4 嵌套块注释与字符字面量词法剥离）、OS 内核级跨进程构建锁（超时与异常整树强杀无孤儿进程）、小依赖 `lean.exe -o` 跳过 `lake` 20k trace 扫描与基于传递复合指纹（`v2 .fastsha`）的主仓 `.olean` **0 秒跨槽位复用**（自动清理槽位过期 `.olean` 防 Shadowing）；
  - 支持主仓预编译 GRH 库（`import Main`）只读零冲突共享，按“常规优先、受阻再启”两段式纪律精准注入攻关提示词。
- **等待态自动让位、0-Token 持久化终态追踪与持久化接力队列**：
  - 排队有题时，已完成直传进入 `status_waiting` 的槽位自动让位，将剩余 10 分钟核验移交独立的后台静默核验池，立即投入下一题攻关且不丢战绩；
  - 已直传提交但 10 分钟窗口仍未出裁决的 `WAIT_TIMEOUT` 收据自动持久化至 `.watch_tasks_pending_receipts.json`（重启自动恢复），以 **前 30 分钟每 2 分钟 / 30m~2h 每 5 分钟 / 2h~12h 每 10 分钟** 温和退避低频 0-Token 持续追踪（超 12 小时归档），一旦追回 `ACCEPTED` / `SUPERSEDED` / `REJECTED` 自动原地回写历史战报并重算战绩；
  - 溢出接力队列原子持久化至本地（重启与热更新后自动恢复），支持按题号手动检索入队、指定空闲槽位派发、置顶与上限控制，后台独立线程自动清理已关闭/已有人提交的失效题。
- **轻量平台规则变动哨兵与限流突变预警**：
  - 每 30 分钟低频 0-Token 巡检平台 `scoring-tiers`（打折开关、豁免项、档位系数/门槛）与公开任务接口关键字段集合，变更时自动清空旧折算缓存动态生效（如 `enabled: false` 即时按全额计分不误伤），并在全局日志与前端可关闭提醒横幅输出 `[规则变动]` 提醒；
  - 连续触发 `>= 3` 次 `429` 或 Nginx 慢排队退避时自动发出 `[限流预警]` 提醒。
- **多周期挂机战绩统计与裁剪归档防缩水**：
  - 战绩卡片标题栏内嵌极简胶囊切换 **`本次` | `近 7 天` | `全部`**（记住选择、默认 `全部`），历史记录超过 200 条上限裁剪前自动将旧记录累加进 `.watch_tasks_stats_archive.json` 归档基数，确保长期累计统计永久准确不缩水。
- **429 限流保全与零 Token 自动补交**：遭遇 `429: network_submission_limit` 时自动保全成品分支与提交记录至独立待补交槽并释放攻关槽位，按平台近 60 分钟 12 题滑动窗口自动零 Token 静默补交（带瞬时错误指数退避重试与 0-Token 交前复核）。
- **远程手机监控与公网穿透（出门免 VPN 随时掌控）**：
  - 支持电脑端一键启停，内置 **ngrok 固定域名（推荐 · 无黑框自动拉起与退出清理）**、Cloudflare 临时链接、Cloudflare Tunnel Token 与自建反代 4 种模式；
  - 严格区分本机免密直连与经反代/隧道进入的远程流量，远程访问强制 PBKDF2 密码锁 + HMAC Cookie 鉴权 + 防爆破锁定 + 登出 2 秒即时 SSE 断流，并物理禁止远程触发彻底退出、修改远程设置、热更新、GitHub 账号变更与站点篡改；
  - 深度适配 iPhone Safari 竖屏与「添加到主屏幕」PWA 独立模式（安全区留白、防横向溢出、局部日志滚底不拽屏）。
- **原生桌面控制台体验与 GitHub 账号全链路同步**：
  - 顶栏一键快捷切换模型与思考强度（自动动态拉取 `agy models`）、三形态昼夜主题循环（`浅色 → 深色 → 按时间自动 07:00/19:00`）、双模型组剩余额度仪表盘、对齐官网全站贡献榜的「分段计分与档位进度」弹窗；
  - 顶栏显示 GitHub 圆形头像（内置同源缓存代理，零 Token 透传），支持网页内一键切号、Device Flow 绑定账号/授权 90 天通行证、退出登录并同步至做题程序与空闲槽位；全部弹窗采用固定头尾 + 中间独立滚动布局并防背景滚轮穿透；
  - Windows 下安装可选 `pywebview` 后优先以原生 Edge WebView2 默认最大化窗口运行，带多尺寸紫色叠层专属图标与 `DwmSetWindowAttribute` 0ms 无感标题栏变色，并支持程序内检查 GitHub Release 一键无感热更新（官方 HTTPS 域名白名单 + 语法预检 + 失败自动回滚）。

---

## 快速开始（新手开箱指南）

### 1. 环境准备

| 组件 | 要求 | 说明 |
| --- | --- | --- |
| **操作系统** | Windows 10 / 11（推荐） | 提供无黑框双击启动器；核心 Python 脚本亦支持常规 CLI 运行 |
| **Python** | Python 3.10+ | 核心功能仅用标准库，**零强制 `pip` 依赖** |
| **原生窗口增强（可选）** | `pip install pywebview` | Windows 下推荐安装，复用系统自带 WebView2，解锁默认最大化、紫色专属图标与无感标题栏变色；未安装时自动零依赖回退 Edge / Chrome `--app` 窗口 |
| **Git & Lean 4** | `git`、`elan` / Lean 4 | 需与主仓库 `lean/lean-toolchain` 匹配 |
| **GitHub CLI** | `gh` | 用于账号认证、切换及与平台通行证同步 |
| **自动化代理 CLI** | `agy` | 用于自动执行 Lean 4 证明攻关；未检测到时可降级为剪贴板提示模式 |

### 2. 目录结构准备

将本仓库克隆或解压到任意目录（例如 `D:\goldbach-console`），并在**同级目录**准备好官方 CLI 与工作仓库：

```text
<你的项目目录>/
├── watch_tasks.py          # 调度与监控核心引擎（兼容直接 CLI 运行）
├── web_server.py           # 本地 Web 服务（仅监听 127.0.0.1，支持 pywebview 原生壳）
├── dashboard.html          # 单文件前端控制台（原生 HTML/CSS/JS）
├── fast_check.py           # Lean 4 极速静态拦截 + 跨槽位共享缓存校验工具
├── console_icon.ico        # 多尺寸紫色叠层桌面与任务栏图标（缺失时自动生成）
├── 启动控制台.vbs          # Windows 无黑框双击启动器
├── goldbach-proofs-cli/    # 官方 CLI 仓库（需包含 goldbach_cli.py）
└── goldbach-work/          # 主 Lean 仓库（由官方 CLI 初始化/克隆）
```

> 所有脚本均基于自身所在目录动态相对定位，不含任何硬编码盘符路径；运行时生成的配置、历史战报、日志与 worktree 均留在本地且已被 `.gitignore` 忽略。

### 3. 首次启动

- **方式 A（Windows 推荐）**：直接双击 **`启动控制台.vbs`**。脚本会自动定位 `PATH` 中真实的 `pythonw.exe`（自动跳过 Microsoft Store 空壳别名），零黑框拉起服务并打开控制台窗口。
  - 若控制台已在运行，再次双击会自动恢复并置前已有窗口，绝不多开重复实例。
- **方式 B（命令行启动）**：
  ```powershell
  python web_server.py --port 8765
  ```
- 若希望获得最佳桌面体验（无感深浅标题栏变色、专属任务栏图标、启动即最大化），可提前运行一次：
  ```powershell
  pip install pywebview
  ```

### 4. 首次使用流程

1. 打开控制台后，默认停留在**待命状态**（自动完成配置加载、历史战报恢复、额度/模型目录刷新与 Git/Lean 静默预热，不会擅自发题或启动 `agy`）。
2. 如尚未登录 GitHub，点击顶栏右侧 **「绑定 GitHub」**，按弹窗指引完成网页 Device Flow 授权与 90 天贡献者通行证同步。
3. 在顶栏直接选择期望的 **模型 + 思考强度**，在「并行攻关槽位实时监控」标题栏用 **`[ − | 槽位数 | + ]`** 调整并发数（16 GB 内存建议设为 `2`）。
4. 点击顶栏 **「开始轮询」** 进入增量抢题，或点击 **「扫存量题」** 一键检索存量开放题并自动派发攻关。

---

## 控制台界面与日常操作

| 区域 | 功能说明 |
| --- | --- |
| **顶部控制栏** | 启动/暂停轮询、立即扫描、一键「扫存量题」、打开设置抽屉、**远程手机监控配置入口**（仅本机可见；远程会话显示「远程模式」徽章与「锁定退出」）、模型与思考强度快捷浮层菜单、版本徽章（热更新入口）、**分段计分与档位胶囊**、**GitHub 账号头像胶囊**、三形态日夜按钮、`彻底退出`（级联清理全部关联进程并秒释放端口） |
| **三形态日夜主题** | 单按钮循环切换：`浅色`（太阳）→ `深色`（月亮）→ `自动日夜`（带 `A` 微标，本地时间 `07:00~19:00` 浅色、`19:00~次日 07:00` 深色，每 60 秒无感跨界切换） |
| **分段计分与档位弹窗** | 点击顶栏档位胶囊打开，直连官网全站贡献榜口径对齐个人总分，并实时拉取 `/api/v1/scoring-tiers` 展示当前档位、全额/折算/归零规则、升级下一档位进度条与完整 4 档对照表 |
| **GitHub 账号弹窗** | 点击顶栏头像胶囊打开，支持多账号一键切换、Device Flow 绑定新账号 / 单独授权平台通行证、手动重同步空闲槽位 Git 署名与安全登出（有活跃攻关槽位时自动拦截防撞车） |
| **账号额度与战绩总览** | 实时展示双模型组（5h 窗口与周窗口）剩余百分比与重置时间；**挂机战绩**支持标题栏内嵌 **`本次` \| `近 7 天` \| `全部`** 极简胶囊切换（持久化归档防裁剪缩水），原地查看 `ACCEPTED`、累计实得分与 Token 消耗明细 |
| **并行攻关槽位面板** | 卡片式实时展示每个槽位当前题号、实得分、状态（待命 / 攻关中 / 等待核验 / 已让位）、精确绝对时间戳耗时、流式日志抽屉入口与单槽手动终止按钮；标题栏支持一键增减 `1~8` 槽位 |
| **溢出接力队列** | 满槽余题按优先级自动入队并本地持久化；支持按题号手动校验入队、指定任意空闲槽位派发、置顶、单题移除；手动终止的槽位会保持空闲不自动抢位，方便手工挑题 |
| **429 待补交槽** | 展示近 60 分钟通过计数（`N / 12`）与下次可补交倒计时，自动巡检失效题并零 Token 自动补交，亦支持手动触发补交或移出 |
| **全局日志与历史战报** | SSE 实时推送带标签着色的全局调度日志（`[队列清理]`、`[前置熔断]`、`[在途熔断]`、`[存量扫荡]`、`[账号]` 等）及最近 200 条持久化战报记录 |

---

## 进阶机制详解

### 防 429 自适应令牌桶与极速轮询

- **默认监控的 11 个研究台**：`goldbach`、`erdos`、`odd-perfect`、`quadratic-primes`、`legendre`、`twin-primes`、`planar-jacobian`、`no-three-in-line`、`log-rank`、`joshi-abc`、`tfc`。
- **进程内 Keep-Alive 极速直连（含 HTTP 代理隧道）**：`catalogue` 模式下直接复用单条 HTTPS 长连接与内存 `manifest` 缓存（自动同步 `~/.cache/goldbach/manifests-v1/*.json`），免去每轮拉起子进程与重复 TLS 握手；存在 `HTTP_PROXY`/`HTTPS_PROXY` 环境变量时自动通过 HTTP CONNECT 隧道复用长连接（尊重 `NO_PROXY`），仅遇到 `socks*` 等非 HTTP 代理时才平滑回退官方 CLI。
- **自适应限流配额（`9 req/min` 令牌桶，无延迟突发桶容 `2`）**：
  - 严守平台 `/api/catalogue-status` 最新 `10 req/min`（6s/请求）稳态限流与无延迟突发上限 `2`，预留 10% 余量，并内置慢响应自感知（TTFB ≥ `3.5s` 自动排空余量令牌避让）；
  - 本轮扫描完全结束后才开始下一次倒计时（严格串行，绝不重叠堆叠）；
  - 当启用研究台数量超过本轮安全预算时，高频核心台（如 `goldbach`）与当前有活跃/排队任务的台优先必扫，其余冷门台按游标平滑轮转全覆盖：

| 设置的 `interval` | 每轮扫描上限（启用 11 台时） | 稳态速率 | 典型单轮耗时 |
| --- | --- | --- | --- |
| `10s` | 1 台 / 轮（2:1 核心/冷台交替） | `6.0 req/min` | ~0.1~0.2s |
| `15s`（抢新题推荐） | 2 台 / 轮（1 核心台必扫 + 1 冷台轮转） | `8.0 req/min` | ~0.2~0.4s |
| `20s` | 2 台 / 轮（1 核心台必扫 + 1 冷台轮转） | `6.0 req/min` | ~0.2~0.4s |
| `≥ 30s` | 2 台 / 轮（严守无延迟突发上限） | `≤ 4.0 req/min` | ~0.2~0.4s |

> 若仅勾选了 `1~2` 个主力研究台，则每轮均为全量覆盖、无需轮转；支持随时按 `F5` / `Ctrl+R` 仅刷新前端界面而不影响后台挂机。

### 多层级预筛与实时止损熔断

调度引擎按以下严格优先级过滤候选题目，避免无效烧 Token：

1. **已关闭 / 已证 / 待核验与 5 分钟短期冷却硬拦截**（最高优先级，高于一切直通标签）：
   - 通过官网公开只读接口 `GET {site}{prefix}/api/task?lemma={id}`（18s 有界 LRU 缓存 + 429 自动冷却）0-Token 核查实时 `pending_verifications`、`proved`、`resolved`、`claims_closed`；
   - 只要 `pending_verifications > 0`（除非显式开启 `allow_pending`）即立刻拦截，并自动写入 **5 分钟短期冷却表**（有界上限 1024 条），冷却期内跳过该题免重复撞车；
2. **前置依赖硬过滤**：即使题面含“难度：简单 / 中等 / 困难”直通标签，只要前置依赖尚未证完也一律跳过；
3. **v3 预期实得分 0-Token 门禁**：调用带 18s 缓存的 `v3 show` 检查折算后的 `expected_points`，默认跳过 `0` 分结算题（可在设置中打开「允许放行实际 0 分结算题」或提高「最低预期实得分」门槛）；
4. **`hard_flag` 超难题与开放挑战题硬拦截**：高于中文难度直通标签，常规轮询、派发前复核与一键「扫存量题」三处口径统一；
5. **“难度：简单 / 中等 / 困难”直通与低分可做研究级精细放行**：默认拦截高频无解研究级红线（`核心缺口`、`方法征集`、`研究猜想`、`奇异级数`、`L-函数零点`、无前置拆解的充分大偶数素数渐近下界等）与高复杂度研究级题，同时精准放行无 `hard_flag`、低于积分上限且 `battle_rating.dims.L <= 22` 的自包含研究级题；
6. **轻量有界解锁/回流观察池**：因前置引理未证完或他人待核验而临时跳过的题自动进入有界观察池（上限 128 条、6h TTL）；仅在有空闲槽位且未限流时按需串行复查最多 2 题，前置引理 `proved` 解锁或待核验回零后重走完整预筛自动重派；
7. **全生命周期在途熔断**：拉起 `agy` 前 Python 层再做一次冷却表 + 官网只读接口 + `v3 show` 复核；攻关期间不仅 `report`/`renew-report` 执行层检查 `pending_verifications`（触发熔断后同步登记 5 分钟冷却），后台独立巡检线程也会定期通过官网只读接口核查在途未提交槽位、溢出接力队列与 429 待补交槽，一旦被他人抢先提交立即切断止损。

### 跨槽位 `.olean` 共享、防 OOM 与 GRH 引擎

- **`<0.1s` 极速前置拦截**：[fast_check.py](fast_check.py) 在启动 `lean.exe` 前先剥离注释/字符串，直接拦截空文件、`sorry`/`admit`/`sorryAx`、自定义 `axiom`、`unsafe`/`native_decide`/`implemented_by`/`#exit` 及缺失目标定理声明。
- **跨进程内核级构建锁与 0 秒跨槽位复用**：
  - 使用 OS 内核级文件锁（Windows `msvcrt.locking` / POSIX `fcntl.flock`），即便槽位被强制终止也能由内核瞬间自动释放，绝不留僵尸锁；
  - 递归 DFS 解析全部传递本地依赖（`Conjectures.*` / `ResearchSupport*`）：
    - 缺失 `≤ 4` 个前置模块时直接调用 `lean.exe -R -j <N> -o` 原子生成 `.olean` 与源码哈希 `.fastsha`，**完全跳过 `lake build` 对 2 万余个 Mathlib `.trace` 的扫描与共享锁冲突**；
    - 缺失大依赖树（`> 4` 个）时在全局锁内串行执行 `lake build <mod>:olean`（仅编 `.olean`，跳过 `.c`/`.ir`），并将干净公共模块自动沉淀回主仓 `goldbach-work/lean/.lake/build/lib/lean`，其余槽位凭内容 SHA-256 **0 秒复用**；
  - 校验 `lean.exe --stdin` 默认按物理内存限制 `-j` 线程数（≤ 20 GB 内存自动限制为 `4`，可通过环境变量 `FAST_CHECK_LEAN_THREADS` 覆盖），避免多槽并发引发 OOM。
- **GRH 库（`import Main`）零冲突共享**：
  - 自动探测主仓库已预编译的 `Main.olean` / `Statements.olean`（兼容顶层 build 与 `Migrated/.../grh_show_term/.lake/build/lib/lean`），按 `packages → 槽位 build → 主仓共享 build → 主仓 GRH` 顺序拼接只读 `LEAN_PATH`，严禁在并发槽位内触发 `lake build Main`；
  - 仅在题目确属经典解析数论瓶颈且主仓 GRH 预编译就绪时，注入“常规优先、常规无解再启 GRH 与现成数论引擎（`CentralRamp` / `SwarSieve`）”两段式纪律。

### 429 限流保全与零 Token 自动补交

- 当 `agy` 证明校验通过并本地提交后，若直传遭遇 `429: network_submission_limit`，监控引擎立即保存其 commit 与分支信息至独立待补交槽，并释放攻关槽位继续做新题；
- 后台线程追踪近 60 分钟 `ACCEPTED` 滑动窗口（上限 12 题，持久化防重启丢失），同时定期核查待补交题目是否已被他人通过或关闭；配额恢复瞬间由 Python 直接调用本地 `goldbach_cli.py submit` 完成静默补交，全程 **0 Token 消耗**。

### 远程手机监控与公网穿透

点击本机控制台顶栏 **「远程监控」** 按钮即可零命令行开启手机远程查看与操作（出门使用蜂窝流量直连，不占用手机 VPN）：

- **4 种穿透模式（按需切换）**：
  1. **ngrok 固定域名（推荐 · 自动静默拉起）**：安装 `ngrok`（`winget install Ngrok.Ngrok` 或将 `ngrok.exe` 放入项目 `tools/` 目录，并执行一次 `ngrok config add-authtoken <Token>`），在弹窗填入个人固定域名即可；控制台启动时自动无黑框静默拉起并在退出时彻底回收进程树；
  2. **一键免账号 Cloudflare 临时链接**：安装 `cloudflared`（`winget install Cloudflare.cloudflared` 或放入 `tools/cloudflared.exe`），自动分配 HTTPS 公网链接；
  3. **Cloudflare 固定域名 Tunnel Token**：通过环境变量安全传递 `TUNNEL_TOKEN` 绑定自有域名，Token 永不暴露在命令行参数或前端；
  4. **仅开放远程鉴权（自建反代模式）**：不拉起内置穿透进程，配合自建 `frp` / `Caddy` / `Nginx` 使用。
- **纵深安全护栏**：
  - 仅本机回环 IP（`127.0.0.1` / `::1`）且无反向代理头、且 `Host` 严格匹配本机端口时判定为本机直连免密；其余所有流量强制进入登录页；
  - 首次启用未手动填写密码时自动生成 12 位高强度随机口令（仅展示一次），本机 `remote_config.json`（已在 `.gitignore` 中）仅存 `PBKDF2-HMAC-SHA256` 哈希与 `HMAC-SHA256` 会话签名密钥；
  - 支持连续输错 5 次锁定 60 秒（含防爆破字典上限与全局阈值）、登出立即服务端吊销 Cookie 并在 2 秒内断开对应 SSE 推送流、本地与远程 POST 请求均校验同源 CSRF 头；
  - 远程会话物理拦截高危端点（`403 Forbidden`）：禁止「彻底退出」、禁止修改远程设置/重启隧道、禁止程序内热更新、禁止 GitHub 登出/切号/绑定/同步、禁止修改平台 `site` 地址。

---

## 命令行参数速查

### Web 控制台服务 (`web_server.py`)

```powershell
python web_server.py [选项]
```

| 参数 | 默认值 | 说明 |
| --- | --- | --- |
| `--port <int>` | `8765` | 本地监听端口（`1024~65535`，仅绑定 `127.0.0.1`） |
| `--no-browser` | `False` | 仅启动后台 HTTP 服务，不打开原生窗口或浏览器 |
| `--auto-start` | `False` | 启动后立即自动开始轮询（默认待命，等待手动点击开始） |
| `--no-autostart` | `False` | 兼容旧参数：保持默认待命行为 |
| `--config <path>` | `.watch_tasks_web_config.json` | 指定 Web 持久化配置文件路径 |

### 调度核心与纯 CLI 模式 (`watch_tasks.py`)

```powershell
# 委派启动 Web 控制台（支持叠加 CLI 参数覆盖）
python watch_tasks.py --web --port 8765

# 纯 CLI 后台监控（双槽并行、20s 轮询、Neon High）
python watch_tasks.py --parallel --max-parallel 2 --interval 20 --agy-model neon --agy-effort high

# 仅跑一轮初始化基线或测试后退出
python watch_tasks.py --once
```

<details>
<summary>展开查看 <code>watch_tasks.py</code> 全部 CLI 参数表</summary>

| 参数 | 默认值 | 说明 |
| --- | --- | --- |
| `--problems <csv>` | 全部 11 个研究台 | 逗号分隔的研究台列表 |
| `--problem <slug>` | `None` | 兼容参数：指定单个（或逗号分隔多个）研究台 |
| `--mode <catalogue\|tasks>` | `catalogue` | `catalogue` 为增量清单模式（推荐）；`tasks` 为实时列表模式 |
| `--limit <int>` | `100` | `tasks` 模式拉取条数上限（`1~500`） |
| `--interval <int>` | `60` | 轮询间隔秒数（最低 `10`，最高 `86400`） |
| `--max-points <int>` | `450` | 候选题目实时积分上限（`0~100000`） |
| `--workers <int>` | `6` | 并发拉取线程数（`1~16`） |
| `--parallel` | `False` | 开启多 `agy` 并行攻关模式（自动管理独立 `git worktree` 热槽位） |
| `--max-parallel <int>` | `2` | 开启 `--parallel` 时的最大并行槽位数（`1~8`） |
| `--no-overflow` | `False` | 关闭满槽溢出接力队列（默认开启） |
| `--overflow-max-size <int>` | `0` | 接力队列最多保留题数（`0~50`，`0` 表示不限） |
| `--prewarm-interval <int>` | `180` | 后台自动轻量 `git fetch` 预热间隔秒数（`0` 关闭） |
| `--lean-warmup-interval <int>` | `300` | 空闲时 Lean / Mathlib 页缓存预热间隔秒数（`0` 关闭） |
| `--wait-timeout <int>` | `600` | `status --wait` 槽位驻留上限秒数（默认 10 分钟，`0` 仅保留抢占） |
| `--agy-model` / `--model` | `neon` | `agy` 模型简称（`neon`/`helium`/`carbon`/`hydrogen`/`opus`/`sonnet`/`orchestrator-neon`/`orchestrator`）或完整 ID |
| `--agy-effort` / `--effort` | `high` | 思考强度（`none`/`low`/`medium`/`high`/`xhigh`/`max`） |
| `--submit-model <id>` | 自动匹配 | 覆盖提交给平台的 `--model` 归因标识 |
| `--site <url>` | `https://www.goldbach.tech` | 平台站点 URL |
| `--include-conjectures` | `False` | 不过滤 ID 含 `conjecture`/`open`/`frontier` 等字样的题目 |
| `--no-prefilter` | `False` | 禁用新增题的 `prepare` 自动预筛 |
| `--allow-research` | `False` | 放行研究级 / 前沿难题 |
| `--allow-target` | `False` | 放行 `role=target` 终极总目标 |
| `--allow-pending` | `False` | 允许攻关已有 `pending_verifications > 0` 的题目（默认跳过并熔断） |
| `--no-low-point-research` | `False` | 关闭低分可做研究级题目精细放行（默认开启） |
| `--research-max-dim-l <int>` | `22` | 低分可做研究级题目的 `battle_rating.dims.L` 上限（`0` 表示不限） |
| `--allow-zero-expected-points` | `False` | 允许放行折算后预期实得 `0` 分的题目（默认 0-Token 拦截） |
| `--min-expected-points <int>` | `0` | 最低预期实得分门槛 |
| `--notify-only` | `False` | 仅剪贴板提示与通知，不自动启动 `agy` |
| `--no-popup` | `False` | 禁用 Windows 弹窗提示 |
| `--once` | `False` | 仅执行一轮扫描后退出 |
| `--web` | `False` | 委派启动本地 Web 控制台服务 |
| `--port <int>` | `8765` | 配合 `--web` 指定端口 |
| `--no-browser` | `False` | 配合 `--web` 启动时不自动打开窗口 |

</details>

### Lean 4 极速校验工具 (`fast_check.py`)

```powershell
# 对单个证明文件执行：静态前置拦截 + 官方 lean_guard + 共享依赖校验 + lean.exe 类型检查与公理审计
python fast_check.py <证明文件路径.lean> [--theorem <定理全名>] [--skip-guard]

# 单独预热高频 Mathlib .olean 至系统页缓存
python fast_check.py --warmup [--repo <主仓库路径>]
```

---

## 环境变量与本地文件说明

### 可选环境变量

| 变量名 | 默认行为 | 作用 |
| --- | --- | --- |
| `GOLDBACH_SITE` | `https://www.goldbach.tech` | 覆盖平台站点地址 |
| `GOLDBACH_WATCH_GITHUB_REPO` | `SeraphinaXaihi/goldbach-watch-console` | 覆盖程序内检查更新与热更新的 GitHub 仓库 |
| `FAST_CHECK_LEAN_THREADS` | 自动（≤20 GB 内存为 `4`，否则 `6`） | 覆盖 `fast_check.py` 调用 `lean.exe -j` 的线程数（`1~16`） |
| `FAST_CHECK_MAIN_REPO` | 自动相对定位 `goldbach-work` | 自定义主仓库路径供 `fast_check.py` 跨槽位共享 `.olean` 与 GRH 库 |
| `ELAN_HOME` | `~/.elan` | 自定义 `elan` 工具链安装目录 |
| `XDG_CACHE_HOME` / `XDG_STATE_HOME` | `~/.cache` / `~/.local/state` | 覆盖官方 CLI 缓存与认证态存放位置 |
| `HTTP_PROXY` / `HTTPS_PROXY` / `ALL_PROXY` | 未设置 | HTTP 代理自动走 Keep-Alive CONNECT 隧道（尊重 `NO_PROXY`）；`socks*` 代理平滑回退官方 CLI |

### 本地运行时文件（均已加入 `.gitignore`，热更新不覆盖）

| 文件 / 目录 | 说明 |
| --- | --- |
| `.watch_tasks_web_config.json` | Web 控制台持久化的配置参数 |
| `.watch_tasks_state.json` | 各研究台已见题目 ID 基线快照 |
| `.watch_tasks_history.json` | 历史战报记录（自动保留最近 200 条，后台追回终态自动原地回写） |
| `.watch_tasks_stats_archive.json` | 超出 200 条裁剪前的历史战绩归档基数（确保「全部」周期永久准确不缩水） |
| `.watch_tasks_pending_receipts.json` | `WAIT_TIMEOUT` 未结案直传收据持久化（0-Token 低频退避追踪最长 12 小时） |
| `.watch_tasks_rule_sentinel.json` | 平台规则变动哨兵快照与前端提醒关闭状态 |
| `.watch_tasks_rate_state.json` | 近 60 分钟 12 题滑动窗口与 429 待补交槽持久化状态 |
| `.watch_tasks_overflow_queue.json` | 溢出接力队列持久化数据 |
| `.watch_tasks_ui_theme.json` | 浅色 / 深色 / 自动日夜模式持久化状态 |
| `remote_config.json` | 远程手机监控配置（PBKDF2 密码哈希、穿透模式、ngrok 固定域名或 Tunnel Token，仅存本机） |
| `tools/ngrok.exe` / `tools/cloudflared.exe` | 可选：本地免安装放置的公网穿透客户端可执行文件 |
| `.watch_tasks_agy.lock*` / `.fast_check_olean_build.lock` | 跨进程 OS 内核级槽位锁与 `.olean` 构建锁 |
| `watch_tasks_logs/` | 单题流式攻关日志文件目录 |
| `console_startup.log` | 仅在控制台启动失败或发生未捕获异常时写入，正常启动不生成 |
| `goldbach-worktrees/` | 并行模式下自动创建的 `slot-1` ~ `slot-N` 与 `resubmit-runner` 独立工作区 |

---

## 本地 HTTP / SSE 接口概览

- **本地 HTTP 服务仅绑定 `127.0.0.1:<port>`**（开启远程手机监控后通过内置隧道或本机反代转发，并对所有远程请求强制密码认证与高危接口 `403` 物理隔离），绝不向前端或日志透传任何 GitHub Token、平台通行证或 Tunnel Token。

<details>
<summary>展开查看主要 REST 与 SSE 接口列表</summary>

- **页面与静态资源**：`GET /`、`GET /manifest.webmanifest`、`GET /favicon.svg`、`GET /favicon.ico`、`GET /favicon.png`
- **健康检查与实时流**：`GET /api/health`、`GET /api/state`、`GET /api/events`（SSE，带 25s 具名 `ping` 心跳与登出/停机 2s 即时断流）
- **日志查阅**：`GET /api/logs/list`、`GET /api/logs/content?file=<name>&offset=<n>`（严格防路径穿越校验）
- **运行控制与配置**：`POST /api/control/start`、`POST /api/control/pause`、`POST /api/control/resume`、`POST /api/control/scan`、`POST /api/control/shutdown`（仅本机）、`POST /api/config`、`POST /api/ui/theme`、`POST /api/alerts/rule/dismiss`
- **槽位、队列与存量扫荡**：`POST /api/slots/<n>/terminate`、`POST /api/overflow/remove`、`POST /api/overflow/prioritize`、`POST /api/queue/dispatch`、`POST /api/queue/add_by_id`、`POST /api/tasks/scan_dispatch`
- **预热、配额与模型目录**：`POST /api/prewarm/git`、`POST /api/prewarm/lean`、`POST /api/quota/refresh`、`POST /api/models/refresh`
- **429 待补交**：`POST /api/resubmit/trigger`、`POST /api/resubmit/remove`
- **GitHub 账号与头像代理**：`GET /api/github/status`、`GET /api/github/avatar`、`POST /api/github/switch`（仅本机）、`POST /api/github/logout`（仅本机）、`POST /api/github/login/start`（仅本机）、`POST /api/github/login/cancel`（仅本机）、`POST /api/github/sync`（仅本机）
- **远程手机监控与鉴权**：`GET /api/remote/status`、`POST /api/remote/config`（仅本机）、`POST /api/remote/restart-tunnel`（仅本机）、`POST /api/remote/login`、`POST /api/remote/logout`
- **版本检查与热更新**：`GET /api/update/check`、`POST /api/update/apply`（仅本机）

</details>

---

## 程序内一键热更新

1. 控制台启动后会在后台静默检查 GitHub Releases 最新版本；有新版本时，顶栏版本号旁会出现 **「发现新版本 vX.Y.Z」** 提示胶囊。
2. 点击版本号徽章打开更新弹窗，可查看 Release 说明、手动「立即检查更新」或执行 **「一键更新并重启」**。
3. **安全护栏**：
   - 若存在处于 `working` 或 `status_waiting` 的活跃槽位，系统会阻止更新以防中断在途任务；
   - 更新前自动将旧版核心文件备份至 `.update_backup/`，且**严格仅覆盖白名单核心文件**（`watch_tasks.py`、`web_server.py`、`dashboard.html`、`fast_check.py`、`启动控制台.vbs`、`console_icon.ico`、`README.md`），绝不触碰本地配置、历史战报、队列、日志或 Lean 工作区；
   - 如希望替换窗口图标，只需在同级目录放置自定义 `favicon.ico`（或 `favicon.svg`/`favicon.png`）即可自动覆盖内置紫色图标。

---

## 常见问题排查 (FAQ)

- **双击 `启动控制台.vbs` 后没有立即弹出窗口？**
  - 首次加载 `pywebview` / WebView2 约需 `2~4` 秒，请稍候片刻无需连续双击；若超过 5 秒仍未出现，请检查同级目录是否生成了 `console_startup.log` 查看具体报错原因。
- **未安装 `pywebview` 会影响使用吗？**
  - 不会。后端会自动零依赖回退到本机 Edge / Chrome `--app` 独立窗口模式，全部监控与攻关功能 100% 正常可用（仅原生窗口深浅标题栏实时 DWM 变色与专属任务栏图标需要 `pywebview`）。
- **16 GB 内存电脑推荐什么实战参数？**
  - 抢新题推荐：**轮询间隔 `15~20s`**、**并行槽位 `2`**（最多 `3`，避免 4 路 Lean 同时占满内存导致换页降速）、模型选用 **`Neon High`** 或 **`Helium Medium/High`**（把 `XHigh` 留给高分存量硬骨头）。
- **为什么开了 `20s` 轮询后日志显示 `本轮扫描 6/6 个研究台完成（共启用 11 台·防429轮转错峰）`？**
  - 这是内置 `18 req/min` 令牌桶的正常限流保护，防止触发服务器 `20 req/min` 限流而每次被罚站 15 秒；其中 4 个高频核心台（及当前有任务/排队的台）每 20 秒必扫，其余 7 个冷门台每轮轮转扫 2 台，每 4 轮覆盖全部 11 台。
- **在网页内切换 GitHub 账号时提示被拦截？**
  - 为防止正在攻关的证明分支在切号瞬间串号署名，存在活跃槽位时系统会主动拦截切号/登出操作；等待当前槽位结束或手动终止后再切换即可，切换完成后会自动同步 `gh auth setup-git`、平台通行证及全部空闲槽位的 Git `user.name` / `user.email`。
