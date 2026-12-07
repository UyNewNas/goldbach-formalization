# 主线 C：F086 实际平滑行接口

## 本轮结果

**已编译验收两个必要定理；新增完整原式 F 闭合数为 0，S1 终端闭合数为 0。**

当前授权分支为 `codex/mainline-c-f072-20261201`，基线为
`7e2ef9f6cfde077259c313084eb509c109c83a47`。本轮只接通 F086 已有 W 原子路线所缺的实际系数接口。

| 声明 | 结果 | 精确作用 |
| --- | --- | --- |
| `actual_outerSigma_eq_rank_beta_smooth` | 已编译验收 | 在原实际支撑上，把原 `outerSigma` 写成粗部符号、同一对公共 β 系数与四个实际平滑因子的乘积。 |
| `actual_outerSigma_eq_rank_beta_smooth_fibres` | 已编译验收 | 对任意物理模数 `q`，给出原 prefix / small / retained-rough 支撑上的完整有限纤维和。 |

第二个定理实际消费第一个定理；type 与 proof-value 的直接常量依赖分别记录在
`direct-dependency-graph.json`。后续必须把这些实际权重接入既有 W 原子的三组 γ。
这一步仍未完成，不能把已有无权 γ 自动视作平滑系数。

更下游的真实消费者是
`ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers`
的参数 `h₁₀₁₁`，再进入 `eventual_D12_of_joint_suppliers`。
本轮没有实例化该终端参数，也没有新增条件包装器来冒充终端结论。

## 证明范围

保留原 `outerSigma`、实际 `actualPrimeBoxTuples`、同一
`fixedRoughSupport (ordinaryRetainOdd L)`、公共 β 层级 `N^(nu*epsilon)`，以及同一 `N`
下的四个素数对数平滑权重。粗部 squarefree 与原 upper-prefix gates 仍由原支撑保留。
粗因子个数为零、β 值为零的情况都包含在陈述内。

`heta : 0 < eta` 是原正参数域的条件，证明通过已有 `rational_parameters` 推出 `1 < L`。
没有加入 β 非零、正粗秩、系数恒等式、PP 或密度供应者假设。

三个旧依赖在本轮恢复：紧支撑区间平滑、四维平滑盒、原 outer atom coefficient。
其中 46 个声明头与 16 个定义体保持原样；修改仅为 pinned Lean 所需的 notation scope、
tactic 和类型推断兼容，以及状态注释。详见 `source-review.md`。

## 验收证据

- 四个目标模块的最终源码均通过 `lean -DwarningAsError=true`，源码和对象 hash 逐项绑定。
- 四个目标模块均单独通过 `leanchecker --verbose`。
- 两个新定理的 `#print axioms` 都只有 `propext`、`Classical.choice`、`Quot.sound`。
- 实际 Lean import resolver 对 12 个平滑依赖的对象 hash 与采用清单完全一致。
- Gate 和 Step 另从固定源码严格编译并独立通过内核；本轮采用新 Step 对象。
- 另外 10 个依赖对象复用固定历史验收，未把它们记成本轮逐个重编译。

固定工具链为 Lean `4.33.0-rc1`，commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`；mathlib 为
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
全部 11 个 git package HEAD 与原 lockfile pins 相符。项目主 `.git` 在编译沙箱内不可读，
缓存工具如实记录 `root_commits.project = null`；源文件通过 Git blob 和 SHA256 独立核对。

验收范围是记录下来的隔离构建与其实际依赖环境；没有宣称 production 根的全依赖 clean build。
源码放在既有隔离源码目录约定下，目录名 `source-only` 不替代本轮明确的编译、内核与恢复状态。

## 编译对象与恢复

复用现成 `lean_cache.py`，工具 commit 为 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`。
缓存包实际包含 16 个选定模块的 `.olean`、已有 sidecars、精确源码与验收附件，共 71 个文件。
这是 `explicit_selected_files` 范围，仍依赖已存在的旧 C/B 缓存与锁定工具链。

在全新的恢复目录中，原工具的 backup / inspect / restore / byte verify 均通过；
再分别执行实际 import resolver、完整声明/公理审计与新模块独立 kernel replay，均通过。
16 个恢复对象 hash 与构建对象一致，完整审计输出也逐字同 hash。
没有把无消费者 selected-files 工具报告里的 `lean_verified: false` 改成 true；
后续 Lean 与 kernel 验证作为独立真实命令记录于 `cache-gates.json`。

实际对象压缩包 SHA256：
`54cb19751b1dd812798ec4388d6b3abf03b2e83e588486903dd6bdf143eae4ae`。
Manifest SHA256：`c395c4dfa47b233b3efd93a226a45387e7a72f572f7338f7a547a8a8e5d9e267`。
实际对象包另有私有持久副本；编译环境中的可用副本保留。
GitHub Release 发布尚未完成：现有 connector 无 Release create/upload 接口，本地 gh 未登录，
编译沙箱也没有 gh；没有探测凭据、绕过登录或伪报上传成功。

## 仍缺的最小后续工作

1. 将这两个定理里的四个实际 smooth 因子接入现有 W 三组 γ / convolution。
2. 原 whole-family coverage，包括 crossing prefix/order cells 和 rough-wall budgets。
3. 同一实际系数上的 SW、signed PP、joint density/fallback budgets。
4. 真正提供 `h₁₀₁₁`，再接终端下界。

本轮未改变这些后续义务、原公式锁定范围或稿外输入边界。
