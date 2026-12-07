# 主线 B：实际高导子余项的 below-half 子范围支付

日期：2026-12-07。仓库：`UyNewNas/goldbach-formalization`；授权分支：`codex/line-b-m001-actual-s1-20261201`；基线：`edc0dcb35cffb8dc3da64c74e9649ccf7e8973d9`。本记录绑定最终源码、真实编译对象及分阶段验收结果。

## 数学新增与真实消费者

本轮支付原实际 owner 的显式高导子误差在完整物理模数

\[
q\le D_N:=\lfloor N^{191/384}\rfloor
\]

上的贡献。cell 内该物理模数是 `a*q`，含原 small attachment。原 `rho`、rank sign、`ownerBank`、`highCells \ physicalEligibleCells`、`N^(21/100)` cut 和 `unitSlotLegal` cut 均保留。

新增 `modeHighRemainderAbove R D` 在同一对象中加入完整物理模数 `D < a*q` 条件。有限连接先证明

\[
\|\mathrm{modeHigh}-\mathrm{modeHighAbove}\|
\le \|\mathrm{modeScalar}\|
\sum_{\mathrm{owner}\in\mathrm{ownerBank}}
\sum_{q\in[1,D]}\|\mathrm{highDiscrepancy}(q)\|.
\]

随后得到任意对数精度的统一支付。真实消费者由
`eventually_tagged_smooth_error_le_high_conductor_remainder`
推进为
`eventually_tagged_smooth_error_le_high_conductor_above_remainder`。
对目标精度 \(P\)，令

\[
R_N=\lfloor(\log N)^{P+2097175}\rfloor.
\]

消费者只需在原 non-Brun rows 上假设同一个
`modeHighRemainderAbove R_N D_N` 的范数不超过 \(E\)，即可得到

\[
|\mathrm{PPError}|\le C_0\frac{N}{(\log N)^P}
  +C_1(\log N)^{14}E.
\]

原 active cap、历史与策略条件仍在，未用新假设替换剩余大模数估计。

## 实际系数、统一量词与预算

实际 \(\alpha\) 保持原 one-bounded 系数；实际 \(\beta\) 保持原 \(\tau^{11}\) 界。二阶能量分别为

\[
\sum|\alpha|^2\le2U,\qquad
\sum|\beta|^2\le2V(1+\log(2V))^{4194303}.
\]

两个 inducing coprime masks 均保留。整数 prefix 只作零延拓，系数不随导子改变；取整后的长度乘积不超过 \(9TN\)，其中 \(T=2048e^{\mathrm{width}}\)，两长度仍有统一下界 \(N^{2\zeta/(1+\kappa)}\)。常数和阈值先于 \(N\)、row、owner 及策略量化。

固定平方根对数成本为 \(M=2097152\)。四项大筛预算、shell 数及 floor 余量给出 owner 导子指数 `subhalfConductorExponent P = P+2097159`。模式层在 owner 精度 \(P+2\) 消费原 \(13\) 个 owners 和 \(36\log^2N\)；最终消费者在模式精度 \(P+14\) 再支付原外层 \(\log^{14}N\)。完整 \(N^{3/5}\) 范围没有被支付：四项式的末项 \(Q\sqrt{x}\) 在该范围不具省幂。

## 源码构成与外部输入边界

本轮所需模块共 **19** 个：

| 类别 | 数量 | 范围 |
|---|---:|---|
| 新增稿内应用模块 | 8 | Energy、Prefix、Finite、Shell、Budget、Above、Subhalf、SubhalfRemainder |
| 最小 helper 改造 | 1 | LowConductor 的同权、同 cut 物理重索引；旧 low 声明完整保留 |
| 旧模块 lint-only 修复 | 4 | 两处未用私有参数改名、两处 tactic 顺序；命题类型不变 |
| 未改源码并重新验证 | 6 | 既有大筛/row 供应链及上一轮三模块 |

详见 [module-plan.json](module-plan.json) 和 [SCOPE_AUDIT.md](SCOPE_AUDIT.md)。新八模块属于冻结稿 `coef:low-rank-BV` 的实际应用，不重证或新增外部定理本体。原八字段 `ClassicalInputs` 合同不变；最终消费者的完整输入参数块与原策略假设已逐字比较一致。没有把 F043、实际 density、`hUpper` 或最终主定理重新包装为外部输入。

## 验收状态

| 项目 | 当前记录 |
|---|---|
| 所需 19 模块严格编译 | **PASS，19/19**。最终 Subhalf 为 **8.93 秒**，最终 consumer 为 **6.31 秒**；模块对应任务及日志索引见 `module-plan.json` |
| 独立 kernel 检查 | **PASS，19/19**，目标 kernel 累计 116.86 秒；[合并日志](logs/target-kernel.log) |
| 公共声明 axioms 与最终消费者类型/值闭包 | **PASS**：遍历 96,131 个声明，6,106 个项目声明、553 个项目模块；未解析项 0；仅 `propext`、`Classical.choice`、`Quot.sound`。最终审计 110.47 秒，见[闭包](subhalf-closure.json)与[日志](logs/closure-audit.log) |
| source/object 绑定 | **PASS**：19 份编译源码、38 个真实对象的 SHA-256 与 Git blob 已绑定；13 份新增或修改的本地源码全部一致。见 [manifest](source-object-manifest.json) |
| 增量归档与恢复导入 | **PASS**：`f043-high-conductor-subhalf-20261207.zip`，4,517,853 字节、105 个载荷、38 个对象；ZIP 完整性、全部载荷哈希和新目录恢复导入均通过。见[归档摘要](archive-summary.json) |
| Release 资产 | **待上传能力**：已检查当前可调用能力，仍无 Release upload mutation；本记录不声称已上传资产 |
| 全项目全新构建 / 全传递依赖 kernel 重放 | 本轮未声称完成 |

严格编译、独立 kernel、依赖闭包与归档恢复均按各自实际日志记录。模块成功不表示其所在批次整体成功：首个综合任务在 19 个 kernel 目标全部 exit=0 后，于后续审计阶段超时；精简审计输出后，独立任务 `d6888b5fab5f46a588fa4012d501bcb8` 完成同一类型/值闭包核验。该结果不消除原 `ClassicalInputs` 或剩余 Above 前提。任务回执见 [RUN_RECEIPTS.json](RUN_RECEIPTS.json)，终端差值见 [TERMINAL_DELTA.json](TERMINAL_DELTA.json)。

归档 SHA-256：`f413633e649b0345295f7dcc9d3a8dba8c2acf3e822f4fac5b490e5a706fe752`。完整项目声明级 type/value 边表保存在归档的 `src/subhalf-project-edges.json`，文件哈希和大小见 [project-dag-record.json](project-dag-record.json)。合并严格编译日志见 [strict-target-compiles.log](logs/strict-target-compiles.log)；逐模块原日志也在增量归档内。归档依赖原 pinned accepted imports。

## 仍然开放的目标

本轮完整 F 节点闭合增量 **0**，S1 roots 增量 **0**，numeric rows 增量 **0**。F043、`hUpper` 与主定理仍开放。下一原消费者前提是同一 `modeHighRemainderAbove` 在完整物理模数大于 \(D_N\) 时的统一界；本次子范围支付不等于该前提或主目标已经闭合。
