# 主线 B：实际余项与既有供应者方向审计（2026-12-07）

本轮基线：`5a93693fc75782f6a4cf210e48c669ce2bcdfb9d`，分支 `codex/line-b-m001-actual-s1-20261201`。范围保持 S1 `b=3/4`、1106 冻结原式和原共享解析路径；S2、实际 `rho/keep/tag`、所有者、符号、物理模数、截点及八字段 `ClassicalInputs` 合同均未改变。

**本轮是方向与复用审计，没有新增 Lean 定理、解析估计、编译验收或 F 闭合。** 排除了三项不能支付当前终端前提的续推候选，并记录固定版本的有界 PaperLib 否定结果。已有的平方根以下支付继续复用。

## 1. 当前消费者与精确未证前提

当前根消费者是

`ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_high_conductor_above_remainder`。

源码：[P3BActualTaggedHighConductorSubhalfRemainder.lean](../../ImbalancedChen/P3BActualTaggedHighConductorSubhalfRemainder.lean)，Git blob `5e2021768a40f701547d5377f3465e3aa661b2df`。冻结来源为 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `coefficient-appendix.tex`，`coef:low-rank-BV` 与 `coef:prime-product-insertion`；factorization 检查保留 `coef:full-squares`、`coef:selected-squares` 和 `coef:three-monomials`。

对所请求的精度 `P`，令

\[
D_N=\lfloor N^{191/384}\rfloor,\qquad
R_N=\lfloor(\log N)^{P+2097175}\rfloor.
\]

当前消费者保留的模式前提是：对同一个 `N` 上的全部实际非 Brun 行 `s`，

```lean
¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
‖modeHighRemainderAbove R_N D_N
    s (cap N) w z tau L (keep N) (tag N)‖ ≤ E
```

原输出为

\[
|\mathrm{primeProductSignedError}|
\le D\,N/(\log N)^P+C(\log N)^{14}E.
\]

所以真正下一解析任务是：对原实际系数，在所有这些非 Brun 行上统一提供 `E = O(N/(log N)^(P+14))`，且原 `R_N`、`D_N` 和常数选择顺序保持不变。仅非空性、单个求和项的定位或某个固定行的估计都没有支付该前提。原 `hCap`、`preservesFirst`、`historicalFirstTests`、参数许可及同谱 `ClassicalInputs` 适用性仍按其各自原供应者处理，不能因上述消费者编译通过而自动解除。

现有 [子范围验收](../f043_high_conductor_subhalf_20261207/README.md) 已支付完整物理模数 `q ≤ D_N`，不是本轮新增。该轮的对象与声明闭包证据直接沿用，本轮没有重复编译它们。

## 2. 原 Full87 系数不能全部交给现成 Medium cover

既有 [actual_full87_outside_medium](../../ImbalancedChen/P3BOriginalFull87FallbackWitness.lean) 对明确参数

`delta>0`、`d.m≥1`、`d.e≤1/10000`、`ω≤1/60000`、`ell>0`、`C>0`

在任意大偶数目标 `N=2^D` 构造原实际系数的模数，满足

\[
\rho_N(q)=1,\qquad q>N^{5977/10000},\qquad
\neg\mathrm{mediumSupport}(C,N,q).
\]

这已排除“原保留的所有大模数最终都满足现成 Medium cover”的候选。在 `N>1` 时，`5977/10000 > 191/384`，所以本轮 cutoff 没有移除该见证范围。这里须区分

\[
\Lambda_{\rm cap}=153/256=0.59765625 < 0.5977 < \Theta=299/500=0.598.
\]

现有三条数值尺度条件的消元给出

\[
8\log(Q_1Q_2Q_3)\le5\log x-(7/32)\log N.
\]

在 `x≤C*N` 下其幂上限是 `153/256`；完整 carrier 的 `Theta` 不能代替这个上限。原 [fallback cover 审计](../f043_fallback_cover_audit_20261204/README.md) 还证明，missed lookup 的原 selected interval 要求 `e≥11/64000+ζ`；在上述小缓冲参数下无法成立。

### 实际 owner 的连接与量词边界

`actual_full87_outside_medium` 的证明内部已通过原 `keeps_cluster_prefix`、`policy_even` 与原 `keep` 构造 `hRaw`；它不是把“保留此字”另设为假设。公开结论没有暴露 `xs/hRaw`，不能只从 attached support 与 `rho=1` 反推小因子是 `a=1`。

这些已构造的 raw 数据满足既有 [eventually_large_raw_word_in_owner_complement](../../ImbalancedChen/P3BActualTaggedRemainderCeiling.lean) 的输入，在其原几何条件与 `tau>0` 下，送入给定实际 row/owner 的 `support \ paidModuli`、unit-slot 排除及 `highCells \ physicalEligibleCells`。当前 [Above 定义](../../ImbalancedChen/P3BActualTaggedHighConductorAbove.lean) 仅再加入 `D_N<a*q`，没有新覆盖机制。

此连接只识别索引和布尔截点。它没有证明这样的 `N` 上存在非空 owner bank，也没有证明 `highDiscrepancy`、模式标量、单 cell 和或完整 signed 和非零；更没有反驳 F043 的对数节省。不同模数和 owner 仍可能抵消。

### 已有证据的精确复用

当前 witness 的 Git blob 为 `93c64803de91bb5b18747888d1c232423e3e3e9a`；源 SHA256 为 `18cf271673a1fd94ea4edf3cdb6469bd881f4c49d4fabaef66c256ce56b7b07c`，与 [原 verification.json](../f043_original_full87_fallback_witness_20261204/verification.json) 相同。原记录验收了该 witness、选取的原 Full87 声明及完整 saved-sixth archive；它不代表整个 P1 density 工程已验收。本轮只核对了源身份和记录，没有重新执行该 kernel replay。

当前 Slava 工作区未找到 `P1Full87ActualTaggedCoefficient`、`P1Full87ActualCompilerReads` 和 `P3BOriginalFull87FallbackWitness` 的对象。缓存状态不改变已有数学证明状态。因为重做这个薄诊断不能支付终端前提，本轮不为它恢复或重建大 P1 对象。

## 3. 已拒绝的重复或不适用任务

| 候选工作 | 核对结果 | 决策 |
|---|---|---|
| 全部 above cells 套现成 `NumericGates` | 上述原 Full87 witness 已排除全覆盖；compact 供应者仍要求原 cell/history/square 条件 | 不创建错误的 coverage 假设，不换策略 |
| 新增 witness-to-Above 薄推论 | 只是复用既有 witness/owner criterion，再比较两个已知指数；不会支付 `E` | 不新增 Lean、不重建 P1 |
| 再证 F041 正号中心延拓、支撑、端点 jets | 原定义已使用 `plusTransform`；中央极限、实际支撑/jet 与联合预算已有供应者 | 直接复用，详见 [ordinary test 审计](ORDINARY_TEST_REUSE_AUDIT.md) |
| 固定测试的衰减常数代替 `ClassicalInputs.test` | `∀ell,Y,n, ∃C` 不提供先固定 `Creg` 后统一遍历原实际族的低段/高尾界 | 不交换量词，不新增非零版假设 |
| PaperLib 的普通 BV 或短区间均方直接支付 sameAbove | 两个实际审阅候选的范围、系数或结论类型不匹配 | 不导入、不移植、不编译，详见 [复用审计](PAPERLIB_REUSE_AUDIT.md) |

## 4. 本轮成本与停止条件

首次发现潜在重建时即比较已付成本与真实新增义务。原 below-half 支付和 Full87 obstruction 均已存在；为添加一个不改变未证前提的 corollary，恢复 saved-sixth 等大型对象没有当前终端收益。继续调整 below-half 指数同样不能解决被明确定位的 above-half 缺口。本轮没有启动这些工作。

PaperLib 检索固定 `google-deepmind/formal-papers@91adefe6461210c45db016e24d90cbff62062886`，只检查 Sieve 与 ShortIntervalDispersion 两目录中的两个候选。一个仍要求 `Q≤sqrt(x)/log^B(x)`，其双 L² 界仍含 `Q*sqrt(x)`；另一个是 `d₅` 系数的短区间指数和积分均方，不是原 physical signed PP。此为有界否定结果，不是对整个上游库的否定。未做上游传递公理审计、目标版本适配或 kernel 验收。

下一轮只有能够产出第 1 节原 `E` 界的稿内推导，或能在原八字段合同内真正解除一个实际应用前提的既有供应者，才进入证明/编译。没有此类精确供应者时，应保留 OPEN；不通过新外部假设、替代 rho、抬高经典输入权限或重复辅助引理制造闭合。

## 5. 终端增量

| 项目 | 本轮 |
|---|---|
| 目标 | 原 F043/current `modeHighRemainderAbove`；原 F041 同谱实际测试应用 |
| 阻塞集（前） | 同一实际 above 余项的统一对数节省；原 ClassicalInputs 实际适用性；原 density/hUpper 汇总 |
| 新解除解析前提或必要祖先 | **0** |
| 新数值覆盖 | **0** |
| 新 Lean 声明 / 编译 / kernel replay | **0 / 0 / 0** |
| 验收层级 | 固定源/类型/既有证据核对；源 SHA 与旧 witness 记录匹配；有界复用否定结果 |
| 阻塞集（后） | 与前相同，新增精确的拒绝路线与复用记录 |
| 新闭合原始公式 / S1 root | **0 / 0** |

F041、F043 与 `hUpper` 保持 OPEN。此报告只更新下一轮的任务选择依据，不修改证明目标或外部输入合同。
