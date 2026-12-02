# 主线 C：实际 rounded W 碰撞删除支付（2026-12-02）

本轮把上一轮“实际 signed tensor 的非平方自由修正项”推进为**单个实际 W cell 上已经支付的对数精度误差**。新增 6 个 Lean 模块，修复并重新严格验收 2 个既有模块；最终冻结源码的 8 次严格编译、8 次独立目标模块内核重放与 47 项声明的传递公理审计全部成功。

本轮局部结果状态为 **DEPENDENCY_AUDITED**。**整条锁定公式新增闭合数为 0**；F043、F072、F075 及最终 hLower 均未因本轮局部结果而整体闭合。

## 1. 原对象和量词

主导出位于 [P5OriginalStartsWRoundedCollision.lean](../../../ImbalancedChen/P5OriginalStartsWRoundedCollision.lean)：

`ImbalancedChen.P5OriginalStartsSmoothTail.eventually_original_rounded_W_Mangoldt_collision_paid`

令实际 smooth full-von-Mangoldt 权为

\[
w_{\kappa,N}(n)
=\operatorname{singletonSmoothProfile}(\kappa,N,n)\,
  \frac{\Lambda(n)}{\log n},
\]

并令实际完整模数 discrepancy 为

\[
\Delta_{\kappa,N}(q)
=\sum_{\substack{0\le n\le 2N\\ n\equiv N\pmod q}}w_{\kappa,N}(n)
-\frac{1}{\varphi(q)}
 \sum_{\substack{0\le n\le 2N\\(n,q)=1}}w_{\kappa,N}(n).
\]

这就是源码中的 `finitePrimitiveDiscrepancy (Finset.range (2*N+1)) (singletonSmoothMangoldtWeight kappa N) N q`，包含原互素均值。Lean 中除法的全定义处理与实际零权处理保持一致。

对固定 \(\varepsilon>0\) 和 \(J\in\mathbb N\)，最终对所有足够大的 \(N\)，以及其后的所有平滑参数、原保留规则、cell、网格与容量参数，在正网格宽度 \(\tau>0\) 下，只要具备原实际 universe 成员关系、实际分组排列关系，以及 owner 几何提供的秩界和完整端点界，就有

\[
\left|
 \sum_{s\in S_N}\sum_{r\in\operatorname{cell}_N(d)}
      \rho_N(sr)\,\Delta_{\kappa,N}(sr)
 -s_d\sum_{q\in\operatorname{moduli}_N(d)}
      G_d(q)\,\Delta_{\kappa,N}(q)
\right|
\le \frac{N}{(\log N)^J}.
\]

这里的 \(\rho_N\)、small-beta 支撑、实际 cell、完整乘积 \(sr\)、signed 系数 \(G_d\)、乘法重数和外部 scalar \(s_d\)，都来自同一个原 rounded W 对象。没有更换物理系数、模数或均值。

完整量词顺序为：

\[
\forall\varepsilon>0,\ \forall J\in\mathbb N,\
\forall^{\mathrm{eventually}}N,\
\forall\kappa,\operatorname{retain},z,\tau,A,B,C,d.
\]

末端声明保留的两项几何条件是：

1. `d.primeFactorsList.length ≤ actualRoughVectorRankBound (ordinaryNu * epsilon ^ 2)`；
2. `endpointCap N epsilon tau A B C d ≤ N`。

它们不是分布估计的假设。第一项由原 owner packet 或本轮实际 rough-Dwell 秩界给出；第二项由本轮 `original_W_owner_tensor_support` 的完整端点乘积界给出。owner 版本保留原 stored row、历史 gate、继承分支、网格、容量等条件，其中 \(\varepsilon<1/10000\) 等约束未被删除。当前导出没有再次复制全部 owner 参数为一个终端包装定理，也没有证明所有 W 候选均已获准进入 selector。

当前 Lean 声明的对数精度指数是自然数 \(J\)。未把它报告为已直接量化任意实数指数的声明。

## 2. 误差如何被支付

### 2.1 逐模数账单保留精确中心

首先证明实际权 \(0\le w_{\kappa,N}(n)\le1\)，进而对所有自然数 \(q\) 证明

\[
|\Delta_{\kappa,N}(q)|
\le \frac{2N}{q}+1+\frac{2N}{\varphi(q)}.
\]

正整数支撑的计数移除了 \(n=0\) 的实际零权，但没有删除 \(n=N\) 的精确中心。算术级数计数中的 \(+1\) 被完整保留，因此没有用“零的约数个数”来处理中心。\(q=0\) 也按原全定义单独处理；后续粗平方支付使用的模数始终为正。

### 2.2 完整模数纤维只损失 divisor²

本轮把三个原 signed 因子的三元组按完整乘积 \(q=abc\) 分组。固定正模数 \(q\) 的活跃三元组可以通过 \((a,b)\) 注入 \(q\) 的约数对，因而实际分组系数满足

\[
|G_d(q)|\le d(q)^2,
\]

其中 \(d(q)\) 是通常的正约数个数。外部 scalar 没有被混入这个 one-bound 或被错误断言为不超过 1。

非零且非平方自由的 \(G_d(q)\) 含有原 rough prime square：存在素数 \(p\ge N^\eta\)，满足 \(p^2\mid q\)。完整模数端点用实际三个 group 的端点乘积定义；即使实际 carrier 为空，端点界本身也成立。支撑证明没有借用只适用于原 squarefree 物理项的界来约束删除 mask 后的 tensor。

### 2.3 固定 scalar 与粗平方幂节省

定义

\[
K_\varepsilon
=\left(R(\operatorname{ordinaryNu}\,\varepsilon^2)!\right)^3.
\]

原词重数分母至少为 1，实际分组的三个长度均不超过完整词的秩，故 \(0\le s_d\le K_\varepsilon\)。该常数只依赖 \(\varepsilon\)，先于 \(N\)、cell 和容量参数固定。

对任何固定 \(\eta>0\)、\(J\in\mathbb N\)、\(K\ge0\)，本轮证明

\[
K\sum_{\substack{1\le q\le D\\
 \exists p\ge N^\eta,\ p\ {\rm prime},\ p^2\mid q}}
 d(q)^2\,|\Delta_{\kappa,N}(q)|
\le\frac{N}{(\log N)^J}
\]

最终对所有 \(\kappa\) 及 \(D\le N\) 一致成立。证明取 divisor subpower 指数 \(\eta/4\)，将粗平方加权预算与 log-budget 支付接成 \(O_{\eta,K}(N^{1-\eta/2})\)，再支付固定对数幂。接入 \(\eta=\operatorname{ordinaryNu}\varepsilon^2\)、\(K=K_\varepsilon\) 后得到单 cell 导出。

这解决的是碰撞删除误差。剩余 signed tensor 在原 residue class 与原互素均值之间的分布消去仍需独立证明。

## 3. 冻结来源和真实验收

- 分支：`codex/mainline-c-f072-20261201`。
- 源码基点：[a48c645edc8053233cce5bc68610dcbe8913f8dd](https://github.com/UyNewNas/goldbach-formalization/commit/a48c645edc8053233cce5bc68610dcbe8913f8dd)。
- 原稿：[b09e5791235ea2249ebc100db9d728251b276efa / coefficient-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex)，`coef:tensor-identity`、`coef:collision`。
- 编译器：Lean 4.33.0-rc1，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`。
- Mathlib：`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
- 严格选项：`-j1 -M12000 -DwarningAsError=true -DautoImplicit=false`。
- 最终 P1 job：`job_510be101965d4537beb78998d61f48da`，成功退出 0，总耗时 113.714 秒，采样峰值内存 7,186,792,448 bytes。
- 回执 SHA-256：`a59081a3668611ca7da5c999e80ced62dd36d5ab0d0877ce06c985dc85f08383`。

| 模块 | 本轮工作 | 严格编译 exit | 独立 replay exit |
|---|---|---:|---:|
| [P5RoughSquareWeightedBudget.lean](../../../ImbalancedChen/P5RoughSquareWeightedBudget.lean) | 修复既有粗平方加权预算的两处 elaboration 错误 | 0 | 0 |
| [P5RoughSquarePowerPayment.lean](../../../ImbalancedChen/P5RoughSquarePowerPayment.lean) | 重新严格验收既有幂节省支付 | 0 | 0 |
| [P5OriginalStartsMangoldtCollisionInvoice.lean](../../../ImbalancedChen/P5OriginalStartsMangoldtCollisionInvoice.lean) | 实际 von Mangoldt discrepancy 的逐模数账单 | 0 | 0 |
| [P5OriginalStartsMangoldtCollisionPayment.lean](../../../ImbalancedChen/P5OriginalStartsMangoldtCollisionPayment.lean) | 含 divisor² 与固定 scalar 的任意自然数对数精度支付 | 0 | 0 |
| [P2OriginalLowerWRoundedTensorSupport.lean](../../../ImbalancedChen/P2OriginalLowerWRoundedTensorSupport.lean) | 实际 W tensor 完整端点与 owner 几何支撑 | 0 | 0 |
| [P2OriginalLowerWRoundedCollisionFiber.lean](../../../ImbalancedChen/P2OriginalLowerWRoundedCollisionFiber.lean) | 按完整模数重组实际 signed tensor，并控制纤维重数 | 0 | 0 |
| [P2OriginalLowerWRoundedScalarBound.lean](../../../ImbalancedChen/P2OriginalLowerWRoundedScalarBound.lean) | 原始 scalar 的仅依赖 epsilon 的统一常数 | 0 | 0 |
| [P5OriginalStartsWRoundedCollision.lean](../../../ImbalancedChen/P5OriginalStartsWRoundedCollision.lean) | 原物理 rho 双重和的单 cell 碰撞支付 | 0 | 0 |

两个既有模块不计入新增模块数。`P5RoughSquareWeightedBudget` 修正自然数商相等的 elaboration 与加法不等式接线；`P5RoughSquarePowerPayment` 的数学证明未改，只更新状态说明并用本轮依赖重新编译与重放。不得将旧缓存存在本身视为这些修改前源码已通过验收。

审计覆盖八个目标的全部 43 项公开声明，并加入四项关键依赖，共 47 项，无重复和缺项。公理结果均为空集或 `propext`、`Classical.choice`、`Quot.sound` 的子集。源码检查无 `sorry`、`admit`、`axiom`、`native_decide`、`unsafe`、`sorryAx`。

验收脚本先删除旧回执和八个目标的旧对象，要求本轮输出目录位于首位 `LEAN_PATH`，逐一 fresh 编译并检查新对象不是符号链接，然后独立 replay。源码、manifest、审计、runner、目标对象和直接导入对象在验证前后核对；只有全部检查成功才生成新回执。验收脚本的独立只读复核未发现 Critical / Important 问题；数学报告复核指出的正网格条件 \(\tau>0\) 已补齐。

直接供应者通过已记录对象哈希复用；这不是完整传递依赖源码的重建。已有 F073 全量数值 DAG 本轮未重跑，其 `Final.olean` 必须与已接受的

`a51438ad2863a43175832c53e9f733cbfa48462d130d369ac07556f57670c179`

严格一致。既有 divisor subpower 供应者从基点源码重新编译，源码 SHA 和对应开发编译 job 也记录在回执中。

### 证据文件

- [receipt.json](20261202-w-collision/receipt.json)：真实退出码、源码/对象/日志哈希、依赖与审计结果。
- [source-manifest.json](20261202-w-collision/source-manifest.json)：冻结八个目标与 47 项声明。
- [validation.py](20261202-w-collision/validation.py)：实际执行的失败即中止验收脚本。
- [AuditWRoundedCollision.lean](20261202-w-collision/AuditWRoundedCollision.lean) 与 [axioms.log](20261202-w-collision/axioms.log)：完整公理输出。
- [job.json](20261202-w-collision/job.json) 与 [job-output.log](20261202-w-collision/job-output.log)：P1 最终作业元数据和完整输出。
- 每个目标的 compile/replay 日志位于同目录；成功且无输出的日志按原样保存为空文件。

## 4. 主线 C 的剩余顺序和边界

下一步首先把本轮单 cell 支付接到全部实际 retained cells / atoms 的总和，证明对应总数或总权重预算。随后处理同一实际 \(\rho_N\) 上的剩余 signed PP，并把原 W 许可和 stored-row 选择接入实际 lower-start tree。所有原 owner 几何条件必须真实实例化。

当前 sourceBank 恢复策略的物理下筛接口、模数界、舍入损失、one-bound 与已认证恢复增益已有代码和验收；这些不应再次列为零进展。仍缺含原 W 的原始旧策略 / starts 基值，不能把任意 CandidateBank 自动认作 saved constants 对应的原表。starts 端最终需要同一个实际系数上的 \(3\,{\rm FullVM}_A+{\rm FullVM}_H\) 分布误差。

F073 已覆盖 98,668 / 98,668 个盒子、pending=0；[全量回执](../f073/checkpoints/20261201-fullbank-final.json) 与 [Final.lean](../f073/checkpoints/Final.lean) 给出

\[
5900940623085383187303\le\operatorname{sourceRestoreTotal}
\]

及其除以 \(2^{80}\) 后对实际 restoration integral 的下界。这里是下界关系，不是把实际积分等同于证书整数。F073 的证书不能代替 U5 的独立 anchors 或列整数证书。

[P5OriginalFixedPrecisionCount](../../../ImbalancedChen/P5OriginalFixedPrecisionCount.lean) 已将 \(\delta=10^{-10}\) 的八组实际输入接入最终 count/hLower；[固定系数装配](../../../ImbalancedChen/P5OriginalFixedDensitySupplierAssembly.lean) 已证明数值严格余量。尚缺的是实际八组分析供应者。八组与十一项是同一账本的两种接口，不应计成十九项独立分析任务。

## 主线 C：任务｜状态

| 任务 | 状态 |
|---|---|
| F073：98,668 个恢复盒及实际积分下界 | **已完成并验收**；pending=0，本轮按既有对象哈希复用。 |
| F072：原 lower-start W 许可接入实际选择器 | **开放**；owner 几何与系数局部结果已有，`formRankEligible` 对 W 仍不放行。 |
| 实际 W 碰撞删除 | **本轮单 cell 结果已 DEPENDENCY_AUDITED**；全部 cells / atoms 的汇总仍开放。 |
| F043：同一实际 rho 的 signed PP | **核心分析估计开放**；charts、完整端点、proper powers 和本轮碰撞支付已形成局部供应。 |
| F075：当前 sourceBank 物理实现及认证恢复增益 | **局部接口已验收**；含原 W 的完整原策略与最终 starts 下界尚未闭合。 |
| 原旧策略 / starts 基值 | **开放**；仍须原 W-inclusive 旧树、实际选中行与原 saved constants telescope。 |
| hstarts：\(3U_1+U_2\) 下界 | **开放**；需原基值及同一 rho 的 paired PP 误差。 |
| h34：\(U_3+U_4\) 联合上界 | **开放**；原联合 table gains 必须保持联合归属。 |
| h5：\(U_5\) 下界 | **开放**；已有局部几何/历史整数接口，真实 Wu anchors 与列整数输入仍需供应。 |
| h6：\(U_6(E_N)\) 下界 | **开放**；须与 U11 保持同一掩码 \(E_N\)。 |
| h7：\(U_7\) 上界 | **开放**；保留全局账本中的 \(-2U_7\)。 |
| h8：\(U_8\) 上界 | **开放**；实际 envelope 供应者待完成。 |
| h9：\(U_9\) 上界 | **开放**；实际 envelope 供应者待完成。 |
| h1011：\(U_{10}+U_{11}(E_N)\) 联合上界 | **开放**；需原 raw joint cost \(+2\delta\)，保持同一 \(E_N\)。 |
| P5.6：八组固定精度与系数装配 | **条件装配已就绪**；数值严格余量已证明，实际八组输入未齐。 |
| 十一项 Chen 账本装配 | **条件代数接口已就绪**；与上述八组共用同一分析账本。 |
| hLower / 主线 C 最终闭合 | **开放**；最终 consumer 已有，等待实际供应链闭合。 |
