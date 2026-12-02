# F044 的实际 Full87 互素修正

`P3BOriginalFull87CoprimeMeanCorrection.lean` 中的
`ImbalancedChen.P3BActualCoprimeMeanCorrection.eventually_original_full87_coprime_correction`
编译通过，独立内核回放通过。它使用实际加载的 Full87 系数对象。
冻结 F044 的当前分支完整源码验收仍为 OPEN，本轮新增冻结公式闭合数为 0。

## 与冻结公式的对应

冻结稿 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的
`argument.tex`（blob `90234d94460f1d7d59982635d7bf54c9b19250da`）中，
公式 `eq:current-coprime-correction` 对同一有限非负权族的
$X_W$ 和原始 prime-slot 互素掩码 $X_W^{(q)}$ 控制
$\sum_q \rho_N^{\rm up}(q)(X_W^{(q)}-X_W)/\varphi(q)$。

- Lean 用有限索引族逐个保留原始标签和 prime-slot，允许各成员秩不同，只要求共同的固定上界。权重与至少 $N^{a_*}$ 的素因子门槛都在原始非零权上。和式保留所有标签，包括产品等于或超过 $N$ 的项。
- 令 `d := sourceData originalRows4 originalAdmission4 e q0 chi omega`、`cap := N`。取实际 `P4AUpperTaggedBetaAttachment.support N N w z` 和
  `P1Full87ActualTaggedCoefficient.rho (width r) n d m N N w z tau L`。
  $w=N^{\nu\beta^2}$、$z=N^{19/96}$、$L=N^{\nu\beta}$ 与 A 线的实际源调用一致。
  [A 线原始源参数与系数](https://github.com/UyNewNas/goldbach-formalization/blob/ffa1886656a1bd9f47dde64fdddccabf60fbe898/verification/p1a-line-a-20261130/sources/ImbalancedChen/P4AStageOneRetainedEighthDensity.lean#L89)
- 真实 tagged 物理支撑定理先固定正 `tau0`，再对所有 $0<\tau\le\tau_0$ 和足够大 $N$ 使用 $q<N^{599/1000}\le N$。平方自由支撑给出 $q>0$，系数绝对值至多 1。先过滤零系数，再应用 B5 的实际 prime-slot 预算，得到 $8 k X_W N^{-a_*}(1+\log N)$ 上界，其中 $k$ 是固定秩上限。
  [实际 tagged 支撑](https://github.com/UyNewNas/goldbach-formalization/blob/ffa1886656a1bd9f47dde64fdddccabf60fbe898/verification/p1a-line-a-20261130/sources/ImbalancedChen/P1Full87ActualTaggedSupport.lean)
- 有限 `EReal` limsup 沿 `atTop ⊓ principal {N | Even N}` 应用于原同一个 $X_W$。用有限 $J+1$ 得到最终 $X_W\le\max(0,J+1)N/\log N$。现有 `eventually_powerLog_le_singularNormalization` 给出每个正容差下的 $o(H_N)$ 上界。`singularNormalization N` 即原 $C_NN/(\log N)^2$。该证明也覆盖 $J=0$。
  [归一化定义](https://github.com/UyNewNas/goldbach-formalization/blob/c95a1460b5bdb315e6bbdeb1ea500576ccb40892/ImbalancedChen/SingularSeries.lean#L123)

prime-slot 证明从已验收的 B5 compact 模块移至 `P3BCoprimeMeanPrimeBudget`，两个实际消费者共用同一份证明。原 compact 有限界和终端小量界在 B 环境复编并回放。新的原始第四源 Full87 公式在 P1 环境编译并回放，且该公式和 prime-slot 最终声明的传递公理均为 `propext`、`Classical.choice`、`Quot.sound`。

## 加载对象与可重建性

P1 的依赖图展开了 1,770 项项目声明，分别追踪 type 和 proof-value 边，匹配 247 个实际模块对象。对象指纹和有序导入根见 `compiler/`。其中 243 个对象与 A 线固定来源记录逐个 SHA-256 相同，证据包含 217 项当前源对应、16 项固定验证源对应、6 项源码未绑定、3 项缓存源与固定仓库源不同，以及 1 项旧归档对象仍待完成归档源绑定。其余四项是两个新模块和两项 B 输入。
[固定 A 线来源及缓存变体](https://github.com/UyNewNas/goldbach-formalization/tree/ffa1886656a1bd9f47dde64fdddccabf60fbe898/verification/p1a-line-a-20261130/evidence/S1UpperBudgetAndRetainedEighth20261202)

六项未绑定在本次实际声明图中可达，分别为 `P1HistoricalFifthCommonSourceData`、`P1HistoricalFifthGlobalOwnerGate`、`P1HistoricalFifthIndexBridge`、`P1HistoricalFifthIndexPartition`、`P1HistoricalFifthLicensedOwnerGate`、`P1OpaqueRowBoundary`。三个变体为 `P1HistoricalFifthOriginalByteLiteral`、`P1OriginalFifthAdoptedOwnerBank`、`P5OriginalFifthPhysicalRange`。归档绑定项为 `P4AOriginalSavedSixthArchive`；固定源 SHA-256 `d37522ca…`、原始 55,625,280 字节 NPY SHA-256 `40662352…` 和实际加载对象 SHA-256 `080d9ba3…` 均已核对，证据记录单独列出载荷核验的范围。
[原第六源文件及原始数据的固定位置](https://github.com/UyNewNas/goldbach-formalization/tree/ffa1886656a1bd9f47dde64fdddccabf60fbe898/docs/source-only/20261102-resume-30s/s09_actual_full_sixth)

源码重放应按对象清单选取一个项目命名空间，使用固定 A 线的主树、验证目录与原始文件，再覆盖 B 的两项输入和本轮源码。该装载方式只为每个模块选取一份对象；当前仍有上列精确来源绑定待完成，需完成后才能用公开树单独复现全闭包。此证据未为 PP、上密度或主线终端增加闭合。F041、F043、F045 与 `hUpper` 仍为 OPEN。
