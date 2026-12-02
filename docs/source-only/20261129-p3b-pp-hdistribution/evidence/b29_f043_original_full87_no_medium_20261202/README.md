# F043 原 Full87 的 no-medium 保留频率

`P3BOriginalFull87NoMediumRetainedModes.eventually_original_full87_occupied_noMedium_retainedMode_logAccuracy` 证明原 Full87 权重下，实际占用且 `firstMedium = none` 的 rank-two 块对，在每个固定精度 $A$ 下均满足 $N/\log^A N$ 的有符号误差界。定理先选取正的 $\tau_0$，然后对每个 $0<\tau\le\tau_0$ 取足够大的 $N$。此后估计同时适用于所有符合条件的 chart、Heath–Brown order、块对和 $\|\xi\|\le 1+\log N$ 的保留频率。

系数取自原第四层 `sourceData originalRows4 originalAdmission4 e q0 chi omega`，并使用 `cap = N`、$w=N^{\nu\beta^2}$、$z=N^{19/96}$、$L=N^{\nu\beta}$ 和原 `P1Full87ActualTaggedCoefficient.rho`。模数集合是 `P4AUpperTaggedBetaAttachment.support N N w z`，权重仍是 `modeBlockMass`。证明从原 support 中删去零系数，逐项保持完整有符号和。F044 已验收的原 Full87 物理范围提供 $q<N^{599/1000}$，而 B20 的实际两长估计接收 $q\le N^{3/5}$。两边共用 `finiteProductSignedError` 定义的 primitive coprime mean。

`P3BActualTwoLongShortPower` 明确使用 `BrunScalarBounds.eventually_const_mul_log_rpow_le_rpow`。该限定消除了混合环境里两个同名定理造成的歧义，沿用 B20 的定理陈述与证明方法。混合环境生成的 `P3BActualNoMediumRetainedModes.olean` 与 B20 已验收对象逐字节相同。

P1 在固定 Lean 和 Mathlib 版本上核对 114 项源码与对象，最终四个模块均完成实际编译及独立 `leanchecker` 回放。Full87 根只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。类型与证明值依赖图含 2492 个项目声明。两条来源实际共用的 25 个声明完成了逐项类型和证明值摘要比对，25 项全部相同。24 个预热对象的完整 SHA256 与本机 B20 不同，其中有 22 份邻接源码与 B20 字节相同。其余两个模块中，实际到达的 6 个声明的陈述均相同，5 个完整声明代码相同，第 6 个只有两个局部证明命令的执行顺序不同。[最终验收](compiler/final_verification_receipt.json) · [源码和对象绑定](compiler/p1_source_object_bindings.tsv) · [暖对象声明核对](compiler/warm_variant_declarations.json)

此 no-medium 源分支为 `SOURCE_CLOSED`。完整 F043 仍为 `OPEN`，后续需要对同一实际 $Q,\rho,W$ 完成 medium 谱界及原 PP 汇总。本轮新增冻结公式、S1 变体及数值证书均为 0。
