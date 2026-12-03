# F041 的经典谱尺度损失

冻结稿 `analytic-appendix.tex` 中的 `ana:packet-coefficient`、`ana:regular-large-sieve`、`ana:exceptional-fixed` 和 `ana:exceptional-average` 共用 `ana:spectral-polynomial` 的实际带标记包。`f041ActualFullCusp_packet_estimate_of_native_classical_losses` 直接调用已验收的 `f041ActualFullCusp_packet_estimate_of_signed_trace`，消去它原先的乘积预算前提 `hmReg` 和 `hmExc`。输出仍为原实际 `U` 的式 (24) 包估计，含物理回代需要的同一 Fourier 模式权重。

令 \(x=UV\)、\(m_*=|\mathfrak a|\nu\)、\(M=\kappa+120\)，并取原消费者的 \(\delta=\min(1/4,(\varepsilon/8)/(44M))\)。把既有非零 beta 支撑的尺度界抽为 `f041ActualSpectralBlock_native_scale_caps`，原 `f041ActualRegularFiniteLoss_rectangular` 复用同一证明且保持声明类型。对非零质量的实际包，原 packet fibre 给出 \(\nu\mid |q_1|\)，原 Fourier 块和 beta 支撑给出

\[
2Zm_*\le x^{\kappa+40},\qquad 2ZL_c\le x^{39},\qquad ZP\le x^{15}.
\]

ABL 的平方范数常数取固定系数乘 \((2Zm_*)^\delta\)，Pascadi A 和 J 的常数分别取固定系数乘 \((2ZL_c)^\delta\) 和 \((ZP)^\delta\)。这里 `2Z` 覆盖实际 level 区间和两个完整 level chart，`P` 覆盖原 `Pc`。常规大筛的两路尺度幂继续出现在原实际估计中，固定系数直接进入 `DN, DM`。两组常数乘积至多使用 \(x^{3M\delta}\le x^{\varepsilon/8}\)。空或零质量包按原有限和直接为零。

外部输入保持显式。实际应用仍须从已登记的原引用给出同一真实 regular/exceptional 谱族的带符号逐项迹、原 Fourier 系数及测度、常规乘子界、两路 ABL、Drappeau/Pascadi H、Pascadi A/J 与同族异常谱隙。有限尺度的 ABL 除数和未分歧 Hecke 损失、A/J 尺度依赖在此只作为对应引用的精确输入使用。由这些输入同时取得统一常数并形成全部实际块的 Eq. (25) 供应者，仍是 `f041RestrictedMedium_of_actual_signed_Eq25` 的缺口。F041 `eq:current-medium-conclusion` 仍为 OPEN。

固定编译环境、源码指纹、严格编译、传递公理和独立回放见 `compiler/verification.json`。引用和归一化见 [经典输入登记](../f041_classical_input_registry_20261203/README.md)。
