# F041 异号迹的连续谱项

对应 1106 冻结稿 `analytic-appendix.tex` 的 `ana:regular-norm` 与 `ana:spectral-polynomial`。`f041B15_opposite_continuous_printed_trace` 在每个实际 level `z` 上从原 `cuspOneMatrixSum` 几何和出发。它保留原 `c>0`、`Coprime z c`、beta 系数、负整数标记、无穷远正频率 `I`、两侧相位和 Fourier 系数的共轭方向。

原 `nativeR_eq_geometric` 在同一实际 Eisenstein 标签 `b` 和实高度 `t` 上把两条 Fourier 行转成 `printedR`。一侧共轭后，两 Gamma 因子的乘积由 `critical_prefactor_norm_sq` 给出 `cosh(πt)`。原空间分解的连续系数为 `dt/(4π)`。在稿内 `dt/π` 约定下，完整的异号连续谱项因而是

\[
\frac{1}{\pi}\int_{\mathbb R}
  \frac{W_-(t)}{4}\sum_b P_1(b,t)\overline{P_\infty(b,t)}\,dt,
\qquad W_-(t)=\operatorname{oppositeWeight}(\operatorname{spectralTest}(\ell,Y_0),t).
\]

`transformed_probes` 在同一原测试下重组出 `8 * kTransform`，连同实际 Gamma 因子得到这里的 `oppositeWeight`。`f041B15_negativeAtom_continuous_rows_norm` 从原连续正交投影给出每个归一化 atom 的 \(L^1\) 上界 \(\pi\|V_\infty\|\|V_1\|\)。原 `f041B15_negativeAtom_trace_class_at_scale` 使这些上界经原系数加权仍可求和，因此积分和整条测试重组的交换也已证明。已验收的 `f041B15_negativeAtom_continuous_rows` 声明类型保持原样，复用同一个增强证明。

在同一原始 \(K\) 积分约定下，本式 \(W_-/4\) 与 Pascadi (3.18) 的异号变换相差乘子 \(\pi/2\)。Pascadi (3.27) 使用两个正指标系数的乘积，此处使用原负标记行与无穷远正频率行的共轭积。接入引用时需要一起核对这一常数、两侧 cusp 与指标转换和同一谱标签。[Pascadi v3，(3.16)、(3.18) 与 (3.27)](https://arxiv.org/html/2404.04239v3#S3.SS3)

本次消除了实际异号迹连续项的混合 cusp Fourier 归一化、变换重组和求和积分交换。`f041ActualFullCusp_packet_estimate_of_native_classical_losses` 的逐项带符号迹仍需接入完整谱族。当前结论按 level 保留原离散 cusp 投影，后续须在原互素包及逐项载体上接入离散 Maass 的常规项和异常项，并接入同号谱。Medium 所需的统一实际 Eq. (25) 仍待给出，F041 `eq:current-medium-conclusion` 仍为 OPEN。

编译、独立内核回放、公理与依赖审计见 `compiler/verification.json`。引用、原归一化和精确经典前提见 [经典输入登记](../f041_classical_input_registry_20261203/README.md)。
