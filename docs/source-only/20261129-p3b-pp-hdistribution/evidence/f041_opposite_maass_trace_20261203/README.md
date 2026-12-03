# F041 异号迹的离散 Maass 回代

对应 1106 冻结稿 `analytic-appendix.tex` 的 `ana:spectral-polynomial` 和附录的谱归一化。`f041B15_opposite_trace_of_maass_basis` 在原实际 level、原负标记 beta 和共同正频率 `I` 上给出几何和等于离散 Maass 项加已验收的连续谱积分。

经典输入为原 `allFrameCuspSubspace` 上的 Maass Hilbert 基、实际商空间代表元和两处 cusp 的带符号 Fourier 系数 `R`。`hBasis` 把代表元绑定到该基的实际 L² 向量。`hFourier` 的等式是 `frameFourier = orderRadial * R`，其中 `orderRadial` 是本项目的 \(2\sqrt y K_\nu(2\pi|m|y)\)，cusp 使用原 `originalFrame`，整数频率保留其符号。这是对应原稿引用的谱基与 Fourier 展开输入类型。[Pascadi v3，(3.15)、(3.17) 与 Proposition E](https://arxiv.org/html/2404.04239v3#S3.SS3)

引用 (3.15) 使用的 Fourier 系数须与该式自己的 Whittaker 约定一起换算。输入型要求的是上述物理 Fourier 等式，具体体现为在实际参数及两处 cusp 上核对 \(2R K_\nu^{\rm project}=\rho^{\rm DI}K_{i\kappa}^{\rm DI}\)，以及文献基的 L² 归一化与 `carrierPushforward` 的一致性。[Pascadi v3，(3.15)](https://arxiv.org/html/2404.04239v3#S3.SS3)

原实际紧支撑 Poincaré 展开和 `common_orderProbe` 将两条向量的配对写成同一 K 探针乘原带标记 Fourier 行。对原离散 cusp 投影应用 Mathlib 的 Hilbert 基等式后，原 `f041B15_negativeAtom_trace_class_at_scale` 和逐行 Cauchy 控制证明了测试模式与基指标双重和的绝对收敛。`transformed_probes` 恢复同一原测试的 \(8K\) 乘子，离散尖点投影因此被替换成下面的显式 Maass 和式。

\[
\sum_j 8\,\operatorname{kTransform}(\nu_j,\Phi)
    M_1(j)\overline{M_\infty(j)},\qquad
\nu_j=\begin{cases}
i\sqrt{\lambda_j-1/4}, & \lambda_j\ge1/4,\\
\sqrt{1/4-\lambda_j}, & \lambda_j<1/4.
\end{cases}
\]

常规实谱可把双曲因子放回原正测度 `1/cosh(πt)`，异常谱的复阶等于原 `tau/2`。下游是 `f041ActualFullCusp_packet_estimate_of_native_classical_losses` 所需的逐项带符号迹。本步消去其异号 level 和式中尚未展开的离散 cusp 投影和双重求和交换。实际逐项及互素包载体、同号谱项、统一经典估计与整块 Eq. (25) 供应仍待接入。F041 的唯一终点 `eq:current-medium-conclusion` 仍为 OPEN。

严格编译、独立内核回放、传递公理与依赖见 `compiler/verification.json`。此前异号连续项的归一化见 [连续谱验收](../f041_opposite_continuous_trace_20261203/README.md)。
