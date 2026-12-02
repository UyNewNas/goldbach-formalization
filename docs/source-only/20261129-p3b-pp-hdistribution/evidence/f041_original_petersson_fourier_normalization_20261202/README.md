# F041 原两 cusp 的固定权 Fourier 归一化

`Part3NativeHolomorphicFourierNormalization` 以 Mathlib 的实际 cusp form 和完整 \(q\)-展开为源。权重 \(2r\) 下，纸稿归一化的 \(R(n)\) 等于原 Fourier 系数乘 \(\sqrt n/(4\pi n)^r\)。原积分对任意正高度成立，完整展开含原 \(n=0\) 项。

`Part3OriginalHolomorphicCuspFrames` 在同一个 \(\Gamma_0(N)\) cusp form 上施加原权重 \(2r\) slash 作用。已核对无穷远框架为恒等矩阵，cusp-one 框架为原 `oldSL`。原整数抛物共轭给出严格周期 1。两个实际框架均保留完整 Fourier 积分及 \(q\)-展开，原 sieve 系数与 `frameR` 的倍率为 \((4\pi)^r\)。

`Part3OriginalPeterssonFourierFactors` 验证了原未缩放双曲测度展开所用的垂直积分
\[
  \int_0^\infty y^{2r-2}e^{-4\pi my}\,dy
    =(4\pi m)^{-(2r-1)}\Gamma(2r-1).
\]
把两侧实际框架的 \(q\)-系数换回原 \(R\) 后，`normalization_factor` 给出原 \(4\pi\Gamma(2j+1)\)。类型验收直接应用于固定 \(N\) 的同一实际 cusp form、原两矩阵和任意正标记，并检验权二 \(j=0\) 的因子为 \(4\pi\)。

三个模块均无警告实编并独立通过 `leanchecker`。八个公共根只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。图中分别记录实际类型及证明值依赖。[验收记录](compiler/final_verification_receipt.json)

已验收的是原固定权 Fourier 与 \(4\pi\Gamma\) 归一化。完整 F041 仍为 `OPEN`。下一证明段需要实际 Petersson 空间和全基、Poincaré 的 Riesz / 展开同一性及固定权轨道公式，之后接回已验收的共同绝对交换。原档的字面导入扫描有 23 个冷项目模块到 Petersson 空间，81 个到带权 Petersson；这些数字包含仅由旧 import 引入的模块。本轮新增冻结公式、S1 变体及数值证书均为 0。
