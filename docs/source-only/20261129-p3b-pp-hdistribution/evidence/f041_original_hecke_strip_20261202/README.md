# F041 原正轨 Hecke 条带展开

`OriginalHeckeStripPairing20261112.unfolded` 保留历史源码的定理陈述。对任意正 level (N)、(r ge 1)、(m>0)、(s>0) 与原权 (2r) 的任意 cusp form，原 `gamma0Carrier N` 上完整 parabolic trace 的积分等于原 q-expansion 系数乘以
\[
(4\pi m)^{-(2r+s-1)}\Gamma(2r+s-1).
\]
证明使用实际抛物条带的绝对可积性与展开、原 reduced carrier 的零测边界、未缩放的双曲 chart 乘积测度 (dx\,dy/y^2)，以及实际宽一 Fourier 积分。权二实例直接得到 ((4\pi m)^{-(s+1)}\Gamma(s+1))。[证明](../../ImbalancedChen/Part3OriginalHeckeStripPairing.lean)

实际源码已实编，权二类型检验和独立内核回放通过。五个公共根仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。回执绑定历史陈述、当前源码、达到的对象与类型及证明值依赖。[验收回执](compiler/final_verification_receipt.json)

F041 仍为 OPEN，新增冻结公式闭合数为 0。下一步是将该积分逐项识别为实际正则化 Poincaré 序列的 Petersson 配对，证明其权二 Abel 极限，并核对物理 Kloosterman–Bessel 几何行。
