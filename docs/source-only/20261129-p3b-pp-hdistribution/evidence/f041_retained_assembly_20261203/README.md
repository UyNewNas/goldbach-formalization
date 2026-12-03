# F041 · 保留非零 Poisson 频的实际全和

冻结稿 1106 的 `analytic-appendix.tex` 从 `ana:kernel` 的共同截断进入 `ana:returned-polynomial`，再经 `ana:ratio-table` 回到 `eq:current-bare-bound`。新定理 `f041ActualBeta_rectangular_retained_return` 把逐块式 (25) 的界应用到该实际全和。它控制的是 `f041W4SmoothBlock_eq_diagonal_add_zero_add_retained_add_tail` 右侧的保留非零 Poisson 项。

实际非零 beta 键以符号、`log₂ |u|`、`log₂ z` 唯一分组。每个纤维严格等于原 `f041SignedDyadicBetaCarrier` 删去零系数后的集合。原 beta 在加入和式前已经合并全部 label 的复系数，分组保持该系数、级别互素掩码及复数求和。共用截止量来自同一 `f041CommonPoissonCutoff`，沿用 `f041BetaKernelCommonNonzeroPoisson_eq_sum_signed_dyadic` 拆分正、负 Poisson 频率。空频块直接为零。

从实际矩形块的原支持界证明 `|u|,z≤x^100`，从第二 owner 的真实模数长度证明共同截止量 `J≤x^(η+8)`，因此三条 dyadic 索引各只贡献一个对数。用任意给定的正指数统一支付。逐块平方界采用 `f041ActualBeta_signedPoissonBlock_return_physical` 输出的 `eq25Cost`，且以 `f041ActualBeta_rectangular_return_cauchyRatio` 归一化后取平方根。最终，在该原始逐块谱回代假设下，实际保留非零项乘归一化后的矩形 Cauchy 因子至多为 `K√Kblock x^(ε+(κ−15σ)/2)`。

本次消除了从逐一 signed/dyadic 式 (25) 的输出到原 W4 保留非零项的全和拼接。零 Poisson 频、截断尾部的已验收物理界使用同一 owner，进入当前独立矩形块前仍需核对适用条件。零差、实际 W2/E2 全和、同一实际谱族的带符号迹和经典估计应用仍是 F041 的终端依赖。新增闭合冻结 F 公式数为 0。
