# F041 · 独立矩形块的完整 W4 回代

`f041ActualW4_rectangular_return` 将冻结稿 1106 中 `ana:W4-expansion`、`ana:kernel` 的四个实际项合回同一个 `f041W4SmoothBlock`。在原式 (25) 的逐块平方界下，归一化后的 W4 由 `K x^ε D₀ + K(1+√Kblock)x^(ε+(κ−15σ)/2)` 控制。归一化因子与 `f041W2RoughSlice_le_smoothW4` 使用的独立矩形分母相匹配。

- 保留非零频复用 `f041ActualBeta_rectangular_retained_return`。将已有的 signed/dyadic 分组与模数上界移入两个共享证明，已验收的保留频定理声明保持原样。
- 零 Poisson 频复用 `f041ActualBeta_zeroPoisson_sq_le_subpower`。实际分组给出 `Y≤x^100`，连同原 residue 上界推出 `2|a|Y≤x^(κ+102)`，因此在两个独立 owner 下可以直接应用原零频界。
- 截断尾部使用 `f041BetaKernelPoissonTail_norm_le` 和第二 owner 的真实 `C≤x^8`。选择整数阶数 `n=⌈16/η⌉`，共同截止量的 Fourier 衰减支付模数和的 `x^16`。尾部和零 Poisson 频均由式 (25) 的 `D²YZ B²` 项支付。
- 零差项走 `f041ActualW4Diagonal_rectangular_normalized`，与另外三个 Poisson 项通过 `f041W4SmoothBlock_eq_diagonal_add_zero_add_retained_add_tail` 在原复系数上合并。

剩余直接消费者是实际 W2 的矩形 Cauchy 和 E3/E2 全和。逐块式 (25) 依赖的同一真实谱族、带符号迹及经典输入和统一预算仍待落实。新增闭合冻结 F 公式数为 0。
