# F041 · 实际独立 owner 的 W2 回代

冻结稿 1106 的 `ana:bare-Cauchy-factor`、`ana:W4-expansion` 与 `eq:current-bare-bound` 之间，`f041W2RoughSlice_norm_le_rectangular_return` 把完整的 `f041ActualW4_rectangular_return` 代入已验收的 `f041W2RoughSlice_le_smoothW4`。本定理控制原 `f041W2RoughSlice`，保留两个 rough owner、两个 smooth label、原共用频率区间及实际 q-cell。

- 直接在原三个 q-cell 中取整数下端 `q₀`，证明 `Q₁/2≤q₀`。因此两个 Cauchy 步使用的 `q₀⁻²` 可以由 W4 回代的 `Q₁⁻²` 预算支付，代价至多为 4。
- 对实际非零切片，以原 rough 支撑得到 `D₀≤8x^(−8σ)`。实际矩形 W4 块的三个原 dyadic 索引分别来自 `D,C,F≤x^8`。统一支付块数、Cauchy 中的对数及 W4 的幂次损失。
- 在原逐块式 (25) 的界下，开平方后的实际 W2 范数至多为 `K (U²/Q₁) x^ε (x^(−4σ) + √(1+√Kblock) x^((κ−15σ)/4))`。原本为零的切片直接处理。此估计保持 `Kblock` 对实际矩形块的一致性。

本次消除了完整 W4 到独立 owner 的 W2 切片的回代缺口。下一实际消费者是 `actualSquareE3_prefix_eq_four_owned_W2`，它仍需支付全部 rough owner、smooth label 与共用 Fourier 频率的和。此后的 E3/E2 全和以及同一谱族上的经典输入与统一损失预算仍待完成。F041 尚未闭合，新增闭合冻结 F 公式数为 0。
