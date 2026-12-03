# F041 · 实际矩形块的 `ana:ratio-table`

冻结稿 1106 `analytic-appendix.tex` 中，`ana:J-reduced` 的四个单项式要经过 `ana:ratio-table`，才能放入 `ana:bare-Cauchy-factor`。本模块证明 `f041ActualBeta_rectangular_reduced_return` 约束的实际 `eq25Cost` 在矩形 Cauchy 因子下满足该预算。

- 直接复用 `completed_spectral_upper_bound` 和 `D2_eq_frozen`。其中 `D_1,(|a|/x)D_1,D_2` 均为原稿量，零 Poisson 模通过已验收的 `zero_mode_le_D1` 付款。其条件 `(UR)^2≤x` 从实际非零块的 `R≤2Q₃` 及原 medium 几何推出。
- `f041W2RoughSlice_le_smoothW4` 的矩形因子以 `R₁R₂S₁²S₂` 为分母。`f041W2RoughSlice_product_scales_comparable` 给出 `R₁S₁≤16 R₂S₂`，所以实际平方归一化的代价至多是原单边归一化的 256 倍。两侧 owner 始终保留。
- 从同一块的 `S≤2Q₂,R≤2Q₃` 及原 medium 两条尺度假设推出 `D₁,D₂≤128x^(−15σ)`。再用 `|a|/x≤x^κ`，得到统一的 `x^(ε+κ−15σ)` 上界，供 `eq:current-bare-bound` 中的四次方根使用。

新定理 `f041ActualBeta_rectangular_return_cauchyRatio` 消除了实际式 (25) 的四单项式到矩形 Cauchy 预算之间的缺口。下一处稿内拼接是把该预算用于同一粗块的全部保留 Fourier/Poisson 子块，与零差项及尾部一并接回实际 W2 和 E2。实际谱族的逐项迹、大筛及统一损失预算仍处于此前登记的稿外输入边界。F041 未闭合，本轮新增冻结 F 公式数为 0。
