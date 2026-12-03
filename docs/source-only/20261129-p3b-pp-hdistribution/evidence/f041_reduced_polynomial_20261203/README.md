# F041 · 实际矩形块的 `ana:J-reduced`

冻结稿 1106 的 `analytic-appendix.tex` 由 `ana:returned-polynomial` 经 `ana:scale-substitution`、`ana:norm-insertion` 到 `ana:J-reduced`。本模块证明这段推导在实际非零矩形块上的不等式，随后由 `ana:ratio-table` 和 `f041W2RoughSlice_le_smoothW4` 使用。

`f041ActualBeta_rectangular_reduced_return` 直接接收 `f041ActualBeta_signedPoissonBlock_return_physical` 右侧的 `eq25Cost`。包内平方质量由同一个 `f041ActualBeta` 在 `f041CoprimePacketFibre` 上计算，总平方质量由同一 signed/dyadic 载体给出。复用已验收的 `f041ActualBeta_rectangular_normInsertion`，从实际 beta 范数证明每包的 `1/ν` 因子。由 `ν^(7/32) ≤ ν` 和 `f041ActualCoprimePacketIndices_subpower` 给实际有限包的总损失付款。

长度比较使用 `f041RectangularOccupiedW4_caps`、`f041W2RoughSlice_product_scales_comparable`、`f041W2RoughSlice_cutoff_scaleSubstitution`，以及原 signed difference 载体的输出界。两侧 `(R₁,S₁)`、`(R₂,S₂)` 保持独立。仅用乘积比较控制实际 `C`。用第一个实际 owner 的 `R,S` 取 `D₀=UR`、`C₀=URS`、`Y₀=UR²S³/V`、`Z₀=S²`，输出冻结稿的三个非负项组，包含两个常规单项式、改进项和原零模项。总幅度是 `(H₀ S)²(U/Q₁)`。从任意正 `ε` 取 `e=ε/10`，长度、范数、包数及 cutoff 共支出至多 `x^(9e)`，统一常数先于所有实际块选定。系数全零的块直接由原平方质量为零处理。

当前编译声明闭合了 `eq25Cost` 到 `ana:J-reduced` 的实际块估计。逐项带符号迹及同一谱族上的经典估计和统一常数预算保持原有显式边界。由 `ana:ratio-table` 进入 E2 全和和 `eq:current-medium-conclusion` 的连接仍待完成。新增闭合的冻结 F 公式数为 0，F041 仍 OPEN。
