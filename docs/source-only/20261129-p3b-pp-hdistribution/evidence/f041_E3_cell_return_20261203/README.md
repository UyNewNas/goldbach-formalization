# F041 · E3 的实际四端点与变差回代

`f041ActualE3_cell_return` 接入冻结稿 1106 的 `eq:current-bare-bound`、`ana:phase-variation`，得到 `ana:E2-final` 之前的单个实际 E3 cell 界。此前验收的 W2 估计经 `actualSquareE3_prefix_eq_four_owned_W2` 回到原矩形 bare prefix，随后由 `exists_actualSquareE3CellSource_norm_le_barePrefixMax` 处理原变差。

- 四端点保持原交错符号与实际 q-cell。先对实际独立的两个 rough owner 和两个 smooth label 求和，再乘原 `f041FourierEnvelope` 进行共同 Fourier 频率求和。该包络的总质量由已经验收的 `f041FourierPeriod_log_bound` 限制。
- 每个 rough owner 的两个索引来自真实因子上界 `2Q₂,2Q₃`。两个原光滑标签银行各由 `Y²` 控制，它们的损失复用已有光滑截止预算。
- 在原逐块式 (25) 的假设下，`actualSquareE3BarePrefixMax` 得到原零差与谱项的 `x^(−4σ)`、`x^((κ−15σ)/4)`。原变差只计一次，随后 `actualSquareE3CellSource` 的两个指数分别为 `−4σ+5κ`、`(21κ−15σ)/4`，另有统一可选的 `ε` 损失和保留的 `Kblock` 常数。

当前结果适用于原 dyadic 区间中有非零 Lambda 的实际 `d`。从这些 cell 进入 `actualSquareRetainedCRT` 时还要处理零切片、完整 `d` 和及外层归一化，再接 E2、Medium。逐块式 (25) 所需的同一实际谱族及经典输入仍按既有外部边界保留。新增闭合冻结 F 公式数为 0。
