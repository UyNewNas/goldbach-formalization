# F041 的逐项带符号 Kuznetsov 接入

本模块对应 1106 冻结稿的 `ana:spectral-polynomial`，供应 `f041ActualFullCusp_packet_estimate_of_native_classical_losses` 的 `hTrace`。实际消费者的共同频率区间 `I`、原互素包、原标记与负相位均保持原取值。 `actual_packet_trace` 用已验收的 `f041ActualBeta_signedPacketNormalization` 核对原非零标记及整包统一符号，再用 `f041B15_modulusTerm_tsum_eq` 将正类模数列接回消费者的自然模数列。

## 经典输入及适用范围

`sourceTrace` 登记 Drappeau 引理 4.5 的 (4.13)–(4.19)，以及该应用的绝对收敛条件。它在原 level `z`、平凡特征、尖点 `∞` 与 `1`、正频率 `n` 及非零带符号标记 `m` 上使用原 `spectralTest l Y₀`。两处尖点的矩阵和 `c√z` 模数来自引理 4.3 在 `r=z,s=1` 的应用。原测试的平滑性与正实紧支撑来自 `spectralTest_contDiff` 及 `spectralTest_tsupport_strict`，满足 (4.8) 在零处及无穷远的条件。(4.13) 是完整同号迹，覆盖 `z=1` 的重合尖点情形。异号时全纯乘子为零。[Drappeau，引理 4.3 与 4.5](https://arxiv.org/pdf/1504.05549#page=12)

实际应用的 `M z` 取完整 Maass 正交基的实谱部分，`E` 取实际 levels 上同一基的异常项，`H z` 取全部偶权 Petersson 基。带符号的两处 Maass 行均使用 `R=√|m| ρ_D(m)`。这与项目物理展开的 `2√y K` 相合，因为引文的 `W_{0,it}(4π|m|y)=2√|m|√y K_{it}(2π|m|y)`。实谱权为 `1/cosh(πt)`，异常谱权分别复用已验收的同号 J 和异号 8K 乘子。非零引数的 `plusTransform_eq_printed` 和零处的 `plusTransform_zero` 给出 (4.10) 的实际可去中心。全纯行使用冻结稿的 Petersson 归一化，(4.15) 将 `2 i^k∫J_{k−1}Φ dy/y` 配到 `1/(2π)` 原子权。[Drappeau，(4.7)–(4.19)](https://arxiv.org/pdf/1504.05549#page=11)

连续项先用引文的 Whittaker 行和 `dt/(4π)`。已验收的 `nativeR_eq_geometric` 与 `critical_prefactor_norm_sq` 证明两行的 Gamma 因子精确抵消分母的 `cosh(πt)`。换用冻结稿的 `printedR` 和 `dt/π` 时，两种符号的测试乘子均除以 4。入射尖点使用实际 `Parameters z`，权重保留在测度中。Lean 核验了转换、三部分逐项积分和原异常 level 筛选。[冻结稿所引的连续谱归一化](https://arxiv.org/html/2404.04239v3#S3.SS3)

## 终端缺口

已给出 `hTrace` 在每个实际互素包及共同频率区间上的供应者，输入为原引用的逐项分量式及绝对收敛。仍需把同一谱族的 Kim–Sarnak、ABL、Drappeau/Pascadi H、Pascadi A/J/D 及统一损失预算实际交给消费者，形成统一的实际块 Eq. (25) 供应。F041 唯一终点 `eq:current-medium-conclusion` 仍为 OPEN。本轮新增冻结公式闭合数为 0。
