# F041 的经典谱输入到 Medium 终端

`f041RestrictedMedium_of_classical_spectral_inputs` 对应 1106 冻结稿 `eq:current-medium-conclusion`。证明从 `ClassicalInputs` 的逐项迹和经典谱估计推导原 `ana:spectral-polynomial` 和 `ana:returned-polynomial`，再向 `f041RestrictedMedium_of_actual_signed_Eq25` 提供它要求的每个实际 signed Poisson 块上界。

## 同一实际谱族

每个正整数 level 共用两处实际 cusp 的完整谱行。Maass 实谱和异常谱取同一组基的相应 `λ` 范围，异常 level 平均只截取该固定基的有限 level 子族。全纯谱用偶权 Petersson 基和高度 `k−1`。连续谱是项目的实际 `Parameters z` 行。三个常规分量继续使用 `1/cosh(πt)`、`1/(2π)` 和 `dt/π`。异常谱使用前一轮接入的同号 J 与异号 8K 乘子。[逐项迹与归一化](../f041_drappeau_signed_trace_20261203/README.md)

| 输入 | Lean 字段 | 应用 |
| --- | --- | --- |
| Drappeau 引理 4.3、4.5 | `trace` | 原平凡特征、cusps `∞,1`、非零带符号标记及实际平滑测试。分别使用完整同号迹和异号迹。 |
| Kim–Sarnak | `gap` | 同一异常 Maass 行满足 `975/4096 ≤ λ < 1/4`，对应 `τ ≤ 7/32`。 |
| ABL 引理 3.1、3.2 | `regularPacket`、`exceptionalPacket` | 标记尺度与 level 互素、商变量与标记尺度互素。保留 cusp-one 平移的两个原相位，并在各自的原正谱权内计入平方包价。 |
| Drappeau 命题 4.7、Pascadi H | `regularSieve` | 两处原 Fourier 行的累积 (L^2) 范数。窗口为 (V\ge1)、(n\in(L,2L])、(L\ge 1/2)。 |
| Pascadi A | `exceptionalFixed` | 原 cusp-one 异常行，选用原稿较小的阈值 `max(1,z/L)`。 |
| Pascadi J | `exceptionalAverage` | 原 infinity 异常行，共同完整窗口 (m\in(N,2N])、共同线性相位及有限 level 切片。正能量允许限制到实际 level 集合。 |
| Pascadi D | `test` | 原 `spectralTest` 在 `ana:spectral-polynomial` 中的常规中心界与尾界。模式损失用既有 `testWeight J₀`，阶数与常数先于实际算术数据固定。 |

经典引用见 [Drappeau §4](https://arxiv.org/pdf/1504.05549#page=10)、[ABL §3](https://arxiv.org/abs/2005.13915v1)、[Pascadi v3](https://arxiv.org/html/2404.04239v3#S3.SS3) 和 [Kim–Sarnak](https://doi.org/10.1090/S0894-0347-02-00410-1)。字段均为公开可检查的输入型。

## 稿内推导

`actual_packet_trace` 供应每个原互素包在共同频率区间上的 `hTrace`。单频率的大筛范数和有限和给出两侧截断的 `MemLp`。逐项迹的可积性给出实际有限交叉行的可测性。异常层平均在原来的两个端点校正尺度上调用 J，并把它的 `(QN)^δ N(N+Q)` 放回原 `(ZP)^δ P(P+Z)` 预算。原 level 上界使 ABL 和 A 的本地尺度服从已有统一预算。

此后直接复用 `f041ActualFullCusp_packet_estimate_of_native_classical_losses`，其中已调用已验收的同号与异号异常谱测试界。 `f041ActualBeta_signedPoissonBlock_return_physical` 用原包质量和 Fourier 损失完成式 (24) 与式 (25) 的物理回代，指数为原消费者所需的 `σ/280`。实际 dyadic level 下界为 `2^v ≥ 1`，四个 owner 的下端点上界由其原有限 owner 集合推出。最终结论使用原 `RestrictedMediumTarget F`，沿用原算术假设和 `UniformAuxiliarySW`。

终端原先要求外给整块 `hSpec`。本证明消去该前提，剩余外部谱数据均在同一 `ClassicalInputs` 中显式登记。
