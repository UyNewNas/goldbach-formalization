# F041 · 冻结稿 1106 的经典输入与当前依赖

当前终点是 `argument.tex` 的 `eq:current-medium-conclusion`。本批处理 `analytic-appendix.tex` 中 `ana:packet-coefficient` 到 `ana:spectral-polynomial` 的异常谱测试输入。消费者是 `f041ActualFullCusp_packet_estimate_of_classical_inputs`，其输出经 `f041ActualFullCusp_price_uniform` 进入已经验收的物理回代。`eq25Cost` 对应 `ana:returned-polynomial`。

## 已消除的前提

`f041ActualFullCusp_packet_estimate_of_signed_trace` 从逐项迹的真实整数标记 `mark q` 选择异常谱乘子。异号为原 `8*kTransform (tau(lambda)/2) (spectralTest ell Y₀)`，同号为原 `exceptionalWeight` 除以 `cos(π*tau(lambda)/2)`。已验收的 `f041ActualBeta_signedPacketNormalization` 证明同一带符号包中所有实际标记的符号相同，因而逐项选择与整个包使用的 `FE` 一致。两边使用同一 `lambda`、同一异常谱有限载体及原 `REone, REinf`，并保留两个 beta 相位、共同频率区间和共轭方向。

`f041ActualSignedExceptional_test_bound` 在原谱隙下提供一个跨原子、级别、包和 Fourier 模式的常数 `Cexc`。代入 `CE=Cexc*testWeight J₀ (ell 0)` 后，经典消费者原来的独立 `hFE` 和预算中另行索取的 `CE` 权重界由 Lean 直接证明。新定理沿用 `J₀ ≥ 2`，输出对原 `U` 和原包平方质量的统一式 (24) 不等式，具有物理回代的 `K*x^(ε/4)*testWeight^2` 系数。原公开定理保持原样。

## 稿外经典输入登记

下表的 Lean 类型均为当前实际消费者的显式前提。登记范围包含所需引用、归一化及应用条件。实际谱族的构造及相应 Lean 供应者仍须核对。

| 输入与稿内位置 | 精确 Lean 消费类型与实际适用条件 |
| --- | --- |
| Drappeau Lemmas 4.3、4.5 与 Pascadi Proposition E (3.24)–(3.27)，`app:classical`、`ana:spectral-polynomial` | 对实际 `z∈levels, q∈Ez z, n∈I`，`Integrable (R z q n) (μ z)`，并且原 `geom q n = ∫ R z q n dμ_z + ∑_{level v=z} Q q n v`。模为 `c√z`，`c>0` 且 `(c,z)=1`，自变量为 `4π√(n|mark q|)/(c√z)`。原平方根 cusp 矩阵对应无穷远与 cusp 1，字符平凡。右侧按真实符号选谱权并保留原共轭方向。同号包含偶权全纯项，异号全纯项为零。正号 inverse trace 的等指标项在归档推导中恰好抵消一次。 |
| Kim–Sarnak Appendix 2 Proposition 2，`app:classical` | 对同一异常 Maass 基逐个要求 `975/4096 ≤ lambda v < 1/4`，令 `tau=2√(1/4−lambda v)≤7/32`。有限处在 `(markScale,z)=1` 的未分歧素数上使用 (7/64) 的 Hecke 指数，平方后是 (7/32)。 |
| ABL Lemmas 3.1–3.2、(3.3)，`ana:packet-coefficient` | 常规项在每个 `spectralCut (height z) V`、`V≥1` 上比较原 `sgn*M*n` 行与原 `sgn*n` 行的积分平方范数。异常项在同一级别的完整有限异常族上比较同一对行，保留每个标签的 `(1+Z/L)^tau`。系数 (b_n) 是有限复系数，(nin[L,2L))，(L=Y/ν)。(M=|a|ν)、((M,z)=(n,M)=1)。原相位分别为 `e(−sgn*M*n/z)` 和 `e(−sgn*n/z)`，不能丢掉其 signed 校正。当前右侧乘数分别是 `KABL*M^(7/32)` 与 `KEA*M^(7/32)`。谱包的 Frobenius 范数和除数损失由这些常数承担。 |
| Drappeau Proposition 4.7、Pascadi Lemma H，`ana:regular-norm`、`ana:regular-large-sieve` | 对常规测度的两侧原 Fourier 行，分别在 `Ioc Lc (2Lc)` 与 `Ioc Pc (2Pc)` 上输入平方范数估计。(L_c=\lceil L\rceil-1/2)，(P_c=2^r-1/2)，允许下端 (1/2)。高度 (V≥1)，右端是 ((zUV)^δ(V^2+U/z)Ksum|b_n|^2)，(U=L_c,P_c)。系数独立于谱高度，两个 cusp 参数均为 (1/z)。常规测度须同时给出行的截断 `MemLp … 2` 及相关可测性。 |
| Pascadi Lemma D (3.20)、(3.21)，`ana:spectral-polynomial` 前的两条 Bessel 界 | 原 `spectralTest ell Y₀` 的紧支撑在 ((Y₀/16,16Y₀))，既有 jet 证明给出 (Y₀^{-j}) 乘 Fourier 模式权重。低段在 (|height|lemax(1,2Y₀)) 需要 (C_{m test}(1+|log Y₀|)/(1+Y₀))，高段需要 (C_{m test}(|height|^{-5/2}+Y₀|height|^{-3}))。Lemma D (3.21) 原文适用 (|r|ge1)，覆盖该高段。式 (3.20) 写在 (r
e0)，实际消费还需要同一归一化的零值延拓。此前已核验正号中心延拓，但整套实际常规乘子和统一测试常数仍须实例化。 |
| Pascadi Theorem A (1.4)–(1.5)，`ana:exceptional-fixed` | 真实 cusp 1、单一级别 (z)，(X=max(1,z/L_c))，和式在 (lambda_v<1/4) 上以 (X^{	au_v}) 加权，平方范数右端是 `KEN*(1+Lc/z)*sum ‖b n‖²`。(L_cge1/2)，(b_n) 可随级别变化且独立于谱高度。(X) 落在原允许范围 (max(1,z/L_c,z^2/L_c^3)) 内，((zL_c)^delta) 的支出须计入 `KEN`。 |
| Pascadi Theorem J，`ana:exceptional-average` | 在原全频块 `fullBlock r`、无穷远 cusp 和任意共同相位 `ρ` 上，调用 `levelEnergy`。(U=P_c)，两个级别尺度 (Q=Z/2,Z) 均至少 (1/2)。(X=max(U,Q^2/U))，右端为 `KEM*P*(P+Z)`。原实际级别区间含在这两个完整经典区间中，待用同一真实谱族的正能量作限制。所有级别必须共享同一 `ρ`，不能逐级挑选。完成原截断频率区间的 Fourier 转移已由现有消费者支付。 |

常规正测度采用冻结稿 `ana:regular-norm` 的三项归一化。Maass 实谱质量为 (1/cosh(pi t))，全纯质量在改写 Fourier 系数后为 (1/(2π))，连续谱对每个真实奇异 cusp 用 (dt/π)。Maass 的 (R(n)=sqrt{|n|}ho_{m ABL}(n))，全纯系数含 (sqrt{(k-1)!/(4π)^{k-1}},n^{-(k-1)/2})，连续谱系数含 (n^{it})。既有 `nativeR_eq_geometric`、`nativeR_packet_density` 与 `printedLineTerm_band` 给出连续项在既有 native 与印刷归一化之间的精确转换。它们仍需要通过同一实际直接和测度接到全符号 `hTrace` 与大筛。Pascadi (3.18) 的 (4/pi) 与归档异号系数的 (8) 分属各自测度及 Fourier 归一化，当前证明保留归档系数并将其匹配留在精确逐项迹前提内。

- [Pascadi v3，A/J/H/D 与 Proposition E](https://arxiv.org/html/2404.04239v3)
- [Drappeau，Kuznetsov 和常规大筛](https://arxiv.org/pdf/1504.05549v4)
- [Assing–Blomer–Li，Lemmas 3.1–3.2](https://arxiv.org/pdf/2005.13915v1)
- [Kim–Sarnak Appendix 2](https://doi.org/10.1090/S0894-0347-02-00410-1)

## 未闭合的终端依赖

- `ana:spectral-polynomial` 的直接缺口是同一真实 regular/exceptional 谱族提供上述逐项带符号迹、常规 D/H、两套 ABL、异常 A/J 与谱隙，且确立经典常数乘积的统一预算。当前代码分别保留 `(4*KABL*KN)*KM ≤ Greg*x^(ε/8)` 和 `(6*KEA*KEN)*KEM ≤ Gexc*x^(ε/8)`。已实例化的异常测试前提从缺口移除。
- `ana:returned-polynomial` 现有 `f041ActualBeta_signedPoissonBlock_return_physical` 的输入正是统一包估计，输出为原 `eq25Cost`。其调用还需要把实际谱输入统一给到全部原 Fourier 索引和互素包。
- `eq:current-medium-conclusion` 后段还要在实际独立所有者块上接 `ana:scale-substitution`、`ana:norm-insertion`、`ana:J-reduced`、`ana:ratio-table`，经原 E2 消费者完成全和。已找到原 `f041ActualBeta_rectangular_normInsertion` 与矩形 Cauchy 供应者，当前批次未把 `eq25Cost` 的全块输出接成 Medium 终端。
- 本批新增冻结公式闭合数为 0。唯一当前数学终点为 F041。

验收使用固定 Lean 4.33.0-rc1 与 Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1，记录严格编译、标准公理审计及独立内核回放。
