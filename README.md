# （1+1.75）形式化

**不平衡半素数哥德巴赫表示**

**混合验收范围：** 冻结手稿的 $b=3/4$ 存在性定理、附录 E 的有限筛法反馈算子，以及定理 1.2 的一般计数下界，均已完成内部混合验收。关键数学逻辑由 Lean 核验，有限数值由精确 Python 证书与既有核验记录支持，解析数学输入按原稿及其引用定理核查。不是整份手稿的全 Lean 内核证明，也不是外部同行评审。具体输入边界与档案留存限制见[混合验收说明](docs/hybrid-review.md)。

## 手稿定理

**存在性定理（[定理 1.1](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/introduction.tex#L16-L29)）。** 对每个充分大的偶数 $N$，存在素数 $p,q$，以及等于 1 或为素数的 $r$，使得

$$
N=p+rq,\qquad r\le q^b,\qquad b=\frac34.
$$

该存在性结论另有独立的混合验收装配，其已核查的计数下界为 $D_{3/4}(N)\ge H_N/1000$。

**一般计数定理（[定理 1.2](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/introduction.tex#L70-L87)）。** 对每个固定的 $b\in(1/2,1)$，

$$
\liminf_{N\to\infty,\ N\ \mathrm{even}}\frac{D_b(N)}{H_N}
\ge c-K\log(1/b).
$$

其中 $c=1.96176252$，$K=6.7617368$，$H_N=C_N N/(\log N)^2$；$C_N$ 是手稿定义的奇异级数因子。$D_b(N)$ 计数满足表示条件的不同加法素数 $p$，每个 $p$ 只计一次，包含 $r=1$ 的情形。

此次混合验收核查了原稿两条实际计数界、原始常数及其最终传递。手稿的两个更紧指数 $b=0.74816964$ 与 $b=0.74816865$ 分别对应 $10^{-5}H_N$ 与 $10^{-6}H_N$ 的下界；这些专门数值推论不另行展开形式化。手稿及本次验收不提供有效的起始阈值，也不包含 $b=1/2$ 的情形。

## 论文核心：筛法反馈与计数转移

[附录 E 的反馈公式](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L490-L1103)在同一总筛水平 $Q$ 的非负标记族上，以单步、双步有号筛不等式和 Buchstab 转移递推改进上下筛缺陷。关键有号权不等式、有限递推及其适用条件已按混合标准核验；解析筛输入仍明确列在证明依赖中。

定理 1.2 的计数转移来自精确分解

$$
D_b(N)=D_{1,2}(N)-B_b(N).
$$

其中 $D_{1,2}(N)$ 是陈氏型总计数，$B_b(N)$ 是超出因子比例限制的坏半素数计数。两条真实计数界经相减得到 $c-K\log(1/b)$。原稿常数的上界和下界数值预算分别留有严格正余量 $9.6522\times10^{-8}$ 与 $4.9061\times10^{-9}$。

筛法反馈与计数转移是不同的数学环节。Guo 等人的 [1+1.70 预印本第 2.1 节](https://arxiv.org/html/2612.04463v1#S2.SS1)所称 Chan 的 *feedback formulas* 指向附录 E 的正权标记族有限反馈，用于改进筛界；再用他们自己的上下界和误差预算相减得到结果。

## 核验方式与复查入口

- [Lean 统一复查入口](ImbalancedChen/HybridReview.lean) · [有号筛权：单步](ImbalancedChen/FeedbackOneStep.lean) · [有号筛权：双步](ImbalancedChen/FeedbackSignedBands.lean) · [一般计数定理的 Lean 传递](ImbalancedChen/CurrentMainTheorem.lean)
- [混合验收说明、依赖边界与复查命令](docs/hybrid-review.md) · [原始数值补充材料](https://doi.org/10.5281/zenodo.23755453) · [冻结手稿](https://github.com/UyNewNas/chen-imbalanced-semiprimes/tree/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106)
- [工具链](lean-toolchain) · [依赖锁定](lake-manifest.json)

## 许可证

本仓库未声明统一许可证。第三方依赖的许可见各自上游仓库；手稿与数值材料见各自发布页面。
