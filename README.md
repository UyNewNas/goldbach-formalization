# （1+1.75）形式化

**不平衡半素数哥德巴赫表示**

**形式化范围：只验收 $b=3/4$ 时的核心证明与表示数下界 $D_{3/4}(N)\ge H_N/1000$。** 关键逻辑由 Lean 核验，有限数值由精确 Python 证书核验，解析输入按源证明核查。原稿的两个更紧指数及更强计数下界不在此次验收范围内。这不是整份手稿的全 Lean 内核证明，也不是外部同行评审。

## 手稿定理

**存在性定理（[定理 1.1](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/introduction.tex#L16-L29)）。** 对每个充分大的偶数 $N$，存在素数 $p,q$，以及等于 1 或为素数的 $r$，使得

$$
N=p+rq,\qquad r\le q^b,\qquad b=\frac34.
$$

**一般计数定理（[定理 1.2](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/introduction.tex#L70-L87)）。** 对每个固定的 $b\in(1/2,1)$，手稿给出

$$
\liminf_{N\to\infty,\ N\ \mathrm{even}}\frac{D_b(N)}{H_N}
\ge c-K\log(1/b).
$$

其中 $c=1.96176252$，$K=6.7617368$，$H_N=C_N N/(\log N)^2$；$C_N$ 是手稿定义的奇异级数因子。$D_b(N)$ 计数满足表示条件的不同加法素数 $p$，每个 $p$ 只计一次，包含 $r=1$ 的情形。

[手稿的推论](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/introduction.tex#L89-L118)在 $b=3/4$ 时给出 $D_{3/4}(N)\ge 0.0165H_N$，并在 $b=0.74816964$ 与 $b=0.74816865$ 时分别给出 $10^{-5}H_N$ 与 $10^{-6}H_N$ 的下界。本仓库的混合验收只覆盖 $b=3/4$ 时的下界 $D_{3/4}(N)\ge H_N/1000$，足以推出定理 1.1 的存在性结论，但不认证定理 1.2 的一般计数下界或上述更强计数推论。手稿与本次验收均不提供有效的起始阈值。

## 论文核心：定理 1.2 的计数转移公式

一般计数下界的核心是

$$
c-K\log(1/b).
$$

它把两条估计连在一起：$c$ 来自陈氏型总计数 $D_{1,2}(N)$ 的下界，$K\log(1/b)$ 来自超出因子比例限制的坏半素数计数 $B_b(N)$ 的上界。由精确分解

$$
D_b(N)=D_{1,2}(N)-B_b(N)
$$

得到定理 1.2：总量下界减去坏层上界。因子阈值 $b$ 越小，被剔除的坏层越大；改进任一估计都能通过同一公式传递到新的可达指数。

计数转移与证明中的筛界反馈是两层不同的公式。Guo 等人的 [1+1.70 预印本第 2.1 节](https://arxiv.org/html/2612.04463v1#S2.SS1)把 Chan 的 *feedback formulas* 明确指向手稿附录 E 的正权标记族有限反馈，用于改进筛界；再用他们自己的上下界和误差预算相减得到结果。

[冻结稿的定理 1.2](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/introduction.tex#L70-L87) · [坏层估计与最终相减](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L1117-L1185)

## 核验方式与复查入口

关键逻辑模块通过 Lean 编译、内核重放和公理核查；有限数值由精确 Python 证书核验。最终 Lean 声明仍接收四项已核验的有限数值命题，以及九项在源数学层面核查的计数与解析估计。因此，这是一份内部混合验收，不是整份手稿的全 Lean 内核证明，也不是外部同行评审。

- [Lean 装配入口](ImbalancedChen/S1.lean) · [最终定理声明](ImbalancedChen/S1LiteralThreeQuartersTerminal.lean) · [构建与复查说明](https://github.com/UyNewNas/goldbach-formalization/blob/7e86b1128ae80f33ad9facceef0635c1aab91289/docs/S1-HYBRID.md)
- [混合验收报告和精确数值证书](https://github.com/UyNewNas/goldbach-formalization/blob/eaeb5af2166b84d116e5a3625eb383d0c8d05ed6/verification/p1a-line-a-20261130/evidence/S1MinimumNecessaryLeanCandidates20261222/S1-HYBRID-SIGNOFF-20261222.md) · [独立源数学核查](https://github.com/UyNewNas/goldbach-formalization/blob/3d1938e414147b863caf7714ab068d3505cbf064/verification/p1a-line-a-20261130/evidence/S1TerminalUnpairedThreeQuarters20261222/INDEPENDENT_SIGNOFF.md)
- [工具链](lean-toolchain) · [依赖锁定](lake-manifest.json) · [历史施工与回执](https://github.com/UyNewNas/goldbach-formalization/tree/archive/pre-s1-review-cleanup-20261222)

## 许可证

本仓库未声明统一许可证。第三方依赖的许可见各自上游仓库；手稿与数值材料见各自发布页面。
