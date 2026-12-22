# （1+1.75）不平衡半素数哥德巴赫表示形式化

**形式化范围：只验收 $b=3/4$ 时的核心证明与表示数下界 $D_{3/4}(N)\ge H_N/1000$。** 关键逻辑由 Lean 核验，有限数值由精确 Python 证书核验，解析输入按源证明核查。原稿的两个更紧指数及更强计数下界不在此次验收范围内。这不是整份手稿的全 Lean 内核证明，也不是外部同行评审。

## 主定理

对每个充分大的偶数 $N$，存在素数 $p,q$，以及 $r=1$ 或 $r$ 为素数，使得

$$
N=p+rq,\qquad r\le q^b.
$$

本仓库验收 $b=3/4$。特别地，[2026 年 11 月 6 日冻结稿](https://github.com/UyNewNas/chen-imbalanced-semiprimes/tree/a988cba584d803ae2856a0de50efb582f4f3dd6a/paper/release-20261106)还将指数依次改进到 $b=0.74816964$ 和 $b=0.74816865$；这两档是原稿结论，不是本仓库的验收结论。

$D_b(N)$ 按合格表示中不同的加法素数 $p$ 计数，每个 $p$ 只计一次，计入 $r=1$ 的表示。令 $H_N=C_N N/(\log N)^2$，其中 $C_N$ 为稿件的奇异级数因子。独立内部核查支持 $D_{3/4}(N)\ge H_N/1000>0$，适用于所有充分大的偶数，不使用 GRH，也不给出有效的起始阈值。

## 论文核心：筛界的正反馈公式

论文的核心机制是让筛法上、下界的改进互相反馈。对同一正权标记族，$H(s)$ 是从传统上界扣掉的改进量，$h(s)$ 是在传统下界上加的改进量。Buchstab 分解将上一轮已经验证的改进传到下一轮：

$$
H_{\mathrm{new}}(s)=\int_{\max(2,s-1)}^{5}\frac{h(w)}{w}\,dw .
$$

$$
h_{\mathrm{new}}(s)=\int_{s-1}^{5}\frac{H(w)}{w}\,dw,\qquad s\ge 2 .
$$

双步筛还有一项正反馈：把父区间上的点值，以及单素因子、双素因子子区间的改进，加回已有下界。其形式为

$$
\begin{aligned}
\Delta_{\mathrm{fb}}
=\frac15\Bigg[
&4H(s_0)+H(\phi_1)\\
&+\sum_{\mathcal D_1}\int\frac{h(\rho)}{u(1-u)}\,du\\
&+\sum_{\mathcal D_2}\iint\frac{H(\rho)}{uv(1-u-v)}\,du\,dv
\Bigg].
\end{aligned}
$$

这里 $\mathcal D_1,\mathcal D_2$ 是稿件规定的单素因子和双素因子区域，$\rho$ 是相应子问题的筛参数。只在稿件给出的可用区域内计入反馈。每代统一读取上一代，并取保留旧界和各适用新界的最大改进；证明只需有限次迭代，不假定收敛到不动点。参见[冻结稿的反馈公式与递推](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L645-L722)及[双步筛的具体区域](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L584-L630)。

## 核验方式与复查入口

关键逻辑模块通过 Lean 编译、内核重放和公理核查；有限数值由精确 Python 证书核验。最终 Lean 声明仍接收四项已核验的有限数值命题，以及九项在源数学层面核查的计数与解析估计。因此，这是一份内部混合验收，不是整份手稿的全 Lean 内核证明，也不是外部同行评审。

- [Lean 装配入口](ImbalancedChen/S1.lean) · [最终定理声明](ImbalancedChen/S1LiteralThreeQuartersTerminal.lean) · [构建与复查说明](https://github.com/UyNewNas/goldbach-formalization/blob/7e86b1128ae80f33ad9facceef0635c1aab91289/docs/S1-HYBRID.md)
- [混合验收报告和精确数值证书](https://github.com/UyNewNas/goldbach-formalization/blob/eaeb5af2166b84d116e5a3625eb383d0c8d05ed6/verification/p1a-line-a-20261130/evidence/S1MinimumNecessaryLeanCandidates20261222/S1-HYBRID-SIGNOFF-20261222.md) · [独立源数学核查](https://github.com/UyNewNas/goldbach-formalization/blob/3d1938e414147b863caf7714ab068d3505cbf064/verification/p1a-line-a-20261130/evidence/S1TerminalUnpairedThreeQuarters20261222/INDEPENDENT_SIGNOFF.md)
- [工具链](lean-toolchain) · [依赖锁定](lake-manifest.json) · [历史施工与回执](https://github.com/UyNewNas/goldbach-formalization/tree/archive/pre-s1-review-cleanup-20261222)

## 许可证

本仓库未声明统一许可证。第三方依赖的许可见各自上游仓库；手稿与数值材料见各自发布页面。
