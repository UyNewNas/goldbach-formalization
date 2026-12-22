# 不平衡半素数的哥德巴赫表示：核心证明核验

本仓库记录 Slava Chan 的[预印本](https://github.com/UyNewNas/chen-imbalanced-semiprimes)在 $b=3/4$ 时的混合验收。对每个充分大的偶数 $N$，存在素数 $p,q$，以及等于 1 或为素数的 $r$，使得 $N=p+rq$ 且 $r\le q^{3/4}$。

## 已核验的结论

按不同的加法素数 $p$ 计数，每个 $p$ 只计一次，并计入 $r=1$ 的表示。令 $H_N=C_N N/(\log N)^2$，其中 $C_N$ 是稿件定义的奇异级数因子。内部独立核查支持以下下界：

$$
D_{3/4}(N)\ge \frac{H_N}{1000}>0
$$

这一结论适用于所有充分大的偶数，不需要 GRH 或额外猜想，不给出有效的起始阈值。原稿的更紧指数和更强计数下界不在此次验收范围内。

## 核验方式与复查入口

关键逻辑模块通过 Lean 编译、内核重放和公理核查；有限数值由精确 Python 证书核验。最终 Lean 声明仍接收四项已核验的有限数值命题，以及九项在源数学层面核查的计数与解析估计。因此，这是一份内部混合验收，不是整份手稿的全 Lean 内核证明，也不是外部同行评审。

- [Lean 装配入口](ImbalancedChen/S1.lean) · [最终定理声明](ImbalancedChen/S1LiteralThreeQuartersTerminal.lean) · [构建与复查说明](https://github.com/UyNewNas/goldbach-formalization/blob/7e86b1128ae80f33ad9facceef0635c1aab91289/docs/S1-HYBRID.md)
- [混合验收报告和精确数值证书](https://github.com/UyNewNas/goldbach-formalization/blob/eaeb5af2166b84d116e5a3625eb383d0c8d05ed6/verification/p1a-line-a-20261130/evidence/S1MinimumNecessaryLeanCandidates20261222/S1-HYBRID-SIGNOFF-20261222.md) · [独立源数学核查](https://github.com/UyNewNas/goldbach-formalization/blob/3d1938e414147b863caf7714ab068d3505cbf064/verification/p1a-line-a-20261130/evidence/S1TerminalUnpairedThreeQuarters20261222/INDEPENDENT_SIGNOFF.md)
- [工具链](lean-toolchain) · [依赖锁定](lake-manifest.json) · [历史施工与回执](https://github.com/UyNewNas/goldbach-formalization/tree/archive/pre-s1-review-cleanup-20261222)

## 许可证

本仓库未声明统一许可证。第三方依赖的许可见各自上游仓库；手稿与数值材料见各自发布页面。
