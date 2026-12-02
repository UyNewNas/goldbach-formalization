# F046 和 F047 的原参数与有序坏区坐标

固定手稿源为英文 `argument.tex` 第 1124–1150 行。这里的
`β = b/(1+b)` 是手稿符号，对应旧质量模块中的
`realHalfProductMassAlpha`。

F046 复用 `halfProduct_rpow_lt_left` 和
`prime_halfProduct_rpow_lt_factors`，在本次核验中以实际 (T=rq)
实例化，得 (r>(rq)^\beta)，并保留 (r\le q) 对两因子的同一粗糙下界。
实际 `realHalfProductSource_prime_divisor_rough` 用该下界接到上筛互素门。
[冻结手稿正文](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L1124)

F047 在原 `realHalfProductPairs b N T` 的严格 (rq<N) 部分证明
原坐标 (t=\log r/\log N) 和 (y=rq/N) 的精确双向对应。原排序墙为
(t\le 1/2+\log y/(2\log N))，原坏性墙为
(t>\beta+b\log y/((1+b)\log N))。两个墙分别保持闭与严格。
对每个固定正 \(\eta\) 和 \(\epsilon\)，在 \(\eta\le y<1\) 上，
足够大的 \(N\) 对所有原素数及下截断 \(T\) 一致，实际区域包含
\(\beta<t<1/2-\epsilon\) 并包含于 \(\beta-\epsilon<t<1/2\)。
原 (rq\ge T) 保留，因此下截断可以随 (N) 变化。

新增几何模块已在固定 Lean/Mathlib 导入环境编译并独立回放。
六个审计根只依赖 `propext`、`Classical.choice`、`Quot.sound`。
原几何和源字典使用固定 B5/B4 对象，并记录源码和对象摘要。
F048 的通用二维素数密度仍开放。F049 的严格总质量继续复用既有验收。
本轮验收两个冻结公式，其中 F046 使用已有证明。新增 S1 变体及数值证书均为 0。
