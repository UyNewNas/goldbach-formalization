# F048 的原对数和径向坐标密度

以手稿的实际素数标签定义 $t=\log r/\log N$、$y=rq/N$。
对每个 $0<a<b<1$ 和 $0<\eta<c$，实际有限载体由两个素数、
$a<t\le b$ 和 $\eta<y\le c$ 精确给出。其计数除以 $N/\log N$ 后收敛到

$$(c-\eta)\int_a^b \frac{dt}{t(1-t)}.$$

这给出 `eq:current-pair-measure` 在所有固定正矩形上的计数表述。
径向前缀的素数计数使用实际 $\lfloor cN/r\rfloor$。真实 PNT 误差及
$\log c/\log N$ 修正均在整个对数区间上一致有界。两个径向前缀之差保持
严格左端点。原加权素数倒数和定理给出 $1/t$，PNT 因子给出 $1/(1-t)$。
[冻结手稿](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L1124)

在原坏区的严格内部 $p/(1+p)<a<b<1/2$、$c<1$，整个矩形对足够大
$N$ 包含于实际严格有序源。该结论用原 F047 两墙和手稿移动下截断
$2N^{1-\kappa}$，包含关系直接作用于同一有限素数对。
[原坐标边界验收](https://github.com/UyNewNas/goldbach-formalization/commit/1d7a033852b2d198f52edc953af5691a8db13b91)

核验覆盖新模块、三个公开根及固定原生导入环境。独立内核回放通过。
图中分别记录类型和证明值依赖。矩形密度使用固定正径向下端点，
F049 的完整严格有序质量使用已有独立验收。F043 的带符号筛权分布和
`hUpper` 仍开放。本轮新增 S1 变体与数值证书均为 0。
