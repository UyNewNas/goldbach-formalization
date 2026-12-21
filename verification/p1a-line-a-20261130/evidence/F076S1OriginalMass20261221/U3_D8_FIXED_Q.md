# F076–F079：实际 U3 经典尾的固定 Q 与原 D8 薄带
2026-12-21。仅数学、源码与归档验收核对。不复查 Y6，不编译、不重放数值或派队列。**局部数学签收：真实 U3 经典 seed 父族归一化、一个原 D8 moving cutoff 的正薄带价。F076/F078/F079 整式和 S1 下界不升格。**

## 真固定族与同原归一化

原 [Y3 单标记定义 L419–430](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L419-L430)、[U3 的经典尾及 seed cutoff L1033–1041](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L1033-L1041)、[原 classical <half 牌照 L516–531](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L516-L531) 和[原 classical W2 seed L893–920](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L893-L920)共同指定本族，不造虚拟点阵。数值附录的 [经典尾极限 L591–605](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex#L589-L605) 才取 $L_3(t)=1/2-t$，不能倒用该端点作物理 BV 模数。

先固定 $0<\delta<1/1000$，$\lambda=1/2-\delta$，$Q=N^\lambda$，$a=a_{\rm s}=417/5000$，$S=11/5$。保留 Y3 原单槽标签 $B=p_t$，$p_t$ 真素数、$p_t\nmid N$、严格 $p_t<N^{1/3}$，记 $t=\log_Np_t$。在实际经典尾 $t>57/224$ 上取原 seed 可用域 $s(t)=\max(2,L(t)/a)\le S$，$L(t)=\lambda-t$。于是精确选域为 $\lambda-Sa\le t<1/3$（左端 $>57/224$），不是事后根据素数差值挑点。每槽一个原标签，$\sigma=1$，同一个 Q；$L\ge497/3000$，$L/S\le \min(a,L/2)$，$\alpha=(1-t)/L\ge2$，完全物理 below-half。这是原 [CurrentChenMeanLedger L379–383](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/ImbalancedChen/CurrentChenMeanLedger.lean#L379-L383) 的同一个 Y3 入口，保留其真实正算术行，非改写 Y3 总域。

原 [F076 质量补证](https://github.com/UyNewNas/goldbach-formalization/blob/28d449ecab94a7b8304f27fd7d9874abdf37dce8/verification/p1a-line-a-20261130/evidence/F076S1OriginalMass20261221/AUDIT.md) 在本族的 `normalized_theta_limit` 前提可在数学上解除：取 `labels = {p_t}` 原固定域筛选，`S N p = {p}`，`sigma N p = 1`。秩、素性、下限、残长门皆如上。固定正指数一维区间 Mertens 和有界连续函数 $1/(\lambda-t)$ 的一次固定分割给真正原 reciprocal mass 极限；排除 $p_t\mid N$ 的总谐和量 $O(N^{-57/224})$，端点更改每端至多一素数，$1/(p-2)$ 替 $1/p$ 同阶。故

$
\frac{\Theta_{Q,\mathrm{U3,seed}}}{H_N}\longrightarrow
    4\int_{\lambda-Sa}^{1/3}\frac{dt}{t(\lambda-t)}>0.
$

R43 `normalized_theta_limit` 是旧 strict 条件模块（不是独立内核新回执）；这里实证的是它对一个冻结真族的质量前提，不是 F076 所有消费者。不先令 $\delta\downarrow0$，不变原 $\rho$ 信号。

## 原 D8 真实差量的正上界

同父族取[原 D8 运动参数 L598–605](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L598-L621)以及 L877–882 的原 seed 参数。设 $u\in(a_0,a_1),v\in(a_1,a_2)$，$a_0=50/227,a_1=100/353,a_2=10/29$；根据原顺序实际追加 $p_v,p_u$（指数 $Lv,Lu$），$B'=B p_vp_u$，$L'=L(1-u-v)>0$。F077 同 Q；子参数 $s'=(1-u-v)/u$ 给**真实**弱截点 $L'/s'=Lu=c$，是较小新标记 $p_u$，不是换成同阶代理。原 [F079 weighted_cutoff_split L49–83](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/ImbalancedChen/F079V4WeakCutoff.lean#L49-L83) 给精确半开差：修到 $N^{c-\varepsilon}$ 后，一条有差真实行的剩余商有真因子 $\ell\in[N^{c-\varepsilon},N^c)$。保持 D8 的真实标签和非负基权，对见证取并或取最小一枚，均不漏行；同一行多个见证不会导致下估。

令 $M=Bp_vp_u\ell$，剩余 $k=(N-P)/M$，$P$ 是 Y3 的实际加法素数载体成员。因为带上端严格小于 $p_u$ 且 $t>Lv$，四标记严格降序 $p_t>p_v>p_u>\ell$，单一 D8 标签由 M 唯一恢复。同一 D8 其 $v+2u<1$，故

$
M<N^{t+L(v+2u)}<N^\lambda
$

（首个严格也可来自带的开上端）。每个 M 至多一个 $k=1$，全部商 1 可用 $O(N^\lambda)=o(H_N)$ 支付，不假定空。原加法载体 $P\nmid N$；真标记或 $\ell$ 均除 $N-P$，若也除 N 则等于 P，矛盾；因此 p|N 不是偷偷丢掉的特殊层。

**已有内核供应、这次数学实例。** [原两条件 sieve receipt](https://github.com/UyNewNas/goldbach-formalization/blob/784b1b791262033a9b0ad9a2805f11c5e54acea7/docs/dev/20261202-s1-c-budget/f084-singleton-two-form-selberg-receipt.json) 与 [`singletonSiftedPrimeCount_le_jointEuler` L120–156](https://github.com/UyNewNas/goldbach-formalization/blob/784b1b791262033a9b0ad9a2805f11c5e54acea7/ImbalancedChen/P2EnhancedSingletonTwoFormNormalizer.lean#L120-L156) 匹配，实际复哈 1738e129fc28c1750411c3291c528b68ab166eac01c3a31fe38d02f409e75455，历史 strict+independent kernel，olean e6ea31ed7ec9fff889da8a63a90b356b048a9f1c77fed93db01ff5b6b6c8153f。[实际 interval/quotient 等式 L489–496](https://github.com/UyNewNas/goldbach-formalization/blob/784b1b791262033a9b0ad9a2805f11c5e54acea7/ImbalancedChen/P2EnhancedSingletonBoundaryCount.lean#L489-L496) 是两条件：$N-Mk$ 真素数、k 避开实际辅助小素数。许可证来自有限定理的任意正 M、偶 N、独立辅助阈值和准确 log moment；不是把 F084 的原 signed $\rho$ 移给 U3，也不需要 F045 或假设固定前缀素数相消。这里仅对原真实非负误差行作上估。

令 $c_0=(497/3000)a_0>0$，先固定 $0<\varepsilon<c_0/4$。取 $z=\lfloor N^{1/4096}\rfloor,D=\lfloor N^{1/64}\rfloor$，辅助掩码为 $\mathcal P=\{r<z:r\text{ prime},r\nmid N\}$。所有四标记都大于 z（$c-\varepsilon\ge3c_0/4>1/4096$），故 $\mathcal P$ 和 M 自动互素，实际弱粗度蕴含 k 避开 $\mathcal P$。原定理的联合密度 $\nu(r)\le2/r$，素数定理分部求和给 $2\sum_{r<z}\nu(r)\log r\le(4+o(1))\log z<\log D$。两个 Euler 乘积总价 $\ll C_N/(\log N)^2$：第一项 Mertens，第二项去 $r\mid N$ 用 $\prod_{r\mid N,r>2}(r-1)/(r-2)$ 并入原 $C_N$，2 不在第二集合，第一集合保留。于是每个真实 M 价 $O(H_N/M)+O(N^{1/8})$（小 P 已在定理的 $+z$ 内），总离散误差 $O(N^{\lambda+1/8})=o(H_N)$，不借逐模 GRH。C_N ≥固定正数。

真正简约的聚合是对每个固定外部有序三元标记取**本行** $c=Lu$ 的半开带：$c\in[c_0,c_1]$，一次选 $c_0/2+j\varepsilon$ 的有限固定网格覆盖全部可能带，每带包含于宽 $\le3\varepsilon$ 的有限 hull，上下 N 指数端点恰以实际不等式计算，改变端点每端代价 $O(N^{-c_0/2})$。各 hull 各用 Mertens 后统一取最大阈值，得到均匀 $\sum_{N^{c-\varepsilon}\le\ell<N^c}1/\ell\ll\varepsilon+o_{\varepsilon}(1)$；不给随 N 变化网格的假趋同。再乘三个外槽有界固定正指数谐和和，

$
\limsup_{N\to\infty,\,2\mid N}
 \frac{\mathrm{D8ThinBand}_{\mathrm{U3,seed}}(N,\varepsilon)}{H_N}
 \ll\varepsilon .
$

原正标签 $\sigma=1$、D8 的物理小标记/符号、共同 $\lambda$ 以及 H_N 都未改；绝对误差账可取 $N\to\infty$ 再 $\varepsilon\downarrow0$。这补的是 F079 正薄带代价的一支，不自动给原所有 D8 action、增强族、负边或 plateau。对单个 D8 上估有时可先用单调包含，这个双值差账不替代原主计数。

**保持的 first missing count.** [F078 实际调用结构](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/ImbalancedChen/F078V4WeakSeed.lean#L59-L80) 仍须对同一个 U3 固定族实例化有 21 项的 `ordinaryBase : Weak actualJ2omega`，尤其三项负 singleton 的真实绝对-error 下界以及其它 D5–D7/13 个 switch 项、原 W2 权重；之后才有旧代 weak→新代的四步。没有具体证明消费这些项的 native 记录，不能表示 F078 或 F079 全闭。已验资材复用用于本地数学证明，没有新 Lean adapter / build；冻结关闭 0，数值覆盖 0。