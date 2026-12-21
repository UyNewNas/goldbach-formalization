# F076 独立核证：原正标记质量、真实重复行和 S1 消费边界
2026-12-21。**数学局部结论已证；冻结 F076 工程签收仍 OPEN。** 只读原 V4 和历史记录，未使用新编译、数值重放或队列。

## 冻结对象与已有可复用范围

独立读取 V4 ZIP 1,570,490 B，SHA256 ca1f5bb0a6d0a08cad628eb6f9412048c9af8a740957db5f88ba97b4b5040f46，blueprint.json ba8d53af1655a7066f77f851622c52b3fefacfd76800371057104ea30fc8003f。F076 根→.1（预定几何、每父族共同总 $Q=N^\lambda$、移动残长 $L(B)$）、.2（质量与有实际固定极限）；.2 需要 .mass.domain、F002/F003/F025。原文 [锁 L270](https://github.com/UyNewNas/goldbach-formalization/blob/3d34cbc3cd9982c6664e3666f6edf6299f45a458/docs/FORMULA_LOCK_1106.md#L270)；[筛附录 L494–531](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L494-L531)；[原归一化、子状态 L635–660](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L635-L660)。实用消费边为 F077.1 同 Q，F079.raw 原普通均值，F081.5.rev3 同质量换算、F082.4 绝对误差，和 C/S1 实际普通计数的 F084.mass、F085.gates、F086.license；不重开其余公式。原稿允许质量为零；不除以 Θ。$\alpha\ge2$ 等价于 $S=\log_N B\ge2\lambda-1$。经典 $\lambda<1/2$ 时自动；增强只凭 $1/2<\lambda<153/256$ 不够，实际物理/平方门及 ceiling 必须留在 caller。子态仍为同一 Q 和原保留分支。

[历史 R43](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/docs/verification/20261213-f076-f082-v4/ROUND43.md#L5-L15) 的 CommonLevel task ad6df149ccb943ca851588374ef5a680 exit 0；[normalized_theta_limit](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/ImbalancedChen/F076V4NormalizedLimit.lean#L60-L83) task 5e266a77947a4419aa3648d9832b6964 exit 0，源码实际复哈 8432d6600cefe14c991b876d7b04be57ad6b0fa8faf21b0761a45911e2d1a5e7 与收据一致，object 档案 643004273a24242adcda91e106945caf2ccb80868ad55b65f9493b84b67db116；严格局部、有条件，未声称独立 kernel。R39、R41、R45、R48 的 EulerBinding、RepeatedSlots、CollisionCorrection、RectangleMass 源也分别复哈吻合。R45 单独支付 collision product；它不是重复槽的实际计数。 [R55 历史严格网格](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/docs/verification/20261213-f076-f082-v4/ROUND55.md#L30-L44) 报 22 依赖、三个关键声明标准公理，仍未绑定真实标签和最终 m。当前本机孤立 IntegralGap 文件不当作 accepted 供应。无需编写新版 normalization wrapper 或重放原网格。

## 一条实证推导：重复槽在原权下的绝对支付

固定任一真实预定父族。用有限几何标签类型的**带标签并集**保留每个原重数；每型 rank r 有固定上界，每个有序元组的标签重数/权固定有界。原合法域、$\sigma\ge0$ 与固定正下限 $a,\ell$ 使 $p_i\ge N^a$、$L=\lambda-\sum_i\log_Np_i\ge\ell$。原增强路径的正下限见 [系数附录 L88–99](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex#L88-L99)：$L_{\min}=\ell_0 101^{-440}$、追加指数不低于 $L_{\min}/6$；针对此固定合法初始族与有限后代取 $a>0$（取所有初始正下限与该量的最小值之下）。此后 $N>2^{1/a}$ 时 $p=2$ 根本不在标记正指数域；这不处理任何允许小素数成为标记的改写策略。令 $B=\prod_i p_i=\prod_{p^e\parallel B}p^e$，保留重复次数。由原奇素数局部因子、Euler φ 的素数幂式（已有源码 R39 等仅写 distinct set 情形）：

$
\frac{C_{BN}}{C_N\varphi(B)}
=\prod_{p^e\parallel B}\frac{p^{1-e}}{d_N(p)},\quad
d_N(p)=\begin{cases}p-2,&p\nmid N,\\p-1,&p\mid N.\end{cases}
$

确切理由：新 $p$ 给 $(p-1)/(p-2)$，已有 $p\mid N$ 给因子 1，两者一律除以 $p^{e-1}(p-1)$。因此正的原项至多 $3^r\prod_i p_i^{-1}$，没有把有序列表改成 Finset 后误改 B。原归一化每项恰为 $4(\mathrm{li}(N)\log N/N)(\sigma/L)$ 乘上述局部积。首因子有界趋 4，核以 $\sup\sigma/\ell$ 控制；若为计算全矩形临时扩展量，只延拓有界核（例如截 $L$ 于 $\ell$），不改变合法域。

取公共固定 $M$ 上界所有槽的普通倒数和（固定 $[a,A]$ 上的 Mertens）。对每个标签及每对槽 $i<j$，真实重复价至多常数乘 $M^{r-2}\sum_{p\ge N^a}p^{-2}=O(N^{-a})$；对每个槽 $i$，$p_i\mid N$ 的价至多常数乘 $M^{r-1}\lfloor1/a\rfloor N^{-a}$，因为不同此类素数乘积至多 N。rank 0 无异常，rank 1 无重复对。对剩余互异且避 N 的有序行逐因子作 telescoping：$0\le(p-2)^{-1}-p^{-1}\le6p^{-2}$，其它因子以 $3/p$ 控，故同样 $O(N^{-a})$。只按固定标签类型或确证独立于 N 的多重度取和，不按增长的 B 个数乘误差。三项在 $\Theta/H_N$ 单位内总 $O(N^{-a})$，**无额外 log**；不能移作实际素数筛计数误差。[历史 R06 L6–11](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/docs/verification/20261213-f076-f082-v4/ROUND06.md#L6-L11) 已有 harmonic proxy 的论证，但特意未付原异常权；上述带 $p$-进重数的局部式与原权支配补的正是此口。

固定正指数区间的素数倒数测度趋 $dt/t$；固定矩形对有序槽乘积成立，真仿射墙通过选非零坐标得条带极限质量 $O(\eta)$（其它槽在固定紧集，密度有界）。在真墙附近花绝对误差，其余将有界分片连续核作上下矩形夹逼，精度和网格先固定再取 N 极限；恒零墙按原符号解释。故在每个原合法固定父族，对真实原权确有

$
\frac{\Theta_Q}{H_N}\longrightarrow
 4\sum_{\mathrm{type}}\int_{D_{\mathrm{type}}}
 \frac{\sigma_{\mathrm{type}}(t)}{\lambda-\sum_i t_i}
 \prod_i\frac{dt_i}{t_i}.
$

真实空族得零，零极限也只用绝对误差。综上已得数学语义上的正标记质量界与极限，在下一步只需给实际调用的标签索引/原分片同对象绑定，不需要新的大算例。冻结要求每个父族自己的 $\lambda$、同支撑同原权，有限族阈值取最大。在**同一固定**域、同 $\sigma$、一族 $\lambda$ 都满足同一 $L\ge\ell$ 时，可额外由 $\|\sigma\|_\infty\ell^{-2}$ Lipschitz、有限参数网和有界总质量获得 uniform $\lambda$；这不授权 N-依赖变域、变 mask 或变 $\rho_N(q)$。$\rho_N$ 是相关算术计数供应者的模数权，不是本式的正标签 $\sigma$。

## 弱截点/种子/反馈/固定点范围

[历史 F078 14/14](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/docs/verification/20261213-f076-f082-v4/F078-HISTORICAL-SUPPLIER-RECOVERY.json) 证明历史几何/积分对象严格与独立 kernel，通过当前源哈希比对；它明说不是当前对象恢复、也不发实际同标记计数牌照。 [R55 L46–64](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/docs/verification/20261213-f076-f082-v4/ROUND55.md#L46-L64) 的 F082 只能按旧 trace 检查点签收；F079 weak 仍缺 actual thin-band 与 unit quotient，F078 仍缺旧代同族 weak theorem，W1/W2 原 70/36 真实动作同族、固定点 plateau 和分析反馈继续独立未证。不能用已有有限迹线或此次质量推导补掉这些边。

本轮撤下的数学小缺口：同权有重数归一化异常项，无额外解析/数值输入。剩余冻结验收：实际 S1 选定原标签/分片与该质量证明、历史 Lean consumer 绑定；没有匹配整个真实策略的最终 build/kernel 归档，**新关闭公式 0、开编译 0、新有限覆盖 0**。