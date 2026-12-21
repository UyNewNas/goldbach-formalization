# F078：原 U3 经典 fixed-Q 族的三个负单项
2026-12-21。续 U3 固定族/D8 局部数学签收。**这次三条实际下界在经典数学层面闭合，未做新 Lean 或编译，F078 的 21 项 ordinaryBase 及整式仍 OPEN。** 无数值网格重放；唯一 Python 有限工作是复哈历史源码、核几个有理端点。

## 固定实际计数与符号

固定前轮真实 U3 classical seed 族：$0<\delta<10^{-3}$、$\lambda=1/2-\delta$、$Q=N^\lambda$、$S=11/5$、$a=417/5000$，标签为真正的 $B=p_t$、$p_t\nmid N$、$\lambda-Sa\le t=\log_N p_t<1/3$，$\sigma(B)=1$，$L=\lambda-t$。不把物理 $Q$ 设成附录极限的 $N^{1/2}$。原[21 项 L633–686](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L633-L686) 的三个负单项确切是 **$\Gamma_2,\Gamma_3,\Gamma_4$，不是 D5/D6/D7（它们是双标记区域）**。设置 $s_0=227/50, a_0=50/227$, 各 $c\in\{b=5/11,a_2=10/29,a_3=25/61\}$。实际原标签 $q$ 为真素数 $R^{a_0}\le q<R^c$、$R=Q/B$，写 $u=\log_N(q)/L$，实际余商为 $(N-P)/(Bq)$，$P$ 保持同一个真实加法素数载体，余商筛至原 $z=N^{La_0}$。负项不能凭上一轮 D8 正上界支付；重叠的三个区间按原三个负项各算一次。

本轮证明，对每个上述原 c，同一 $Q,B,\sigma$，有
$$
\Gamma_c\ge \Theta_Q\int_{a_0}^{c}\frac{\log(s_0(1-u)-1)}{u(1-u)}\,du-o(H_N).
$$
对应原[负单项基底 L746–756](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L746-L756)，和原[经典牌照 L893–920](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L893-L920)。全部误差在 H_N 绝对单位；不除总质量。

## 真实同余下界：统一残层且不超 Q

每个 $B,q$ 用原 classical 立方 Rosser 下权，筛素数 $\ell<z,\ell\nmid N$（对于真 $P\nmid N$，省略 $\ell\mid N$ 不改变 rough 条件），取
$$
D_{Bq}=\lfloor Q/(Bq)\rfloor,\qquad
s=s_0(1-u),\quad s_* =\log D_{Bq}/\log z.
$$
设 $\gamma_0=497/13620>0$；$La_0\ge\gamma_0$, 原 $s\in[681/275,177/50]$，$L(1-u)$ 也有公共正下限。故 $s_*=s+O(N^{-\beta_0}/\log N)$，最终整个矩形 $s_*\in[12/5,18/5]\subset(2,4)$。这是合法使用历史实际 `ceil` 下权的小技巧：把整数 $D_{Bq}$ 本身作为 level，输入 $N^{(La_0)s_*}=D_{Bq}$，得到 $\lceil D_{Bq}\rceil=D_{Bq}$，没有先抬 level 到 $Q+Bq$。筛截止 $z$ 仍原值，不通过 trim 改谱。

对每个非零下权项 $d$，完整真实模数 $r=Bqd\le Q$，剩余 q/d/B 的排序为所有 $d$ 素因子 $<z\le q<B$，且 $q<B$ 由 $Lu\le L/S\le a<t$。所以 $r$ 的最大与次大素因子唯一恢复 B、q，剩余部分恢复 d；每个 c 内三元到 r 注入（d=1 亦然），不按 $\tau(r)$ 付 BV。当 $P\nmid N$ 时真实除 $N-P$ 的标记也不除 N；筛 d 同样避 N。于是使用下权点态与相同固定剩余类 $N\bmod r$，先以 $\operatorname{li}(N)/\varphi(r)$ 抽中心，再用下面原 below-half BV 对真实完整模数池求和，误差 $o(H_N)$。每项权绝对值 $\le1$；三项重叠最多三倍而不删。$P=N$ 对大偶数不可能是素数；排除 $P\mid N$ 的总差可用 $O(Q\log N)$，由注入后每模数最多 $O(\log N)$ 个中心素因子。$Q\le\sqrt{N}/\log^A N$ 最终对每个固定 A 成立。

原 21 项还排除了平方残行；不能用全 raw 下界而漏付这一步。原 rough 余商和 $B,q$ 使 $n=N-P$ 每枚出现的素因子均 $\ge N^{\gamma_0}$。平方坏 n 至多 $N\sum_{p\ge N^{\gamma_0}}p^{-2}=O(N^{1-\gamma_0})$；一个 n 有至多 $1/\gamma_0$ 枚此大小的不同素因子，故所有旧标签的平方损失仍 $O(N^{1-\gamma_0})=o(H_N)$。原 prefix $B,q$ 本来互异；原粗指标允许商 1，仍保留（或最多 $O(Q)$ 单付），没有把它假定为空。

## 同原主项/积分

在真实 $z,q$ 上，$V_N(z)=V_{NBq}(z)$（两枚大标记皆不在小素数域），且 $V_N(z)=(2e^{-\gamma_E}+o(1))C_{NBq}/(La_0\log N)$ 一致。原 [literal density 与 Euler ratio L220–263](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L220-L263) 给同目标纯 Euler 控制；可先用 N 的比值再以 $C_{NBq}/C_N=1+O(N^{-\gamma_0})$ 转换，绝不把算术中心换成 NBq。真正下 Rosser 的统一矩形供应给 $f(s_*)-o(1)$，以连续性换 $f(s)$。令 $m_B=4\operatorname{li}(N)C_{NB}/[\varphi(B)L\log N]$。准确局部因子 $C_{NBq}/\varphi(Bq)=C_{NB}/[\varphi(B)(q-2)]$，故同一行下主项是 $m_B(q-2)^{-1}A_-(s)/(1-u)$，$A_-(s)=\log(s-1)$ 在该第一段。与原根归一化 $\Theta_Q=\sum_Bm_B$ 一致。对固定坐标 $(t,y=\log_N q)$，实际支撑 $a_0(\lambda-t)\le y<c(\lambda-t)$ 是预先固定仿射两条墙。正坐标矩形 Mertens、固定墙绝对支付与 $dy/y=du/u$ 给上述积分；$q-2$ 的替换成本以及分割误差按旧 F076 同办法付。整个平均使用同一个 $\sigma=1$、同一 Q 和同一实际模数系数；没有把 q 素性移入 BV 误差或把绝对 `rho` 换进主项。

## 可复用证据与边界

- [CurrentChenRosserLowerRectangle L31–40](https://github.com/UyNewNas/goldbach-formalization/blob/af1d1a1e35123e1d9c4f7cf2cd32096741d54edf/ImbalancedChen/CurrentChenRosserLowerRectangle.lean#L31-L40) 确为一个 N 阈值对所有 cutoff exponent ≥正下限及 s 在固定紧区的本物理下权。`eb4ea0ffc40f2e387793bd9254921397248fc6b16a2c778b98d861405a7042fd` 已用当前源复哈与 [严格记录](https://github.com/UyNewNas/goldbach-formalization/blob/af1d1a1e35123e1d9c4f7cf2cd32096741d54edf/verification/proof-continuation/2026-10-15/compilation/20261015T085944675449Z-ImbalancedChen.CurrentChenRosserLowerRectangle/receipt.json) 对照，olean ebb3dab083bb47e4d76ad2b6f8ed57ca14d1f9c5c9c88c7a01859b997cff6c7f；[owned stock](https://github.com/UyNewNas/goldbach-formalization/blob/af1d1a1e35123e1d9c4f7cf2cd32096741d54edf/verification/proof-continuation/2026-10-15/audits/20261015T091648772742Z/replay-ImbalancedChen.CurrentChenRosserLowerRectangle.json) exit 0，serialized census 根仅基础三公理，不宣称外部整闭包重放。
- [ActualRosserLowerLimit L134–145](https://github.com/UyNewNas/goldbach-formalization/blob/e8105758c3ebccbeb999ca381653d925e14dfac2/ImbalancedChen/ActualRosserLowerLimit.lean#L134-L145) 给 exact $f(s)$ 第一段符号/规范；复哈 bec3ee9d8fb3585444fac10a1051948700e8c129eb52853913873fae05e83335，和 [旧 owned 证明记录 L1313–1337](https://github.com/UyNewNas/goldbach-formalization/blob/af1d1a1e35123e1d9c4f7cf2cd32096741d54edf/docs/PROOF_STATUS.md#L1313-L1337) 沿用一致。它的 fixed-s limit 不冒充 uniform；统一性用前一条。原整数 level 的 Euler/weight 字典见 [CurrentChenRosserEndpointDictionary L65–95](https://github.com/UyNewNas/goldbach-formalization/blob/af1d1a1e35123e1d9c4f7cf2cd32096741d54edf/ImbalancedChen/CurrentChenRosserEndpointDictionary.lean#L65-L95)。
- [Part3PrimeAPDistribution L112–145](https://github.com/UyNewNas/goldbach-formalization/blob/1337e2db4712fb4a9f86add073f771f84b66d0c8/ImbalancedChen/Part3PrimeAPDistribution.lean#L112-L145) 给真实 li 中心 + 变化有限模数池 BV；这是原允许的经典输入。对应 [历史 direct 编译 receipt](https://github.com/UyNewNas/goldbach-formalization/blob/1337e2db4712fb4a9f86add073f771f84b66d0c8/verification/checkpoints/2026-10-13/evidence/takeover-p0/direct-runs/20261013T061342482329Z-ImbalancedChen.Part3PrimeAPDistribution/receipt.json) 的 source SHA c317d422e93b4f0bd6bde7ef28306de2fcd65fe4b0e34854117a10a87f0ef316 已复哈、退出 0；该 receipt 明确无其 own kernel/axiom claim。数学无需额外 PP；不称待审原 BV Lean 直接项已经 stock。

本轮真正销账：原 fixed-U3 seed 同族的 $\Gamma_2,\Gamma_3,\Gamma_4$ **三条数学下界**（连真实平方损失与整数 level cap）。尚未给原全部正 pair/switch 估计、21 项消费定理或旧代 weak 反馈；不是完整 F078，更不是 S1 下界或 1+1.5。新冻结关闭 0，运行构建 0，新增网格覆盖 0。