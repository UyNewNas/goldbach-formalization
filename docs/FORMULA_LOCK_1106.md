# short · 1106 冻结公式 F001–F108

**冻结快照**：chen-imbalanced-semiprimes `release/20261106-aixiv@b09e5791235ea2249ebc100db9d728251b276efa`。下文只记手稿命题、推导和外部代码审查，**不附带任何代码/已证明声明**。


审查日期：2026-11-29。手稿基准：`UyNewNas/chen-imbalanced-semiprimes`, `release/20261106-aixiv`, 英文 TeX。形式化基准：`UyNewNas/goldbach-formalization`, `dev@477b2a329d47e33a0e38a986e229fecb5cbf68fc`。

**审查边界**：以下是整篇主证明的**逐式逻辑账本**，覆盖引言、正文关键有标签公式以及附录中直接支撑最终界的主要公式，不是对 68 页中每个不带标签的中间代数变换的逐字誊写。写有“手稿要求/声称”的命题不表示已获 Lean kernel 验收。各式量词、支撑条件、取极限次序，仍以链接的冻结 TeX 为准。

## 固定源文件

- [引言及主定理](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/release/20261106-aixiv/paper/release-20261106/en/introduction.tex)
- [正文推导](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/release/20261106-aixiv/paper/release-20261106/en/argument.tex)
- [筛法附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/release/20261106-aixiv/paper/release-20261106/en/sieve-appendix.tex)
- [系数与素数乘积附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/release/20261106-aixiv/paper/release-20261106/en/coefficient-appendix.tex)
- [解析估计附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/release/20261106-aixiv/paper/release-20261106/en/analytic-appendix.tex)
- [数值附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/release/20261106-aixiv/paper/release-20261106/en/numerical-appendix.tex)
- [dev 最短路径审查](https://github.com/UyNewNas/goldbach-formalization/blob/dev/docs/dev/PROOF_GAPS.md)
- [dev 编译核验记录](https://github.com/UyNewNas/goldbach-formalization/blob/dev/docs/dev/VALIDATION_20261129.md)

## I. 主定理的代数/极限主干（01–10）

01. 奇异系数：$C_2=\prod_{\ell>2\text{ prime}}(1-1/(\ell-1)^2)$。

02. 目标修正：$C_N=C_2\prod_{\ell\mid N,\ell>2\text{ prime}}(\ell-1)/(\ell-2)$。

03. 标准化：$H_N=C_N N/(\log N)^2$。需要 $H_N>0$、$H_N\to\infty$（偶数目标）。`eq:current-normalization`。

04. Chen 计数：$D_{1,2}(N)=\#\{p<N:\ p\text{ prime},\ N-p>1,\Omega(N-p)\le 2\}$。特意**不计**余数 $1$。`eq:current-d12`。

05. 合格计数：$D_b(N)=\#\{p<N:\ p\text{ prime},\ N-p=rq,\ q\text{ prime},\ r=1\text{ or prime},\ r\le q^b\}$。`eq:current-db`。

06. 排除计数：$B_b(N)=\#\{p<N:\ p\text{ prime},\N-p=rq,\ r,q\text{ prime},\ q^b<r\le q\}$。平方在 bad 中；以 $p$ 为单位计数。`eq:current-bb`。

07. 唯一分解：$D_b(N)=D_{1,2}(N)-B_b(N)$。`eq:reduction`、`eq:current-exact-subtraction`。

08. 下界目标：$\liminf_{N\to\infty,2\mid N}D_{1,2}(N)/H_N\ge c$, $c=49044063/25000000=1.96176252$。`eq:two-estimates`。

09. 上界目标：$\limsup_{N\to\infty,2\mid N}B_b(N)/H_N\le K\log(1/b)$, $K=8452171/1250000=6.7617368$, $1/2<b<1$。`eq:two-estimates`。

10. 由 07–09 得：$\liminf D_b(N)/H_N\ge c-K\log(1/b)$。`eq:current-general-theorem`。主定理的最后转移是代数与 eventual/liminf 极限，不需重造解析框架。

## II. A：真实上筛策略、密度和数值证书（11–37）

11. 基本素数密度：$g_N(p)=\mathbf1_{p>2,p\nmid N}/(p-1)$。筛法附录“Literal ordinary densities”。

12. Euler 乘积：$V_N(y)=\prod_{p<y}(1-g_N(p))$。

13. 固定参数：$\rho_0=19/96$, $\mu_0=25/128$, $\Theta=299/500$, $\Lambda_{\rm cap}=153/256$。`sv:third-envelope` 附近。

14. 实际素数前缀指数：$t_i=\log_Np_i$, $t_1>\cdots>t_r>0$, $S_j=\sum_{i\le j}t_i$。

15. 选中子积指数：$b_I=\sum_{i\in I}t_i$。`sv:selected-gate`。

16. Selected-square 条件：$G_I(t)=\max_{j\le r, j\notin I}\left(b_I+\sum_{i<j,i\notin I}t_i+2t_j\right)$。`sv:selected-gate`。

17. Full-square 条件：$G_{\rm full}(t)=\max_{1\le j\le r}(S_{j-1}+2t_j)$。`sv:full-gate`。

18. Tent 上端点：$v(b)=\min\{(1+b)/2,57/64-3b/2\}$。`sv:tent`。

19. 整个被许可盒子的严格门槛：$\max\{1/2,G_{\rm full}(t),G_I(t)\}<\lambda<v(b_I)$；不是仅在盒中心成立。`sv:branch-licence`。

20. 上树奇数级 cube：$S_{j-1}+3t_j<\lambda$（$j$ 为相应奇数级）。`sv:upper-cubes`。

21. 后代方门由排序推出：$S_{j-1}+2t_j\le S_{j-2}+3t_{j-1}<\lambda$。`sv:descendant-square`。

22. 奇数 first-exit 恒等式：$\sum_{d\in\mathcal T}\mu(d)\xi(d)=\prod_{p\in\mathcal P}(1-\xi(p))+\sum_{e\text{ odd first exit}}\xi(e)\prod_{p<p_{\rm last}(e)}(1-\xi(p))$。`sv:upper-exit`。

23. 从 22 推出的点态上界：$\sum_{q\mid n}\rho_N^{\rm up}(q)\ge\mathbf1_{(n,P_N(N^{\rho_0}))=1}\ge0$。`eq:current-physical-upper`；需要真实 coarse/fine/beta 附着。

24. Raw Rosser 密度：$V_N^+(R,y)/V_N(y)=F(s)+o(1)$；$V_N^-(R,y)/V_N(y)=f(s)+o(1)$，$s=\log R/\log y$。`eq:current-raw-density`、`sv:literal-density`，需界域与统一性。

25. Mertens 标准化：$V_N(N^u)=(2e^{-\gamma}C_N/(u\log N))(1+o(1))$。`eq:current-mertens`。

26. 偶数级 $r$ 的增益：$4\int_{\mathcal C}\frac{\bar F((L-S_r)/t_r)-\bar F((M-S_r)/t_r)}{(\prod_{i<r}t_i)t_r^2}\,dt$，$\bar F=F/(2e^\gamma)$。`sv:even-gain`。

27. 奇数级 $r$ 的增益：$4\int_{\mathcal C}\frac{\bar f((M-S_r)/t_r)-\bar f((L-S_r)/t_r)}{(\prod_{i<r}t_i)t_r^2}\,dt$，$\bar f=f/(2e^\gamma)$，低于 $2$ 时零扩张。`sv:odd-gain`。

28. 第三层候选集合：$\{v(t_1),v(t_1+t_2),v(t_1+t_3),v(t_2+t_3),v(S_3),\Lambda_{\rm cap}-3t_3/8\}$。各分支必须分别被许可。`sv:third-envelope`。

29. 六层增益局部界：$4d_+/(R_oR_n\prod_{i=1}^6t_i)$，$d=M-U_5$，且使用整个父盒上合法的 $R_o,R_n$。`sv:sixth-lower`。

30. 八层增益局部界：$4(M-R_6)/((R_6-S_8)(M-S_8)\prod_{i=1}^8t_i)$。必须保持第七级 inherited cube 和全体 selected-square 门。`sv:eighth-density`。

31. 上界基础成本：$U_0=4/\Theta+I_1+I_{3,c}+I_{3,t}$。数值附录“upper density”。

32. 上界 22 项节省：$E_{\rm up}=U_0-\sum_{j=1}^{22}G_j$。所有 $G_j$ 为**下界**证书，完整父区的替代条件须取可用方案最大值，避免重复支付。

33. Small-last tail：$D'(s)=-(D(s)+D(s-1))/s\le -2D(s)/s$（$s\ge3$），故 $D(s)\le D(10)(10/s)^2$（$s\ge10$），用于完整尾积分，不得只丢掉紧区以外部分。`num:complete-tail`。

34. 数值上界：$E_{\rm up}=9979702576710911234850619807816847864907359959/1475913550962201227946780619099353215139840000$。`eq:current-E`。

35. 两项同尺度 error：$u=145007961227048312210593427530128000784681/11807308407697609823574244952794825721118720000$。`eq:current-u`。

36. 必须是严格比较：$K-E_{\rm up}-2u>9.6522\times10^{-8}>0$。`eq:current-upper-slack`。

37. 真实物理系数平均：$S_N=\sum_q\rho_N^{\rm up}(q)/\varphi(q)\le(K+o(1))C_N/\log N$。`eq:current-upper-density`。**A 终端消费者是这条真实同系数不等式**，不是自由行库中的形式估计。

## III. B：符号分布、素数乘积和 bad 上界（38–51）

38. 受限中变量范围：$Q_1<Ux^{-\sigma}$, $U^2Q_2Q_3^2<x^{1-8\sigma}$, $|\mathfrak a|^{7/32}UQ_1Q_2^5Q_3^2<x^{2-15\sigma}$，另有第三个幂界。`eq:current-medium-ranges`。

39. 辅助 Siegel–Walfisz：$\left|\sum_{n\equiv b_0(q),(n,k)=1}\alpha_n-\varphi(q)^{-1}\sum_{(n,kq)=1}\alpha_n\right|\ll_A U\tau(k)^{C_0}(\log x)^{-A}$。`eq:current-aux-sw`。

40. 真实卷积偏差：$\Delta_\ell=\sum_{n,m}\alpha_n\beta_m(\mathbf1_{nm\equiv\mathfrak a\pmod\ell}-\mathbf1_{(nm,\ell)=1}/\varphi(\ell))$。正文 P3。

41. Medium 结论：$\sum_{q_1,q_2,q_3}\gamma_1(q_1)\gamma_2(q_2)\gamma_3(q_3)\Delta_{q_1q_2q_3}=O_A(x(\log x)^{-A})$。`eq:current-medium-conclusion`。

42. 原始大变量分解（Heath–Brown 3）：$\Lambda=\sum_{j=1}^3(-1)^{j-1}\binom3j\mu_Z^{*j}*1^{*(j-1)}*\log$（在规定规模内）。`eq:current-HB`。

43. 实际 prime-product 条件：对**同一个物理系数** $\rho_N$、真实光滑加权 $W_N$，
$$\sum_q\rho_N(q)\left\{\sum_{p_1\cdots p_k\equiv N\pmod q}W_N(p_1,\ldots,p_k)-\frac{X_W^{(q)}}{\varphi(q)}\right\}=O_{A,W}(N(\log N)^{-A}).$$
`eq:current-PP`。**P3 的实质性数学缺口在这里**：有限 Fourier/Cauchy 恒等式不自动推出全 $A>0$ 的均匀误差。

44. Exact coprime mean correction：$|\sum_q\rho_N^{\rm up}(q)(X_W^{(q)}-X_W)/\varphi(q)|\ll X_WN^{-a_*}\log N=o(H_N)$。`eq:current-coprime-correction`。

45. 在 23、37、43、44 共同作用下：$\sum_{m<N,N-m\text{ prime}}W_N(m)\le X_WS_N+o(H_N)$，进而若 $\limsup(\log N)X_W/N\le J$，则归一化上界 $\le KJ$。正文“positive product”。

46. Bad 的指数参数：$\beta=b/(1+b)$。正文末节。

47. Bad 的极限几何：$t=\log r/\log N$, $y=rq/N$, $\beta<t<1/2$（端点经固定截断后极限），$0<y<1$。

48. 无筛质量密度：$(N/\log N)\,dt\,dy/[t(1-t)]$。`eq:current-pair-measure`。

49. Bad 区域质量：$J_b=\int_0^1dy\int_{\beta}^{1/2}dt/[t(1-t)]=[\log(t/(1-t))]_{\beta}^{1/2}=\log(1/b)$。`eq:current-bad-mass`。

50. P4 的完整消费者：$\limsup B_b(N)/H_N\le KJ_b=K\log(1/b)$。`eq:current-bad-bound`。几何外包要完整覆盖、同 $\rho$，边界和共同 $N\to\infty$ 后的精度次序不能改。

51. P4 不应重造 signed PP：将 37（A density）、43（B signed distribution）、44（exact coprime mean）和 49（源质量）代入现有 `P4BDirectPPUpperAssembly`/P6 最终消费者。

## IV. C：Chen 11 项、双筛递推、配对增益、下界（52–99）

52. 固定小素数界：$a_s=417/5000$, $h_s=19/125$, $d_s=59/250$, $\mu_0=25/128$。正文“full Chen weight”。

53. Rough 选子积：$Q_d(y;n)=\mathbf1_{d\mid n}\mathbf1_{P^-(n/d)\ge y}$。

54. $Y_1=Q_1(N^{a_s})$, $Y_2=Q_1(N^{h_s})$。

55. $Y_3=\sum_{N^{a_s}\le p<N^{1/3}}Q_p(N^{a_s})$。

56. $Y_4=\sum_{N^{a_s}\le p<N^{d_s}}Q_p(N^{a_s})$。

57. $Y_5=\sum_{N^{a_s}\le p_1<p_2<N^{h_s}}Q_{p_1p_2}(N^{a_s})$。

58. $Y_6=\sum_{N^{a_s}\le p_1<N^{h_s}\le p_2<N^{d_s}}Q_{p_1p_2}(N^{a_s})$。

59. $Y_7=\sum_{N^{d_s}\le p_1<p_2<(N/p_1)^{1/2}}Q_{p_1p_2}(p_2)$。

60. $Y_8=\sum_{N^{a_s}\le p_1<N^{1/3}\le p_2<(N/p_1)^{1/2}}Q_{p_1p_2}(p_2)$。

61. $Y_9=\sum_{N^{h_s}\le p_1<N^{d_s}\le p_2<(N/p_1)^{1/2}}Q_{p_1p_2}((N/(p_1p_2))^{1/2})$。

62. $Y_{10}=\sum_{N^{a_s}\le p_1<p_2<p_3<p_4<N^{h_s}}Q_{p_1p_2p_3p_4}(p_2)$。

63. $Y_{11}=\sum_{N^{a_s}\le p_1<p_2<p_3<N^{h_s}\le p_4<N^{d_s}}Q_{p_1p_2p_3p_4}(p_2)$。注意最后一项完整末素数范围。

64. 带符号总权：$W=3Y_1+Y_2-Y_3-Y_4+Y_5+Y_6-2Y_7-Y_8-Y_9-Y_{10}-Y_{11}$。`eq:current-full-weight`。

65. 在平方自由 $n$ 上：$W(n)\le4\mathbf1_{\Omega(n)\le2}$。`lem:current-full-weight`。

66. 配对区 $\mathscr E=\mathscr E_0\sqcup\mathscr E_1$，大小分别为 $6091$ 和 $11481$，总计 $17572$ 个矩形。

67. 配对权：$W_{\mathscr E}=W-Y_6(\mathscr E)+Y_{11}(\mathscr E)$。`eq:current-paired-weight`。

68. 四前缀到最后二素数的注入：$Y_{11}(\mathscr E)\le Y_6(\mathscr E)$，故 $W_{\mathscr E}\le4\mathbf1_{\Omega\le2}$。`lem:current-paired-injection`。

69. 对真实素数序列求和：$4D_{1,2}(N)\ge\sum_{p<N,p\text{ prime},(p,N)=1}W_{\mathscr E}(N-p)-o(H_N)$。`eq:current-weight-to-count`；需支付平方因子及单位。

70. 下树终端 $v_-(b)=\min\{(1+b)/2,(32-34b)/39,57/64-3b/2\}$。`sv:lower-endpoint`。

71. 下树偶数 first-exit 恒等式：$\sum_{d\in\mathcal T}\mu(d)\xi(d)=\prod_p(1-\xi(p))-\sum_{e\text{ even first exit}}\xi(e)\prod_{p<p_{\rm last}(e)}(1-\xi(p))$。`sv:lower-exit`。

72. 下树恢复第四前缀许可：$\lambda_3\le S_3+3t_4<\lambda_4$, $\max(G_{\rm full},G_I)<\lambda_4<v_-(b_I)$。`sv:restore-gates`。

73. 恢复的正增益：$4\int_{\mathcal B}\bar f((\lambda_4-S_4)/t_4)/(t_1t_2t_3t_4^2)\,dt_1\cdots dt_4$。`sv:restoration-density`。

74. 下树 presieve 投影：$V_N(z_0)R_{\rm rough}-V_{\rm full}=\sum_{e\text{ even first exit},p_{\rm last}(e)<z_0}g_N(e)V_N(p_{\rm last}(e))\ge0$。`sv:lower-projection`。

75. 物理下筛系数：$\sum_{q\mid n}\rho_N^{\rm low}(q)\le\mathbf1_{\mathrm{rough}}$，且 $\sum_q\rho_N^{\rm low}(q)/\varphi(q)\ge V_{\rm full}-\mathrm{absolute\ error}$。`sv:physical-lower`。P5 算术输入不能仅从系数排序推出密度。

76. 标记公共尺度：$Q=N^\lambda$, $L=\lambda-\log_N B>0$, $\alpha=(1-\log_N B)/L\ge2$。`sv:finite-feedback`。

77. 单子变化：$L'=L(1-u)$，$\alpha'=1+(\alpha-1)/(1-u)$；双子变化把 $u$ 换成 $u+v$。`sv:child-state`。不得在子节点把 $\alpha$ 重置为 $2$。

78. 种子四轮：$J_0=1/50$, $J\mapsto0.020249+0.13J$, $J_4=0.023273777353>2327/100000$。正文“双层迭代”。

79. Positive Buchstab 表递推：$H_{m+1}(s)$ 至少包含 $\int_{\max(2,s-1)}^5 h_m(w)\,dw/w$；$h_{m+1}(s)$ 至少包含 $\int_{s-1}^5 H_m(w)\,dw/w$，且每步取所有已许可候选中的最大值。`eq:current-w2-feedback` 前后。

80. 一步反馈代表式：$\mathcal W_1[H,h](s;s_0,\alpha)=A_+(s)-A_+(s_0)+H(s_0)-KI(s,s_0,\alpha)/8+\frac12\int_{1/s_0}^{1/s}[A_-(s_0(1-u))+h(s_0(1-u))]/[u(1-u)]\,du$。`sv:one-step-operator`。

81. 二步反馈：$\frac15[4H(s_0)+H(\phi_1)+\sum_{\mathcal D_1}\int h(\rho)/(u(1-u))\,du+\sum_{\mathcal D_2}\iint H(\rho)/(uv(1-u-v))\,du\,dv]$。`eq:current-w2-feedback`、`sv:two-step-feedback`，必须全域支付 21 项基底。

82. 表规模：$200$ 个闭区间、$70$ 个一步动作、$36$ 个二步动作；种子四轮与表格 $248/312/430$ 代的定义独立，表递推**只读上一代**。数值附录“finite defect recurrence”。

83. 下界根泛函：$\mathcal C=\frac14(3L_1+L_2+L_5+L_6-U_3-U_4-2U_7-U_8-U_9-U_{10}-U_{11})$。`eq:current-root-functional`。

84. 两对正项：$L_j=4\iint_{\mathcal P_j}[A_-(L/a_s)+h_{248,\rm adm}(t,u)]/(tuL)\,du\,dt$，$j=5,6$。`num:pair-lower-integrals`。

85. 一素数负项：$U_j^{(m)}=4\int_{I_j}[A_+(s_j(t))-H_m(s_j(t))]/[tL_j(t)]\,dt$，$j=3,4$；$m=248$ 为基底，$312/430$ 只在增量中使用。`num:one-prefix-upper-integrals`。

86. 四前缀两项可联合处理：$U_{10}+U_{11}$ 用同一有效最小上包络覆盖全部 $\binom{51}{4}+48\binom{50}{3}=1,190,700$ 个有序行。数值附录“lower functional”。

87. 表增益：$\mathcal T(H_m,H_n)=\int_{a_s}^{1/3}(H_n-H_m)(s_3(t))/[tL_3(t)]\,dt+\int_{a_s}^{d_s}(H_n-H_m)(s_4(t))/[tL_4(t)]\,dt$。`num:table-change-integral`。

88. 只需两次增量：$T_{312}=\mathcal T(H_{248},H_{312})$, $T_{430}=\mathcal T(H_{312},H_{430})$，不得双重支付。`num:successive-table-gains`。

89. 先在 $K_0=6.7619$ 算得到基线：$C_{K_0}=C_{11}+P+\frac14[B_{\rm ord}-H_{\rm rem}+\sum_{r=3}^5(3I_r(a_s)+I_r(h_s))+T_{h_s}]$。数值附录“lower functional”。

90. 添加成本斜率和两次表变化、配对基础增益及损失：$C_{K_0}+A_{\rm cost}(K_0-K)+T_{312}+T_{430}+0.002095161+0.003799514-0.002372094\ge R_{\rm base}$。`num:lower-sum`。

91. 精确基线：$R_{\rm base}=1345575129530003739571681432301188857312754737/685738127494661151198444592354557952000000000$。`eq:base-R`。

92. 基线预算：$B_{\rm base}=2504748318091942808229694219379799307550987/5485905019957289209587556738836463616000000000$。`eq:base-B`。

93. 配对矩形的 $Z_{\mathscr B}=\min(u_l,3(1-t_r-u_r)/13)$。`eq:current-Z`。

94. Buchstab 的强化区域：原有 $\omega\ge1/2$，内纤维证明 $\omega\ge11/20$，仅将额外的 $1/20$ 支付一次。正文“extra positive fibre”。

95. 单矩形额外增益：$G_{\mathscr B}=\frac K{80}\log(t_r/t_l)\log(u_r/u_l)[1/a_s-(1+\log(Z_{\mathscr B}/a_s))/Z_{\mathscr B}]$。`eq:current-extra-fibre`。

96. $\sum_{\mathscr B\in\mathscr E}G_{\mathscr B}>558583/10^9=:g$。`eq:current-extra-gross`；P2 的 17,572 行证书对应此处。

97. 被删除的原有正估计代价：$L_{\mathscr E}=5645403422587826010135/2417851639229258349412352<\lambda_{\rm loss}=466977/200000000$。`eq:current-literal-loss`。

98. 恢复预算：$0.002372094-\lambda_{\rm loss}=37209/10^9$。`eq:current-recovered-loss`。

99. 新增真实下界增益：$\Delta=g+37209/10^9=37237/62500000=0.000595792$；每份预算增 $\Delta/8$，净增 $3\Delta/4=0.000446844$。`eq:current-refinement-delta`、`eq:current-refinement-net`。

## V. 下界消费、最终消元和明确指数（100–108）

100. $R_{\rm low}=R_{\rm base}+\Delta$，$B_{\rm low}=B_{\rm base}+\Delta/8$。`eq:current-R`、`eq:current-B`。

101. $\liminf D_{1,2}(N)/H_N\ge R_{\rm low}-2B_{\rm low}$。`eq:current-lower-derived`。须把 69 的原始计数、75 的同源物理下筛与 83–100 的证书接通。

102. **关键极小正余量**：$R_{\rm low}-2B_{\rm low}-c>4.9061\cdot10^{-9}$。`eq:current-after-budgets`。用 exact fraction 验算为约 $4.9061224639898727069\cdot10^{-9}$。

103. **上界另一极小正余量**：$K-E_{\rm up}-2u>9.6522\cdot10^{-8}$，exact fraction 约 $9.6522301975078679244\cdot10^{-8}$。禁止随意放松定向界。

104. 由 07、50、101、102，得 $\liminf D_b/H_N\ge c-K\log(1/b)$，对每个固定 $1/2<b<1$。

105. 设 $z=(1-b)/(1+b)$。$2\sum_{j=0}^{95}z^{2j+1}/(2j+1)<\log(1/b)<L_{96}(b)$，其中 $L_{96}=2\sum_{j=0}^{95}z^{2j+1}/(2j+1)+2z^{193}/(193(1-z^2))$。`eq:current-log-certificate`。

106. 用严格有理余量证明 $c-KL_{96}(3/4)>0.0165$。`eq:current-rational-margins`。

107. 用严格有理余量证明 $c-KL_{96}(74816964/10^8)>10^{-5}$，$c-KL_{96}(74816865/10^8)>10^{-6}$。`eq:current-rational-margins`。

108. 同法证明 $c-KL_{96}(9/10)>1.24889$。`eq:current-rational-margins`。

