# F076 / S1：实际 Y6 原标签与共同 Q 绑接
续 [原 F076 局部质量审计](https://github.com/UyNewNas/goldbach-formalization/blob/28d449ecab94a7b8304f27fd7d9874abdf37dce8/verification/p1a-line-a-20261130/evidence/F076S1OriginalMass20261221/AUDIT.md)。只攻实际 S1 无配对 Y6，未运行构建/CI、未重放网格。**Pinned historical harmonic 可直接复用；冻结 F076、实际 F084/Y6 计数仍 OPEN。**

## 实际对象与已有历史对象

原[P6/残长与权](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex#L391-L411) 的较小指数 $u$、较大指数 $t$ 满足 $a<u<h<t<d$，$a=417/5000,h=19/125,d=59/250$。核原 `manuscriptRows N (fun _=>False)`，即实素数、互异、均不除 N、原半开坐标/残长门、空删除掩码。该正标签是实际有序的 $(p_u,p_t)$，几何基权 $\sigma=1$；归一化读数亦保留原 $A_-+h_{248}$（不是用 1 替代 H248 计数系数）。原[`physicalLevel_eq_v_of_sixth`](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/ImbalancedChen/P5U6ManuscriptAdoptedIntegral.lean#L17-L55) 给同一真实物理层 $Q(p_u,p_t)=N^{v(t)}$，其中

$
v(t)=\min\{(1+t)/2,57/64-3t/2\},\qquad R(u,t)=v(t)-u-t.
$

两线在 $25/128$ 相交。原几何文件含真实 $R\ge 2a$、全平方和选中平方。空掩码有显式有序双射，不按 product 去重。

核对历史源码**实际 UTF-8 SHA256**，不是拿前后源码同名代替 receipt。已找回三份和归档 strict + independent kernel 回执逐字节相同的源码：
- [Harmonic](https://github.com/UyNewNas/goldbach-formalization/blob/eda7f32da3c5153d223dbc2c13e59397484441b9/ImbalancedChen/P5U6ManuscriptHarmonic.lean#L389-L420) commit eda7f32…，blob 9a81807…，SHA256 83dc95b7682a03f933feb250bf7b59535a4cf4c88ba4ad134b2b804d67957e84。 [第六项 receipt](https://github.com/UyNewNas/goldbach-formalization/blob/eda7f32da3c5153d223dbc2c13e59397484441b9/docs/dev/20261202-s1-c-budget/f084-s1-sixth-receipt.json) 对应 object 1e7fa6c08815db06b9870d14f93e6919fef895c791b4d1a5f492099d9bf8f765。`tendsto_manuscriptPrimeHarmonic` 给同一变层、同 H248 的极限；`manuscriptPrimeHarmonic_eq_totient_sum` 给同实际标签的有限转换。**这两项直接历史复用，不需重做 F076 泛型固定 Q。**
- [Physical](https://github.com/UyNewNas/goldbach-formalization/blob/5f010b77a755e7c95367d0c7a167516e88142366/ImbalancedChen/P5U6ManuscriptPhysical.lean#L532-L542) commit 5f010b7…，blob 3b8c36f…，SHA256 6b9299bdc841054d048176ddc1f1fefc68e47729461deb4cb66e899987340fa0；[历史 physical receipt](https://github.com/UyNewNas/goldbach-formalization/blob/5f010b77a755e7c95367d0c7a167516e88142366/docs/dev/20261202-s1-c-budget/f084-s1-physical-receipt.json)，object cda7efdaebfb6e516e64af1b6ce6e0df8ad77df50fa497c1fa371d2443375da9。依原 `ManuscriptU6Suppliers`，不把条件 wrapper 当已证计数。
- [Admission](https://github.com/UyNewNas/goldbach-formalization/blob/1384a097394c64c1d672e5ebbd70f84bc955a8ef/ImbalancedChen/P5U6ManuscriptAdmission.lean#L228-L244) commit 1384a09…，blob da97392…，SHA256 460fa775775607bc5d1d53017b44a84c21c7656c226aec1440a53659e6542352；[原 admission receipt](https://github.com/UyNewNas/goldbach-formalization/blob/1384a097394c64c1d672e5ebbd70f84bc955a8ef/docs/dev/20261202-s1-c-budget/f084-s1-admission-receipt.json)，object a3e1daee693dec741de87e765f763beaf70a25b603a4614c5357c3847ef5783a。核的是实际第一个 child 的物理几何，不给 H248 全反馈或 PP。上述三文件在 8f9e6d3 都有随后修改、当前字节不同，不把旧收据扩张到最新分支全对象。

## 确切失败点与一次受控正尝试

[共同层的既有消费者](https://github.com/UyNewNas/goldbach-formalization/blob/8f9e6d334056d83d737275331c61d60a5ea1998c/ImbalancedChen/F076V4NormalizedLimit.lean#L63-L83) 入参是一个预先固定的 `lam : ℝ`，全家族的残长为 $\lambda-u-t$。直接用真实 unpaired Y6 代入在这一前提就失败，和整数盒枚举精度无关。事实上固定任一 $\lambda$ 时 $v(t)=\lambda$ 在两段各至多一个 $t$；有限预选 $m$ 个 $\lambda$ 精确留下最多 $2m$ 个大端指数值。固定 N 每个指数给至多一枚大素数；对其真实小端倒数和 $O(1)$，大端因子 $\ll N^{-h}$，原余量有共同下限，故同正标签质量只有 $O(mN^{-h})$。但真实子矩形 $9/100<u\le1/10,\ 4/25<t\le17/100$ 完全在 P6、低臂和 $R>2a$ 内，去除中心因子后 Mertens 给正的乘积质量 $\log(10/9)\log(17/16)>0$。因此固定有限共同 Q 标签不可能以**完全相同**物理层精确覆盖该真实家族；统一减 $2e$ 后各段仍严格单调，同结论。用每行单例选择 $\lambda_N$ 则改变固定有限族/均匀阈值，亦不足。

作可控替代测试，不宣称该测试矩形为已归档分区：在以上真实子矩形保持素数角色、真实掩码和 $\sigma=1$，按原[先冻结粗分区、再细化](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex#L101-L126) 令 $e=1/1000$，$\lambda_{\cal B}=\inf v-2e=289/500$，$\chi=87/1000$。仅一块，以 Python Fraction 核：

$
a<\chi<u,\quad 1/2<\lambda_{\cal B}<153/256,\quad
2t<\lambda_{\cal B},\quad t+2u<\lambda_{\cal B},\quad u+t>2\lambda_{\cal B}-1,
$

以及 $77/250\le L_{\cal B}\le41/125$、$2a<L_{\cal B}<5a$ 和 $\inf v-\lambda_{\cal B}=1/500$。这证明共同层质量计算的正确几何输入（同一单标记乘数、真正原子矩形、唯一标签、共同正余量）；没有证明原复杂下筛/完整分解的全部行动牌照。对一般固定内点小盒，令 $s_{\cal B}=\sup v-\inf v$；只要两种残长都 $\ge2a$，便有

$
0\le L_{\cal B}^{-1}-R^{-1}\le (2e+s_{\cal B})/(2a)^2.
$

与前轮同正标记质量界相乘，归一化换层误差 $O(2e+\max s_{\cal B})$；真实标签不变、网格先于 N。这是**仅正归一化质量**的合法小误差过渡，不能给离散 H248 跨结点处的直接连续性，也不控制有号同余计数。固定层改变所构造的物理 coefficient $\rho_{N,\cal B}$；只有实际原分区/原 W1/W2 选策、准确计数和均值同一系数、以及这套系数的 signed PP 已实例化时才能进入物理消费者。目前未找到这种已核的固定层真实 S1 family 接入。已有的变层 harmonic 精确劈分已经覆盖正确质量，暂不新造只做定理形状变换的 Lean adapter。

终态：**VERIFIED_REUSE 历史 Y6 harmonic/reference scope；F076 exact fixed-family 工程签收仍待真实统一选策，F084/Y6 count 仍待其同系数 license 和 signed PP。** 新关闭冻结公式 0、新有限网格覆盖 0、新构建 0。