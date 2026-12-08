# 主线 B：原 S05–S07 大筛输入的应用核对

日期：2026-12-08。活动目标：S1 `b=3/4`，原 F041/F043 共用路径。
基线：`0289ea73dc96e19d079ed84e9725ad3b1e8c526c`，
分支 `codex/line-b-m001-actual-s1-20261201`。

**原 `regularSieve`、`exceptionalFixed`、`exceptionalAverage` 三项的
源层适用性推导完成，状态为 `SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED`。**
这里的谱数据始终指冻结稿指定的同一真实经典谱族；不是任意参数函数族。
原八字段合同、当前 Lean 调用、已验收依赖及外部定理证明本体边界均保持不变。

## 1. 真实消费者、复用选择及来源

三个字段都由
`ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs`
直接消费。其文件
[`P3BM001ActualMediumClassicalSpectralReturn.lean`](../../ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean)
的 blob 为 `3176576378d6e4c145794a96984889b78229c589`。

本轮核对的必要细节是原字段的有限支持、两 cusp、符号、`k-1` 截断、
`MemLp`、长度/层级的 `1/2` 端点、共同相位和一致常数。
原消费者已具备实际代入和规模比较，现有共同区间 Fourier 与权延拓也已接入。
因此选择复用原引用并支付应用条件；新增 wrapper 不会减少任何输入，
重编译不变依赖也不会生成缺失的经典证明项。本轮没有编译或缓存任务。

原始来源与范围：

- [冻结 analytic appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，
  blob `7cf3bbb16cd8924565eb439e474e0674f04631da`，`app:classical`、
  `ana:regular-norm`、`ana:regular-large-sieve`、`ana:exceptional-fixed`、`ana:exceptional-average`。
- [冻结 fixed-d 应用审计](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/proof-library/source/fixed-d-abl-packet-input-audit-20261010.txt)，
  blob `c695385085842bd0d81746a64d2495deb93becc7`，第 4–6 节。
- [Pascadi v3](https://arxiv.org/html/2404.04239v3)，arXiv:2404.04239v3，
  15 Jan 2026：Theorem A (1.4)–(1.5)、§3.1、(3.6)、(3.14)–(3.17)、
  Proposition E (3.25)–(3.27)、Lemma H、Theorem J (3.34)–(3.35)。
- [Drappeau v4](https://arxiv.org/pdf/1504.05549)，实际 PDF 标识为
  arXiv:1504.05549v4，11 Dec 2016，Proposition 4.7，(4.23)–(4.25)。
  此版本的 PDF 为 44 页，定理跨零基页 12–13。

这些均是原 S05–S07 已登记输入；本轮不增加外部定理或展开其证明本体。

## 2. 三项共同的对象与端点

层级 `z` 是正整数，特征平凡，原两 cusp 为 `∞` 和 `1`，框架仍为

\[
\sigma_\infty=I,\qquad
\sigma_1=\begin{pmatrix}\sqrt z&0\\\sqrt z&1/\sqrt z\end{pmatrix}.
\]

Pascadi (3.6) 的 `μ(u/w)=gcd(w,z/w)/z` 在 `w=z` 和 `w=1` 时均为 `1/z`。
这也覆盖 `z=1`；不需要另证 level 1 没有异常谱。
Theorem A 和原 regular large sieve 允许相应 scaling matrix，因而保留原框架。
Theorem J 则直接使用与项目相同的 `σ∞=I`。

原文约定 `n∼L` 就是 `L<n≤2L`，与 `Set.Ioc L (2*L)` 一致。
对任意有限 `J` 满足该支持条件，取完整区间上的零延拓

\[
a_n=b_n\mathbf1_{n\in J}.
\]

于是原内层和与系数平方和分别精确等于
`Σ_{n∈J} b_n R(n)` 和 `Σ_{n∈J}|b_n|²`。这不要求 `J` 填满区间。
`L≥1/2` 保证所有参与的整数正；当 `1/2≤L<1` 时，唯一可能的整数是 `1`，
原定理已覆盖该端点，不能将其移到 `(1,2]`。

冻结稿的三种 regular 行为

\[
R^M=\rho^{DI}=\sqrt{|n|}\rho^{ABL},\qquad
R^H=\left(\frac{(k-1)!}{(4\pi)^{k-1}}\right)^{1/2}
n^{-(k-1)/2}\psi,\qquad
R^E=n^{it}\varphi(n;1/2+it)\quad(n>0).
\]

因此当前 `regularMeasure` 相对 Pascadi H 的三个表达式的倍率为
`1`、`1/(2π)`、`1/π`。Maass 的 `1/cosh(πt)` 已是该原表达式的一部分；
全纯归一化的阶乘已包含在 `R^H` 中；连续项使用原 `printedR` 和 `dt/π`。
二次型由行与测度组成，不乘测试 transform。

## 3. S05：常规谱大筛与局部 L²

### 3.1 原表达式、符号与截断

Pascadi Lemma H 对 `K,L≥1/2`、每个 `ε>0` 及任意系数，分别控制三种
谱平方范数，界为

\[
C_\varepsilon\left(K^2+\mu(\mathfrak c)L^{1+\varepsilon}\right)
\sum_{n\sim L}|a_n|^2.
\tag{1}
\]

原 Maass 和包括异常部分；取实际 regular 非负子和保留这个上界。
Drappeau 4.7 的 (4.24)–(4.25) 直接同时列出正负频率；本案 character
modulus 为 `q₀=1`、parity 为零，得到所需同一符号版本。

也可在 Pascadi 的约定中解释负号：对 Maass 基取复共轭正交归一基，
在同一实 cusp frame 下有 `ρ_{conj u}(n)=conj ρ_u(-n)`；
共轭系数后范数不变，特征值和谱权不变。这里不假设单个形式在 cusp 1
有 `ρ(-n)=±ρ(n)`。连续谱原系数的共轭关系将 `(n,t)` 换成 `(-n,-t)`，
对称积分区间不变。实际全纯行在非正频率延为零，所以负号全纯能量为零。

实际全纯族只有偶权 `k≥2`。取

\[
K=V+1\le2V\qquad(V\ge1),
\]

即可覆盖原 `|k-1|≤V` 截断，包括 `V=1,k=2`。
Maass 与连续的 `|t|≤V` 同样包含于这个共同截断。
这使用真实全纯族的权范围，不将任意 `k : H→ℕ` 自动当作该谱族。

### 3.2 原损失与统一常数

实际 F041 的正指数为

\[
\delta=\min\left(\frac14,
\frac{(\sigma/280)/8}{44(\kappa+120)}\right)>0,
\]

严格正性由已有 `σ>0,κ≥0` 给出。取 (1) 的 `ε=δ`，并令

\[
B_J^2=\sum_{n\in J}|b_n|^2,
\quad c_\mu=1+\frac1{2\pi}+\frac1\pi,
\quad X=zLV.
\]

选取覆盖原两 cusp、两符号和三分量的共同原常数 `Cδ` 后，

\[
\mathcal Q\le c_\mu C_\delta
\left(4V^2+\frac{L^{1+\delta}}z\right)B_J^2.
\]

这里 `zV≥1`、`X≥1/2`，从而

\[
L^\delta\le X^\delta,\qquad 1\le2^\delta X^\delta.
\]

因此可以统一取

\[
D_\delta=4\cdot2^\delta c_\mu\max(C_\delta,1),
\qquad
\mathcal Q\le D_\delta(zLV)^\delta
\left(V^2+\frac Lz\right)B_J^2.
\tag{2}
\]

原 `DN,DM` 均可选为 `Dδ` 或更大的共同常数，选择先于
`z,V,L,J,b`、cusp、sign 及所有实际谱标签。没有用错误的 `zLV≥1`
替代实际的 `zLV≥1/2`，也不改变损失指数。

### 3.3 MemLp 与有限能量同时支付

原 `regularSieve` 还明确要求
`MemLp A 2 ((regularMeasure t).restrict C)`，其中 `C` 是原谱截断。
源层推导使用的是原非负平方和及 Lebesgue 积分的有限性：

1. 在原消费者已有的 `Countable` 与 `MeasurableSingletonClass` 条件下，
   Maass/全纯离散行、谱高度及其有限和可测；连续高度是实参数本身，
   因而原谱截断也是可测集合。
2. 连续行取原经典 Fourier 系数的可测代表。当前关系
   `nativeR=gammaScale*printedR` 中，公共 Gamma 标量在实 `t` 上可测，且由
   `‖gammaScale‖²=cosh(πt)>0` 知其处处非零；通过除以该标量，
   将原连续 Fourier 系数的局部可测性转移到 `printedR`。
   这里只需要几乎处处可测代表，不新增全高度逐点连续性任务。
3. 原 (1) 给出三个非负能量的有限上界，故各分量的范数平方可积。
   按原正测度加权并组成直和，得到所需 `MemLp` 和 (2)。

不能从 Lean 中总化的 Bochner 积分不等式单独反推可积性。
当前后续正测度/耗尽证明仍接收局部 `MemLp`，其作用是消费这项输入，
不能反过来作为 S05 的独立证明。

## 4. S06：原固定层级异常谱估计

Pascadi Theorem A 取

\[
q=z,\qquad N=L,\qquad
X_0=\max(1,z/L),\qquad\varepsilon=\delta.
\]

其允许范围直接给出

\[
0<X_0\le\max(1,z/L,z^2/L^3).
\]

当前定义 `tau(λ)=2*sqrt(max(1/4-λ,0))` 在原异常谱 `λ<1/4` 上就是
`2θ=2*sqrt(1/4-λ)`。DI 行的规范相同，Theorem A 左边没有额外 `cosh` 权。
经第 2 节的零延拓，正号结果精确为

\[
\sum_{v\in E(z)}X_0^{\tau(\lambda_v)}
 \left|\sum_{n\in J}b_n R^{\mathrm{exc}}_{v,1}(n)\right|^2
\le C_A(zL)^\delta(1+L/z)\sum_{n\in J}|b_n|^2.
\tag{3}
\]

负号用第 3 节的共轭基，逐项有

\[
\left|\sum_n b_n\rho_{u_j,1}(-n)\right|^2
=\left|\sum_n\overline{b_n}\rho_{\overline{u_j},1}(n)\right|^2.
\]

复共轭在平凡特征、weight 0 空间中反酉，且保持 Laplace 特征值。
Theorem A 适用于任意正交归一基；在共轭基上应用它便给出原 `b` 的负号目标。
若换回原基，每个同特征值空间的 Gram 范数及 `X₀^τ` 权均保持不变。
无需要求共轭向量恰好是原基的某个标签。

`ExceptionalOn E levels` 的 `level=z` 滤和在 `z∈levels` 时恰为 (3)，
否则为空。每个实际谱标签仅出现一次。原定理已经包括 `z=1` 和
`1/2≤L<1`，不引入额外端点假设。

直接取 `ε=δ`，所以不需要比较不同幂次，也不假设 `zL≥1`。
同一 `CA` 在 `levels,z,s,L,J,b` 之前固定。

## 5. S07：原共同相位与层级平均

Pascadi Theorem J 直接允许 `N,Q≥1/2`、`X>0` 及一个共同
`ω∈ℝ/ℤ`，给出

\[
\sum_{Q<q\le2Q}\sum_{v\in E(q)}X^{2\theta_v}
\left|\sum_{N<m\le2N}e(m\omega)R^{\mathrm{exc}}_{v,\infty}(m)\right|^2
\ll_\delta (QN)^\delta N(N+Q),
\quad X\ll\max(N,Q^2/N).
\tag{4}
\]

原文特别说明对共同相位一致。当前 `phaseAt ω m` 正是 `e(mω)`；
将实数 `ω` 取模 1 不改变任何整数频率的相位。

取原 `threshold N Q=max(N,Q²/N)>0` 作为 `X`，并取 `ε=δ`。
`tau=2θ` 给出完全相同的权。原字段要求 `m∈J ↔ N<m≤2N`，
故这里使用完整共同区间，没有推广为任意系数或 level-dependent phase。
原 (4) 也没有额外 `cosh` 权，与当前 `levelEnergy` 一致。

将 `levelEnergy` 展开就是

\[
\sum_{\substack{z\in\mathrm{levels}\\Q<z\le2Q}}
\sum_{v\in E(z)}\operatorname{threshold}(N,Q)^{\tau(\lambda_v)}
\left|\sum_{m\in J}e(m\omega)RE_{z,\infty}(v,m)\right|^2.
\]

它是 (4) 的非负子和，因而直接受同一上界控制；没有产生 `|levels|`
因子，也没有通过删除 Fourier 和中的频率来声称单调性。
`N=1/2` 的频率 `m=1` 和 `Q=1/2` 的层级 `z=1` 都在原定理范围内。

同一 `CJ` 在 `levels,J,N,Q,ω` 及实际谱标签之前固定。
因为取相同指数 `ε=δ`，这里不使用 `QN≥1`；原范围只保证 `QN≥1/4`。
共同子区间的 completion logarithm 已属于后续已有推导，不在 S07 全块字段中
重复加入，也不把该字段改成随层级变化的区间。

## 6. 已存在的实际调用和原声明

当前 F041 已经直接消费三项字段：

- S05：两 cusp 的平方能量，及取单点 `J={|m|}`、
  `L=|m|-1/2` 得到每个实际非零频率的局部 `MemLp`，再作原有限和。
- S06：原 `Lc=ceil(Y/ν)-1/2` 和原 signed 行，先用
  `hClassical.exceptionalFixed`，再由 `z≤2Z` 做原规模比较。
- S07：取 `N=classicalMScale r=2^r-1/2`、
  `Q=classicalLevelScale Z lower∈{Z/2,Z}`，调用原 `exceptionalAverage`。

现有支持身份是

\[
\mathrm{fullBlock}(r)=\{2^r,\ldots,2^{r+1}-1\}
=(N,2N]\cap\mathbb N.
\]

原 level 端点分配把物理 `[Z,2Z]` 覆盖于 `(Z/2,Z]` 与 `(Z,2Z]`，
边界 `Z` 放入下层级区间。它们使用相同频率区间及相位。
已有 bounds 给出 `N,Q≥1/2`、`N≤P₀`、`Q≤Z`，随后原证明支付
`(QN)^δ≤(ZP₀)^δ` 及 `N(N+Q)≤P₀(P₀+Z)`。

直接复读/沿用的精确声明与源身份：

| 原声明或定义 | 文件 | 当前 blob |
|---|---|---|
| `ClassicalInputs`、`f041RestrictedMedium_of_classical_spectral_inputs` | `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean` | `3176576378d6e4c145794a96984889b78229c589` |
| `regularMeasure`、`row` | 同目录 `P3BM001ActualSquareE2W4DrappeauSignedTrace.lean` | `fcd1b015e6ca2bfed6361dead6adca27e8a36ced` |
| `GeometricCriticalEisenstein20261123.nativeR_eq_geometric` | 同目录 `Part3ActualNativeRGeometric.lean` | `b96b77ed3bbacfe74cb28c9e946d933211b25a1b` |
| `ActualContinuousCriticalPrefactor20261202.critical_prefactor_norm_sq` | 同目录 `Part3ActualContinuousCriticalPrefactor.lean` | `0dfa3b880d93df93e24f9ae08ecef7224791e080` |
| `ExceptionalWeightExtension.tau`、`threshold`、`commonBlock_tauEnergy_le` | `ImbalancedChen/Part3ExceptionalWeightExtension.lean` | `3d187ff52e47eafebe9d74302a01f67948232c5c` |
| `ExceptionalWeightGeometry.levelEnergy`、`classicalMScale_bounds`、`fullBlock_classical_support`、`classicalLevelScale_bounds`、`levelEnergy_plateau_partition` | `ImbalancedChen/Part3ExceptionalWeightGeometry.lean` | `ffe0b0e4b2d1bb50b81cfaa64464e8a8f44d9dd0` |
| `ActualIntervalGeometricSumSourceOnly.phaseAt`、`CommonIntervalFourier.fullBlock`、`CommonIntervalFourier.commonBlock_completion` | `ImbalancedChen/Part3CommonIntervalFourier.lean` | `eedf4c993484b2907b05e92267330e2d66f0db29` |

表中除第一、二行外的限定名均位于 `ImbalancedChen.Part3` 下。
本轮不重造这些声明，不将它们的条件输入误记为大筛本体证明。

## 7. 复核、正式边界和 terminal delta

三个应用分别经过独立源层复核，根协调者复读原文、字段和实际消费者后汇总。
复核覆盖有限零延拓、cusp 规范、正负号、谱截断、测度、局部 L²、
小参数端点、共同相位、有限 level 限制及常数量词。
这是数学应用复核，不是 Lean 编译或 kernel 验收。

| 活动根 / 目标 | 必要义务之前 | 本轮验证的推进 | 必要义务之后 |
|---|---|---|---|
| S1 / F041：S05 | 原大筛到精确字段的符号、截断、L²、常数适用性未完整登记 | (1)–(2) 与局部 L² 的源推导完成 | 同一实际谱族绑定及 Lean 证明项仍 OPEN |
| S1 / F041：S06 | 原固定层级权、负号、有限支持与端点适用性待核对 | (3) 的源推导完成 | 同上，正式 `OPEN_OR_PARTIAL` |
| S1 / F041：S07 | 原共同完整区间、相位、阈值与层级端点待核对 | (4) 的源应用及既有实际代入核对完成 | 同上，正式 `OPEN_OR_PARTIAL` |
| F043 / hUpper | 实际 `hAbove`、同一原经典输入及其余终端条件 | 不改变这些条件 | OPEN |

本轮新 Lean 声明、编译、kernel 验收、数值覆盖、完整冻结 F 公式闭合、
S1 根闭合均为 **0**。没有新编译对象或大规模执行任务。

原 `M,H,E,t,k,RM,RH,lambda,RE` 在 Lean 合同中仍是显式参数；
将它们绑定到同一真实经典谱数据并构造结构值的形式化状态不由源应用记录解除。
S05–S07 的正式 `application_status` 保持 `OPEN_OR_PARTIAL`。
此前 S03/S04/S08 的源推导和验收边界保持原样；S01/S02 不因本轮自动升级。
原八字段、无新公理/自由假设的要求、1106 冻结式及 S2 均未改动。
