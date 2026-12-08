# 主线 B：原双高尾的三项有界续推尝试

日期：2026-12-08（Asia/Shanghai）。基线：
`d0964ea5dc07684bd2ae15194871349550cdb06b`，分支
`codex/line-b-m001-actual-s1-20261201`。活动目标仍为 S1、b=3/4。

**本轮没有得到新的 Lean 解析估计，没有编译或 kernel 验收，也没有闭合 F043、
hAbove、hUpper 或 S1。** 本轮实际工作是对三个具体候选作数学推导、精确有理数
检查和当前供应者核对，确定哪些原前提仍不足。B12 已支付的导子带及其验收
原样保留；这里不重做 S01–S08 来源应用，也不重建不变的依赖缓存。

## 1. 原目标与消费者

令

\[
D_N=\lfloor N^{191/384}\rfloor,\qquad Q_N=\lfloor N^{3/5}\rfloor.
\]

B12 已证明原实际 `Above(R_N,D_N)-Above(D_N,D_N)` 的 N/log¹⁷N 界。
本轮试图支付的是其 [原 upper 应用 check](../f043_conductor_band_20261208/UpperConductorBandApplicationCheck.lean)
中仍未证的 `hTail`：

```text
forall delta,widthMax > 0,
exists one width in (0,widthMax], exists CA >= 0,
eventually N, Even N ->
forall actual Row s at that same N and width, non-Brun s ->
  norm (modeHighRemainderAbove D_N D_N s N
    (N^(omega delta)) (N^(19/96)) (tau delta)
    (N^(ell delta)) (keep delta N) (tag delta N))
  <= CA*N/log(N)^17.
```

这是同一实际物理模数与导子都超过 D_N 的余项。原 rho、keep/tag、owner、
符号、两个 cell cuts、物理截点、width/delta 的选择顺序，以及原八字段、
七常数 `ClassicalInputs` 均不变。未新增可替代 `hTail` 的自由假设。

冻结来源为 [1106 coefficient-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex)，
blob `10f3e2efb2074a9b97148a5151956e1d450be13f`，具体使用
`coef:full-squares`、`coef:selected-squares`、`coef:three-monomials`、
`coef:tensor-identity`、`coef:induced-characters`、`coef:large-conductors`
和 `coef:prime-product-insertion`。

## 2. 候选一：精确余因子或实际 beta 高矩改善正能量池

对原平方自由物理模数 q，写 f=cond(chi)、k=q/f。
原导子整除关系给出 (f,k)=1；两条诱导 coprime masks 都须保留。
整数截点 f>D_N 蕴含 f>N^(191/384)，故

\[
k<N^{3/5-191/384}=N^{197/1920}.
\]

保留精确 k≤Q/f，而不放宽到 k≤Q，能减少当前有限证明的部分对数损失。
但原稿已经给出这种更精确计算，最后一项仍为

\[
Q\sqrt{x}\sum_{k\ge1}\frac1{k\varphi(k)}\ll Q\sqrt{x}.
\]

k=1 没有被原输入排除；k 的上界没有带来负幂节省。
这不需要声称某个实际字符幅度、cell 或完整余项非零。

实际 beta 的 `attachMediumOwner_beta_eq_mixed_sum` 保留原 `Owns C m`
截断，并不能无成本换成独立裸因子的乘积。即使给予这个候选更有利的分离
条件，只用原乘法大筛和普通固定 Hölder 高矩，仍出现以下标量界。
设因子长度为 L_i，固定 k_i≥1 且 sum_i 1/(2k_i)=1，则

\[
\mathcal B(f)=\frac1f\prod_i
 \big[(L_i^{k_i}+f^2)L_i^{k_i}\big]^{1/(2k_i)}
\ \ge\ f\sqrt{\prod_iL_i}.
\]

因此这种高矩展开本身没有消除大筛 f² 项的成本。它不排除其他利用振荡的
估计，也不构成一般 Type III 不可能性结论。

### 在实际完整尺度上核对幂次

现有前缀 U=ceil(2*d.U)、V=ceil(2*d.V) 满足 UV≥4*d.scale。
实际移动尺度条件 N≤d.scale^(1+kappa) 给出
d.scale≥N^(1/(1+kappa))。若仍使用一直到 Q_N 的完整正能量池，顶部
dyadic conductor shell f≈N^(3/5) 的 f*sqrt(UV) 项至少具有幂次

\[
\frac35+\frac1{2(1+\kappa)}
=1+\frac{1-4\kappa}{10(1+\kappa)}.
\]

原条件 kappa≤zeta/400000、zeta≤1/1000 保证右侧严格大于 1。
所以这个正 majorant 无法被固定常数乘 N/log¹⁷N 支付。减少固定对数指数、
精确余因子范围或普通高矩重分组都没有修复该幂次。

**此处是所选正 majorant 的下界，不是实际带符号余项的下界。**
缩短系数尺度而保留同一个 f，也不能自动返回已经支付的 below-half 范围，
更不能把仍以 N 为 residue 的原 Row 识别为另一个较小目标的 Row。

## 3. 候选二：删去导子补因子后套原 factorization

高导子确实使补因子短，但这没有给出被删 prime slots 的位置许可。
本节 ell 指辅助 covering level；原 Lean `ell delta` 的 small attachment
参数另记为 ell_beta。设原有序指数为 t_1,...,t_J，辅助 level 为 ell，记

\[
\Delta_j=\ell-(S_{j-1}+2t_j),\qquad b_I=\sum_{i\in I}t_i.
\]

删除补因子对应 slots I 后，在 level ell-b_I 上满足剩余 full squares，
恰好等价于

\[
\boxed{\quad
 \Delta_j\ge\sum_{\substack{i>j\\i\in I}}t_i
 \quad(j\notin I).
\quad}
\]

证明只是把两侧移项：

\[
\left(\sum_{i<j,\ i\notin I}t_i+2t_j\right)-(\ell-b_I)
=\sum_{i>j,\ i\in I}t_i-\Delta_j.
\]

这要求针对**导子实际删除集合 I**的 selected squares。原算法另一个
admissible selected set I_0 的条件不能替代它。

### 精确反例：原几何数值条件成立，删除后仍失败

取 strictly decreasing endpoints

\[
\ell=591/1000,\quad
(t_1,\ldots,t_5)=(196,194,100,50,10)/1000,
\quad\zeta=1/10000,\quad q_0=\alpha_0=1.
\]

| 检查 | 精确数值 |
| --- | --- |
| 原 full-square 左端 | .392、.584、.590、.590、.560，全部严格小于 .591 |
| 原选集 I_0={1} | selected squares 成立，b_(I_0)=.196 |
| 原 admissibility 区间 | v_0=.1824 < .196 < u_0=11977/60000 |
| 删除集合 I={5} | b_I=.010，新 level=.581 |
| 剩余导子指数 | .54 > 191/384；总物理指数 .55 < 3/5 |
| 删除后失败的原 slot | j=2、3、4，分别超出新 level .003、.009、.009 |

这严格否定上述候选**代数蕴含**。它没有断言这些 endpoints 被某个实际
Full87 policy 保留，没有构造新算术支撑 witness，也没有断言实际误差非零。
原 C<1 与 W 分支同样不能免除其明确使用的平方条件。

### 把补因子本身选作 group two 也需额外下界

设 small attachment 指数为 ell_beta，原 q≤N^(ell+ell_beta)。如果把被删粗
slots 直接选作 group two，则其质量既必须满足

\[
b_I<q_0(\ell+\ell_\beta-191/384),
\qquad b_I\ge 2q_0\ell+4\zeta-1.
\]

故必要条件为

\[
\boxed{\ q_0(\ell+191/384-\ell_\beta)+4\zeta<1.\ }
\]

当 ell≥193/384+ell_beta 时，这在固定 zeta>0 下最终不可能。
这里只使用实际 x≤T*N 和
q_0=log_x N≥log N/log(TN)→1，没有增加 x≤N 假设。
例如原较高 level 接近 .59 的部分，补因子太短，不能直接提供原 selected
factor 的下端。

若 I 恰好是完整初始 prefix，未来删除和为零，剩余 full squares 的确继承。
但高导子条件不强制这一形状；单独实现这个 prefix 薄引理不能支付当前 tail。

## 4. 候选三：是否漏接了现成 tensor 或 Medium 供应者

本轮固定当前源码检查了三个实际入口：

| 已有声明 | 对当前剩余项的适用边界 |
| --- | --- |
| `P3BActualTaggedGroupTensor.tagged_cell_physical_groups` | 可代入同一个 tail kernel，但三组表示保留耦合的 `tagAtPhysical`。恒等式本身没有解析节省。 |
| `P3BActualTaggedRegularMedium.eventually_tagged_physical_cell_owner_saving` | 明确需要 `physicalRegularBox`、原 slot partition 和 `NumericGates`。 |
| `P3BActualTaggedRegularSum.eventually_physical_eligible_cells_occupied_medium_modes` | 只覆盖 `physicalEligibleCells`；当前 tail 的 cell 集合是其在 `highCells` 中的补集。 |

实际调用链已经是：原 F041 restricted-medium theorem →
`eventually_actual_squarefree_tensor_saving` → 原 cell owner saving →
eligible cells 的模式和 → `eventually_tagged_modes_le_remainder`。
没有遗漏一个可直接支付补集的现成入口。原张量还含

```lean
if tagAtPhysical N cap w z tag key.1 (q₁*q₂*q₃)
then F (q₁*q₂*q₃) else 0
```

删除这个条件或将其无条件并入三个独立系数，会改变实际问题。
既有 Full87 全 Medium 覆盖障碍在旧记录中保留，本轮没有重编或重证它。

## 5. 源码身份、复现和成本决策

下表均在本轮基线核对，或与该基线树的既有 blob 精确匹配：

| 文件（共同路径 `../../ImbalancedChen/`） | Git blob |
| --- | --- |
| P3BActualTaggedGroupTensor.lean | 95ec59eeec279980eef5adc197a1fddfebba4ed1 |
| P3BActualTaggedRegularMedium.lean | 36a3870d59614ea1326cdfff1656c077d2f3ca7e |
| P3BActualTaggedRegularSum.lean | 2ac92cbd026e43f247f1e2164b1ec044206fa0df |
| P3BActualCompactWordMediumReturn.lean | 242f818c3b961cfc0ac320c7d15e534fbe8d7ffb |
| P3BActualTaggedSmoothRemainder.lean | 1f4af898fbf4674d22015ee37f7e5d34f40e5677 |
| P3BActualMediumComplement.lean | 16ee4a5c8abeaffd702c68da834cc9bfa44d8be7 |
| P3BActualTaggedHighConductorFinite.lean | ac34da1ecacef5daf9b31ce3bf4b0bfc8d7ee030 |
| P3BActualTaggedConductorPrefix.lean | 99d02c652998614dc047e3a5cd9ba76e98c5f8c8 |

运行 `python3 check_candidates.py` 可重新生成 [CANDIDATE_CHECKS.json](CANDIDATE_CHECKS.json)。
检查使用精确 Fraction 算术，已实际运行 exit 0；strictly decreasing 反例也经
独立算术复核。一般 deletion 恒等式和 Hölder 主界的不等式推导写在上文。
这些是**来源推导与有理数检查，不是 Lean/kernel 验收或新的数值证书覆盖**。

| 路线 | 尚未支付成本与本轮决定 |
| --- | --- |
| 原双高尾完整估计 | 必须有原实际有符号和的有效节省；剩余数学成本未知。 |
| 精确余因子或普通 beta 高矩 | 不能消除 f*sqrt(x)；不创建新的有限能量模块，不重建缓存。 |
| 导子删除后套原 factorization | 所需 selected-square 许可不能从现有前提推出；不增加假设或更换实际系数。 |
| 重接现成 Medium | 现有入口已消费且范围不含当前补集；不创建重复 wrapper。 |

按 goldbach-fast-formalization / lean-bounded-prove 的有界尝试与终端准入规则，
三项具体候选核查后停止这三种扩展。本轮没有可信的新 Lean 目标可以通过
这些路线解除原 hTail，因而没有启动编译或产生新对象归档。B12 的编译、
kernel、公理、源码/对象绑定及可下载归档直接保留，不重复计为新成果。

## 6. 终端增量

详见 [TERMINAL_DELTA.json](TERMINAL_DELTA.json)。

| 字段 | 本轮状态 |
| --- | --- |
| 活动根 | S1 b=3/4；原 B F043 → hUpper |
| 前置缺口 | 同一实际 Above(D_N,D_N) 的 N/log¹⁷N；同谱绑定；matching density |
| 复用 | B12 导子带、旧 subhalf、原 tensor、原 F041/eligible-cell 链 |
| 新核定事项 | 导子删除的精确 square 条件及反例；正能量路线的实际幂次障碍；无漏接的现成 Medium 入口 |
| 新 Lean / kernel / 必要祖先闭合 | 0 / 0 / 0 |
| 新数值证书覆盖 / 新完整冻结 F / 新 S1 根 | 0 / 0 / 0 |
| 后置缺口 | 与前相同；未把上述阻塞转成新输入 |
| 根是否闭合 | 否 |
| 下一必要动作 | 在取完整正能量池之前，为原实际带符号余项给出有效消去，或给出保留原 history/系数并支付差项的合法实际约化。 |

本轮结论不反驳 F043 或原 tail 节省；它只排除本文列出的具体推导。
S2、1106 冻结公式与全部旧 Lean 文件保持不变。
