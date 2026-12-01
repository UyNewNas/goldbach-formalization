# 主线 B：M001 filtered-BDH 验证记录（2026-12-01）

## 范围与原式

本轮工作位于 [PR #16](https://github.com/UyNewNas/goldbach-formalization/pull/16) 的 source-only 审核目录。基线为
`94790d4bedaccb85871c25a774d13d35d1a30a1f`；没有把 source-only 目录的位置当作编译状态，也没有据此修改生产看板。

公式锁对应 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的
[analytic-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，标签 `ana:filtered-BDH`。
旧注释中的 `ba6ec11d800eccc54406490631895e174de85766` 不能充当 11 月 6 日稿的文件定位；本轮 overlay 已修正该注释。

令 `x=U*V`，`tau(n)=n.divisors.card`，`S=MediumAtom.alphaCarrier`。原始中心化误差保留为

\[
 d_{r,\ell}(b)=\sum_{n\in S}\alpha_n\mathbf 1_{n\equiv b\pmod\ell}\mathbf 1_{(n,r)=1}
 -\frac1{\varphi(\ell)}\sum_{n\in S}\alpha_n\mathbf 1_{(n,\ell r)=1}.
\]

`centeredEnergy S alpha ell r` 是对 reduced classes 的 `|d_{r,ell}(b)|^2` 求和。
目标声明 `uniformAuxiliarySW_filteredBDH` 对固定 family、`C0 : Nat`、`sigma>0`、实数 `w,A`，
由该 family 的 `UniformAuxiliarySW`、`U,V>=1` 和原 alpha 的模长上界推出统一 `C>0,x0>1`，满足

\[
 \sum_{1\le\ell\le\lfloor8Y\rfloor}\tau(\ell)^w
       \operatorname{centeredEnergy}(S,\alpha,\ell,r)
 \le C\,\tau(r)^{2C_0}U^2/(\log x)^A
\]

对所有 `x>=x0` 的 family 成员、所有正整数 `r`，以及
`1<=Y<=U*x^(-sigma/3)` 同时成立。常数与阈值均先于成员、辅助整数和 `Y` 选择。
这里的统一 SW 是冻结稿明确给出的解析前提；实际 HB row family 的 SW 实例化有单独的源文件和验证状态。

## 证明组成

1. **同一 alpha 上的低导子支付。** `P3BM001BDHUniformSW` 把
   `finiteAuxSWError` 与 `MediumAtom.auxSWError` 直接识别，使用现有有限低导子界。
   导入边界调整前后的 theorem statement 和 proof 完全相同；没有增加新的 SW 假设。
2. **高导子均值的真实供应。** `Part3SharedFirstFactorHighConductor` 复用历史高导子证明。
   通过固定一次的零延拓及复共轭，`P3BM001BDHActualHigh` 将其应用到原 `bdhAmplitude`。
   原辅助互素筛始终保留，系数不依赖模数。
3. **去掉外部 level 权重。** 使用已经存在的精确 Abel 求和，将 `ell/phi(ell)` 前缀界变为
   `1/phi(ell)` 的高导子能量界，显式保留一项对数代价。
4. **统一对数精度。** `P3BM001BDHHighBudget` 选择
   `R=ceil((log x)^(2*(A+13)))`，支付完整的高导子表达式。
   在 `H<=U*x^(-delta)` 时选 `eta<=min(delta/2,1/2)`，依靠固定幂次余量吸收对数。
5. **divisor 权重。** 复用有限 Cauchy 转移、普通 divisor mean 和原中心化能量的
   `O(U^2/ell)` 界；实数 `w,A` 通过自然数上取整处理。
6. **恢复稿内的 8Y。** 取 `delta=sigma/6`，一次性选择阈值使
   `8<=x^(sigma/6)`，因此 `floor(8Y)<=U*x^(-sigma/6)`。
   最终公开结论保留 `floor(8Y)`、实数权重和 `tau(r)^(2*C0)`。

这些步骤没有改用 `|alpha|`、没有丢掉 `(n,r)=1`、没有改变中心项，也没有以任意逐原子常数替代 family 统一常数。

## 源码与依赖调整

`Part3SharedFirstFactorHighConductor` 原来通过两个 Part3 模块引入大批无关依赖。
本轮改为直接导入上游本原大筛、conductor regrouping、totient ratio 和 divisor mean 供应。
原公开定理的 statement 与 proof 保持不变，仅将三条已有 divisor-subpower lemma 私有化并改其调用名。
新模块不再需要恢复旧 `Part3SharedFirstFactorDispersion` 或 `Part3TransposedDispersion`。

`Part3DistributionTargets` 的 source-only overlay 将无声明使用的 `RestrictedResidueScale` 导入换为 Mathlib。
从 namespace 起的定义文本与基线生产文件相同，只忽略文件末尾换行；生产文件本身未修改。
`MediumAtom`、`UniformAuxiliarySW`、中心、载体、可容许范围和最终目标没有变。
此项导入调整不计作数学公式进展。

`P3BM001BDHActualSW` 的第一条通用 theorem 原封移入 `P3BM001BDHUniformSW`，
第二条实际 row theorem 继续留在原文件。新的 generic filtered-BDH 三条 theorem 留在
`P3BM001FilteredBDH`；实际 row 接线位于 `P3BM001ActualFilteredBDH`。
实际 row 版本把 `x0` 门槛吸收到 `N0=max N1 ceil(x0^(1+kap))`，利用
`|residue|=N<=scale^(1+kap)`，没有另留 scale 条件。其未验收状态不影响通用 theorem 的独立验证范围。

## 验证状态

| 模块 / 目标 | 实际编译 | 命名公理审计 | 独立目标 replay | 范围 |
|---|---|---|---|---|
| `Part3DistributionTargets` overlay | 通过 | 不适用：只有定义 | 不单列 | 原定义未改；不计分析公式 |
| `P3BM001BDHUniformSW` | 通过 | 1 条通过 | 通过 | 原统一 SW 到低导子支付 |
| `Part3SharedFirstFactorHighConductor` | 通过 | 1 条通过 | 通过 | 原辅助互素高导子供应 |
| `P3BM001BDHActualHigh` | 通过 | 2 条通过 | 通过 | 原 amplitude 与 Abel 能量界 |
| `P3BM001BDHHighBudget` | 通过 | 3 条通过 | 通过 | 固定幂次余量支付全部对数 |
| `P3BM001FilteredBDH` | 通过 | 3 条通过 | 通过 | 包括精确 `floor(8Y)` 原式 |
| `P3BM001VarianceDiagonal` | 通过 | 1 条通过 | 通过 | 原复系数的有限 Gram 对角上界 |
| `P3BM001BDHActualSW`、`P3BM001ActualFilteredBDH` | 本轮未编译 | 未验收 | 未验收 | 实际 row 接线仍 SOURCE_ONLY |

上述通过的 11 条命名定理仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
`HighBudget` 作业为 `571b917a07c4483e82dc9c62d33b5118`；高导子/ActualHigh 为
`84ac33a5dc5b483598d9dcbca8e69b6d`；Targets/Uniform 的成功阶段位于
`0bdad40e919d4052b65ec9c16b017214`，该作业随后在 Filtered 的末尾侧条件失败；
修复后的 Filtered 完整成功作业为 `03c5902694604e25b6fd610070e95f2b`。
有限 Gram 上界作业 `277fb9fddb574591b98f05cdfdcc3601` 首轮全门通过，
其依赖的精确基线 `P3BM001GramPositive` 也实际重新编译通过。

首次 Filtered 错误仅为最后实幂分母的非负性；用已有 `1<=scale` 推出
`0<=log(scale)^A` 后重编通过，没有增加任何 theorem 假设。
HighBudget 的首次失败为多余 `rfl`，删除该无目标 tactic 后通过。
失败记录也保留，以免把部分成功的批次伪称为整批成功。

**进展计数：`ana:filtered-BDH` 这一稿内子公式已在原有统一 SW 前提下验收；
不按辅助声明和模块数量膨胀稿内公式计数。有限 Gram 上界另记为已验收有限引理。生产节点关闭数仍为 0。**

固定工具链为 Lean `4.33.0-rc1` (`62eed1db4d67327ec8120be05f1a1b0847d74561`)，
Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，goldbach-lean
`09b97db5764ade1246bfb77206baa1b124760958`。

每个已验收目标都需同时满足：提交源码的 SHA256 锁定、实际 Lean 编译成功、
命名声明的 `#print axioms` 检查、独立 `leanchecker --verbose Module` 对该目标模块的 replay。
目标模块 replay 不声称所有传递导入都被重新 replay。传递导入的检查由精确源码/对象绑定、
必要时真实补编，以及目标 theorem 的传递公理检查构成。

最终验收以 `evidence/` 中的源/对象哈希、命令、退出码和日志为依据。
`source_preservation_audit.json` 只记录源审计，不代替编译。

## 后续有限 Gram 接线

`P3BM001VarianceDiagonal` 已在当前原始定义上证明

\[
 \operatorname{Re}(\mathrm{varianceBlock})\le
 \sum_{q\in Q,d\in D}\psi(q)\varphi(qd)\#R
 \sum_{r\in R}\frac{\lVert\eta(d,r)\rVert^2
 \operatorname{centeredEnergy}(S,\alpha,qd,r)}{\varphi(qdr)^2}.
\]

只假定模数载体中的整数为正、外层实权重 psi 非负；alpha、eta 都保持任意复系数。
共同周期选 `L=ell*(prod R)^2`，对角与非对角都可整除；有限 Cauchy 产生 `#R`，
周期平均消掉 `L`，因此 `phi(ell)` 只出现一次。该有限界已经编译、公理审计及目标 replay 验收；
它还需要 q*d 的计数及真实 eta 的 divisor 权重支付才能关闭完整 principal-variance。

## 保留的边界

- 实际 row 的 SW 接线与 `actualMediumRows_filteredBDH` 若没有单独通过编译，不记为已验收。
  它确实需要 `primeSW_uniform_eventually -> richert418` 的供应链。
  当前缓存清单中，该供应根的整个非 Mathlib 闭包为 423 个模块，缺失 upstream 为 290 个；
  这是一个会随补编改变且与其它根重叠的依赖快照，不是数学反例。
- `ana:filtered-BDH` 的证明并不直接证明 `ana:principal-variance`。
  后者还需在原有复数 eta 系数上，将 Gram 方差控制为加权对角能量，再支付 q*d 与 r 的求和。
- M001/F041 的整体恢复、非零频率 E1/E2 和后续谱归还仍须分别兑现。
- F042 已知的实际 compact fallback 许可障碍没有被本轮 BDH 工作解除。
  不得丢弃该余项或换用不同的实际 rho；应按既定校准与主线 A/C 协同解决。
- F041、F042、F043 和无条件 hUpper 均不因本轮单个解析子公式而整体关闭；生产看板保持原状态。
