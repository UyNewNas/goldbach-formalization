# F031 四项实际成本：原稿与最小接入审计

本次读取的形式化分支 HEAD 为 `aeb159bad4f4db2824344c70b56a11de919b8362`。原稿冻结提交为 `b09e5791235ea2249ebc100db9d728251b276efa`；本地 `paper/release-20261106/en/numerical-appendix.tex` 已只读核对 Git blob 为 `428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。未外部研究、重算大表、编译、改动仓库或发布。

## 原稿的数学边界

`numerical-appendix.tex` 的 “The upper density” 原式为

\[
U_0=4/\Theta+I_1+I_{3,c}+I_{3,t},\qquad
E_{\rm up}=U_0-\sum_{j=1}^{22}G_j.
\]

`argument.tex` 的 `lem:numerical-endpoints` 要求四项成本取上端点、22 项节省取下端点，并在后续有限密度和系数实现层分别支付一份 `u`，最终比较 `E_up + 2u < K`。求积误差已经包含在有向积分端点中，不在四成本层重复支付。

参数由 `sieve-appendix.tex` 和 `argument.tex` 固定为 `Theta=299/500`、`rho0=19/96`、`mu0=25/128`；compact 截点为 `delta=1/100`。

| 成本 | 实际对象 / 完整定义 | 当前既有正成本槽 |
| --- | --- | --- |
| `4/Theta` | 原普通根的常数项 | `2000/299` |
| `I1` | `(4/Theta) * integral_2^(Theta/rho0-1) log(s-1)/s ds`；上限 `4801/2375`，原完整区间 | `7179974843999672947 / 2^73` |
| `I3,c` | `originalCompactThirdCorrection`，原域、原核系数 4、原 own-cube gate | `144590669409566793572719 / 2^80` |
| `I3,t` | `actualExtendedThirdManuscriptTailRegion 0 (1/100)` 上的原尾积分 | `319683857488126290909150567 / 2^111` |

这四个精确槽由当前分支 `CurrentUpperEighteenBudget.currentUpperEighteenPositive` 和 `P2OriginalCertificateBudget.baseUpper` 给出。原稿明示其成本定义和使用方向；历史 `docs/part2/adopted-evidence-catalog.json` 保留旧稿提交标识，不能单独代替本次已核对的冻结稿身份。

尾项覆盖整个 `0<z<delta`。原稿使用 `D=(F-f)/(2 exp(gamma))` 与 `D(s)≤D(10)(10/s)^2`，扩大到 `z≤y≤x≤rho0`，得到

\[
I_{3,t}\le
\frac{200D(10)\delta}{(\rho_0-\delta)^2}
\left(\log^2(\rho_0/\delta)+2\log(\rho_0/\delta)+2\right).
\]

对数奇性已经在全尾积分中支付。实际 Lean 分解由 `idealFunctional_eq_compact_add_original_tail` 给出；compact 定义与闭面版本之间已有精确边界转换，不需要再做一次几何分解或删去尾部。

## 已有实际接线

- `P4AOrdinaryRootFirstIntegral20261024zSourceOnly.originalOrdinaryRoot_eq_constant_add_originalFirstIntegral`：同一实际 ordinary root 等于 `4/Theta + I1`。
- `OriginalThirdFiniteReserveSourceOnly.idealFunctional_eq_compact_add_original_tail`：整个实际第三泛函等于原 compact 加原完整尾项。
- `OriginalThirdFiniteReserveSourceOnly.idealFunctional_le_compact_add_Tnew`：同一尾项由上述选定 `Tnew` 支付一次。
- `P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`：三个其他实际成本已有供应者，右侧只保留实际 compact 项。
- 同命名空间 `actualPositiveFour_eq_original_root_add_third`：四成本恰好是同一个实际 ordinary root 加整个实际第三泛函。

原 `P4AOriginalFourPositiveEndpoints` 的 compact 路线仍导入 `P2OriginalCompactWholeFunctionalEndpoint` 与旧两百万叶 cached candidate。本轮无需经过该路线，直接把前轮 ORIGINAL 条件证书接到现有三个成本供应者即可。文件头中的旧 SOURCEONLY 文字本身不判定当前接受状态；对象与回执匹配由主代理执行。

## 唯一必要目标与新候选

按主代理正式准入，仅新增

`lean/ImbalancedChen/P4AOriginalCertificateFourCostConsumer.lean`

且仅导入 `P4AAll22ActualCompactPositiveBinding` 与 `P4AOriginalCompactCertificateConsumer`。

三个实际端点依次为：

1. 在原 `rows + hSource + hGeometry + hNumeric + hSum` 下，`actualCompactThird ≤ quotedCompactThird`。
2. 同样前提下，`actualPositiveFour ≤ ∑ i, currentUpperEighteenPositive i`。
3. 同样前提下，`P4ASameRhoCompact.originalOrdinaryRoot + actualExtendedThirdIdealFunctional ≤ ∑ i, currentUpperEighteenPositive i`。

第一步使用前轮**较强的混合 Q80 界** `144431295236735014372135 / 2^80`，再作小型标量比较接到原 compact 槽；不从较松的十进制端点反推更紧的原槽。第二步直接调用既有三成本定理；第三步只改写既有实际根/第三泛函恒等式。原 prefix18 保留一次，尾项保留一次，不新增 Fin4 模型、first/tail 假设或新的数值表。

原四成本精确和在既有预算模块中为

`5285728388805867881866768249097336653 / 776248380350956730465309201218404352`。

新候选无需重建这个模型或新增全局 budget 证明；其公开结论直接使用既有 `currentUpperEighteenPositive`。

## reserves 与后续消费者

上层 `u` 的精确值为

`145007961227048312210593427530128000784681 / 11807308407697609823574244952794825721118720000`。

两份数值相同但用途独立：一份为有限密度近似，另一份为系数实现。现有 `finiteFunctional_le_compact_add_Tnew_add_original_density_quarter` 只支出前者的 `u/4`；剩余 `3u/4` 与完整 compiler reserve 仍需各自账目。新四成本候选没有支付、消去或合并这些 reserves。

后续实际物理接口 `P4ACompactPhysicalIntegralLedger.exists_actual_physical_density_le_original_integral_ledger` 保留同一个 `retain e h m`、attachment 精度、`epsilon≤2e`、mesh 条件和所有充分大偶数阈值。该接口不能由纯数值总和或新密度假设替代；本轮不新增 density/K wrapper，也不进入其他节省区域。

具体 Lean rows 与四项证书前提仍未解除，实际无条件 prefix 仍为 18、余积分仍为 11290；F031/F037 与主根闭合状态不由本源码候选提升。S1 保留现有外部证书/条件接线边界，完整大表 Lean 验证按已授权安排后补。
