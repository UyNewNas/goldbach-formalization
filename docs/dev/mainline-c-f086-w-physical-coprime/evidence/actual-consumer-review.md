# C12：实际 W 系数的原 residue-coprimality 消费者与复用审核

日期：2026-12-08。基线提交：`b546129051bd678c07405b962ed304dfad89c4c7`，仓库 `UyNewNas/goldbach-formalization`，分支 `codex/mainline-c-f072-20261201`。

**结论：新增原实际 `gamma1/gamma2/rho3` 的 `nonzero → q.Coprime N` 接口，是原 Medium 应用直接要求、而 C10/C11 公开结论尚未给出的必要系数性质。** 可以复用现成 prime-set、tuple-box、list-product 与 small-support 事实完成；无需展开四项数值条件、dyadic 框架、SW、PP 或 selector/collision 工作。

本审核只读既有源码和本地验收记录，并在父任务明确准入后写了一个未编译候选。没有运行编译、kernel、远端 probe 或 Git 写入。报告中的现有 theorem 均按真实声明区分；没有把条件目标定义当作已证解析供应者。

## 1. 真正的消费者

`ImbalancedChen.Part3.MediumAdmissible` 位于 `ImbalancedChen/Part3DistributionTargets.lean`。其后三个系数条件逐项要求：

```lean
(∀ q ∈ factorCarrier d.Q1, ‖d.gamma1 q‖ ≤ 1 ∧
  (d.gamma1 q ≠ 0 → Nat.Coprime q d.residue.natAbs)) ∧
(∀ q ∈ factorCarrier d.Q2, ‖d.gamma2 q‖ ≤ 1 ∧
  (d.gamma2 q ≠ 0 → Nat.Coprime q d.residue.natAbs)) ∧
(∀ q ∈ factorCarrier d.Q3, ‖d.gamma3 q‖ ≤ 1 ∧
  (d.gamma3 q ≠ 0 → Nat.Coprime q d.residue.natAbs))
```

原应用的 residue 是整数 `N`，因此 `d.residue.natAbs = N`。C10 给出了同一实际 `gamma1/gamma2/rho3` 的一界；C11 给出其非零支撑的 `1 ≤ q` 与三个原端点上界。两者的公开结论均未包括上述 target-coprimality。C12 所需的有限算术接口就是：

```lean
(∀ q : ℕ, gamma1 q ≠ 0 → q.Coprime N) ∧
(∀ q : ℕ, gamma2 q ≠ 0 → q.Coprime N) ∧
(∀ q : ℕ, rho3 q ≠ 0 → q.Coprime N)
```

这是实际原系数在所有整数上的事实，因此今后限制到具体 `factorCarrier`、施加原 half-open piece、再转成复系数时可以使用。当前候选不构造新的 `MediumAtom`，不声称全部 admissibility 已支付。

冻结原稿 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `paper/release-20261106/en/coefficient-appendix.tex`，medium checks 表的 “Three modulus factors” 行明确要求原 normalized group convolutions 分离、一界且保留 residue-coprimality support，marked multiplicities 保持外部 scalar。第 272–281 行给出的 beta attachment、four sizes、固定 scalar norm，不能替代这一算术条件。

终端仍为 `ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的原 `h₁₀₁₁`：对每个正 `δ`，充分大偶数 `N` 上，原 `U10 N + U11 N (E N)` 满足 `(b₁₀₁₁ + 2*δ) * singularNormalization N` 上界。C12 是此链上一项系数许可条件，不是该解析终端的证明。

## 2. 现成声明的边界

| 现成模块或声明 | 已有内容 | 本轮处理 |
| --- | --- | --- |
| C10 `exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm` | 同一 mesh、rank/atom 族的 literal W 恒等式、一界及 N 前固定 scalar norm | 继续保留；不复制或重新包装 |
| C11 `actual_W_atom_coefficient_support` | 同一实际三系数非零时的正整数支撑与原端点上界 | 继续保留；该命题不含 target-coprimality |
| `OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold` | 原 local scale、`A = innerQuery ...` 和全套几何前提下，端点满足四个严格 size gates | 原结论与前提不变；不重证 |
| `P2OriginalLowerWMediumCoefficients.carrier_group_nonzero_coprime_target` | `carrierGroupCoefficient` 对象的目标互素性 | 是另一套 carrier/系数定义，不能直接当作 literal `G * gamma` 的结论 |
| `P2OriginalLowerWMediumCoefficients.attached_W_group_nonzero_coprime_target` | `attachedThirdCoefficient` 对象的目标互素性 | 是另一套 attached coefficient，不能偷换为当前 `smallRoughRho` |
| `ActualFrozenSelectedPairFactors_coprime` | 三个因子相互之间互素，依赖原 distinct-prime tuple | 目标不同；C12 要求各因子与 N 互素，也无需增加 Nodup/squarefree 假设 |
| `Part3.exists_physicalS2_medium_gevreyWindow` | 完整 `MediumAdmissible` 下的实际 S2 减零模幂节省 | 不是当前 W 的完整 `signedError` 或 PP 上界 |
| `RestrictedMediumTarget` / `RestrictedMediumObligation` | 原 uniform signed medium 结论与其前提的 Prop 定义 | 不是已证明估计；不可凭定义宣称完成 |

`Part3E1MediumRetained.exists_retainedS2FixedD_medium_cell` 与 `exists_retainedS2_medium_dyadicBlock` 也都消费完整 `MediumAdmissible`。它们额外规定原 cutoff、q-cell 覆盖、trimmed complementary coefficients 和 primitive-coprime 条件，不直接接收 C10 的任意 `Fret`。C10 的 `Fret q := if Squarefree q then retainedRoughTest ... q else 0` 仍保留；此轮不会删除该 test。

## 3. 已查明可复用的最短算术链

### 原 label set

原 `OriginalWWholeAtomNormalized.labelSet` 的 prefix 与 rough-label 两个分支最终都落在原 `roughPrimeFinset` 中。原 membership 定理给出：

```lean
p < cap ∧ p.Prime ∧ ¬p ∣ N ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z
```

因此直接以 `Nat.Prime.coprime_iff_not_dvd.mpr` 得到 `p.Coprime N`。原代码里已有 private `labelSet_prime`，但没有 label-set target-coprimality 的组合结论；候选只增加一个必要 private helper `actual_labelSet_coprime_target`，共用这一目标排除事实。

### 原 normalized gamma

`ActualNormalizedPrimeLabelCoefficient.gamma` 是原 `actualPrimeTupleCoefficient` 分子除以原 `actualPrimeLabelBlocksFactorial`。若 gamma 非零，则分子的实际 product fibre 非空。取一个原 tuple，调用：

- `ImbalancedChen.actualPrimeSlotBox_forall`，将每个原 label prime 与 N 互素的性质运输到该 tuple 的每个元素；
- `Nat.coprime_list_prod_left_iff`，将 tuple 各项与 N 互素合成为其原 product 与 N 互素。

这里无须复制 C11 的 group permutation 证明，也不需要 disjointness、一界、squarefree、rank 或 mesh 假设。gamma 原 within-label factorial 分母没有改写。由 `G q * gamma ... q ≠ 0` 取右因子非零即可；smooth weight 始终是原对象。

已逐一检查 `P5ActualNormalizedPrimeLabelCoefficient`、`ActualPrimeTupleNormalization`、`ActualPrimeSlotSquarefreeSymmetry`、`ActualPrimeMultiLabelNormalization`、`ActualPrimeDisjointLabelProducts` 的相关定义及声明，没有找到此同一原 gamma 到 target-coprimality 的已有 theorem。前三类现成结果处理 one-bound、normalization 或 squarefree/permutation 身份，不能当作已完成的 residue-coprimality 接口。

### 原 rho3

对 rho3，原 displayed carrier 本身已经足够：

1. 用已证明的 `smallRoughRho_eq_zero_of_not_mem`，从 rho3 非零得到 `q ∈ smallRoughModuli small R3`。
2. 展开现有 image/product membership，取得 `q = e * d`、`e ∈ actualSmallRosserSupport N cap w`、`d ∈ R3`。
3. 对 e 直接调用 `actualSmallRosserSupport_coprime_target`。
4. 对 d 取 R3 的实际 slot tuple。用旧 private `occurrence_set_eq` 将 `atomSlotSets` 对应到同一 `labelSet ∘ occurrenceLabel`，再复用 `actualPrimeSlotBox_forall` 和 list-product 互素定理。
5. 用 `Nat.coprime_mul_iff_left.mpr` 合并。

与 C11 的 beta-level 支撑证明不同，target-coprimality 对整个 displayed carrier 已成立，故此处没有再抽取非零 beta 项、没有重证 active cutoff、没有使用小粗因子唯一性，也不要求粗因子与小因子相互之间互素。这一更短路线仍保留原 rho3 定义及 beta parity。

## 4. 读取的固定版本与准确 API

以下 project 源文件均属于本轮固定基线；后两份现成代码通过 GitHub 固定 commit 读取，没有用浮动默认分支：

- `ImbalancedChen/P5ActualNormalizedPrimeLabelCoefficient.lean`，本地 accepted-donor copy `work10/old-sources/P5ActualNormalizedPrimeLabelCoefficient.lean`；
- `ImbalancedChen/ActualPrimeTupleNormalization.lean`；
- `ImbalancedChen/ActualPrimeSlotSquarefreeSymmetry.lean`；
- `ImbalancedChen/ActualPrimeMultiLabelNormalization.lean`；
- `ImbalancedChen/ActualPrimeDisjointLabelProducts.lean`，固定 `b546129051bd678c07405b962ed304dfad89c4c7`；
- `ImbalancedChen/ActualFrozenSelectedPairSlots.lean`，同一固定 commit；
- `ImbalancedChen/ActualSelectedPairFactorization.lean`，同一固定 commit。

准确 Mathlib 供应者为 `leanprover-community/mathlib4@e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` 的 `Mathlib/Data/Nat/GCD/BigOperators.lean`：

```lean
theorem coprime_list_prod_left_iff {l : List ℕ} {k : ℕ} :
    Coprime l.prod k ↔ ∀ n ∈ l, Coprime n k
```

源码已读取；本审核没有重新编译该库。父任务仍须按实际解析对象做新模块 strict、declaration audit、kernel 与归档恢复，不能由本文源码搜索推断对象验收通过。

## 5. 唯一候选与参数身份

候选路径：`work12/src/ImbalancedChen/P5OriginalWPhysicalCoprime.lean`。

- 唯一 import：`ImbalancedChen.P5OriginalWPhysicalSupport`。
- 唯一 public：`ImbalancedChen.P5Z.OriginalWPhysicalCoprime.actual_W_atom_coefficient_coprime_target`。
- 必要 private helpers：`actual_labelSet_coprime_target`、`actual_label_gamma_coprime_target`。
- 初稿 SHA-256：`1fb0ac4bb6d31af9a6d20dd8a2febd16fd032737983c70e5e996d1ebaf4c56df`。
- 初稿 Git blob：`1feec6f3f02eb21187f647e2e25b1ab5f7f7cdbe`。
- 130 行，6091 bytes；静态禁用构造扫描为空；**未编译，零新验收信用**。

公开参数与 literal lets 逐项沿用 C11：`P/Q/out/R3/g1/g2/g3/G/gamma1/gamma2/gamma3/small/betaLevel/beta/rho3` 均保持原表达式。C12 不需要 C11 的最后 `abc` let，因为结论只检查原 residue N。beta 指数参数仍叫 `ell`，应用到 C10 时是 `nu * epsilon`，不能混用 C10 的局部 `physicalResidual`。新命题不重新选择 mesh，不改变 C10 的参数次序与存在量词。

早期文件 `work12/coprime-reuse-snippet.lean` 只是一份未编译 private-helper 草稿，父任务最终准入前产生；它不属于新模块或 Git proof deliverable，不应计作另一候选或验收成果。

## 6. 保留的下游缺口与成本判断

`P5UniqueHalfOpenDyadicFactors` 的既有 `piece_support`、`reconstruct`、`active_length_le`、`piece_unit`、`piece_coprime`、`numeric_downward` 精确适配将来的 half-open dyadic 步骤。但本地源码头仍注明 source-only；本审核没有拿到或核定其实际对象验收。若下一步消费它，应首先查实际对象/历史凭据，不能仅凭 source header 或文件存在作正反验收推断。

上端点支撑不等于单个 `factorCarrier [Q,2Q]` 支撑，必须按原稿 dyadic splitting 处理。C10 固定 scalar norm 针对原有限 atom 族；重复到随 N 增长的 dyadic chart 后，其 logarithmic bank cost 须由原更高精度的局部误差支付。现成 `block_bank_card` 只给精确有限基数，不自带该渐近支付。

完整 `MediumAdmissible` 仍包括 U/V、完整 scale 与 moving residue、alpha 一界和粗支撑、beta divisor bound、原四项严格 size tests；完整 analytic estimate 还要同 family 的 `UniformAuxiliarySW` 和未闭合的 uniform signed medium 供应者。原 selector、collision/wall 支付与 h1011 继续 OPEN。

本轮比较：完成整个原解析消费者的剩余成本未知；复用原 slot/support 与 Mathlib 的有限算术链只需一个公开接口和两个必要 private helper；重写较弱系数族、重新证明 P2 alternate-carrier、重做四 gates 或展开 dyadic/SW 框架都没有当前净收益。因此选择实际 target-coprimality 作为下一唯一原必要缺口。

Terminal delta：`S1 / 原 b=3/4 counting root | literal W residue-coprimality | MediumAdmissible 后三组系数条件 → 原 h1011 | before: 当前三系数 target-coprimality 未导出，完整解析及wall/selector义务仍开 | reuse: 原 label exclusions / actualPrimeSlotBox_forall / smallRoughRho_eq_zero_of_not_mem / actualSmallRosserSupport_coprime_target / Nat.coprime_list_prod_left_iff | 本审核仅提供未编译精确候选 | 新有限覆盖0 | after: 验收待父任务，原解析及wall/selector义务仍开 | root closed: no | next: 对这一个实际模块严格编译、公理与直接type/value审核、独立kernel、恢复验收。`
