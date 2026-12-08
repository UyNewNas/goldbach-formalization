# C11：同一原 W 系数族的几何、Medium 与支撑复用检查

基线：`UyNewNas/goldbach-formalization`，commit `b7044b14ba9b7fbe6bfa2d576e5142aa10b3bb4a`，分支 `codex/mainline-c-f072-20261201`。本检查对应 C8/C10 已验收的原 W whole-atom 系数族；没有选择新的策略、自由分组、元组逐点分组或另一套 mesh。

本子任务只读已有源码；后来按主代理明确指示起草一个私有的 literal group gamma 支撑适配器，保存在 `work11/group-support-snippet.lean`。**子任务没有编译、执行远端任务、改写已验收证明或推送。草稿尚无新增形式信用。**

## 结论与唯一必要增量

原 W 的 three-monomial bounds、第三组 small-prime attachment、N 到完整乘积尺度 x 的 rescaling、全部四个严格 Medium 数值测试，已经有同一原 `groups` 的真实供应者。它们不应重做。

当前最小必要增量是把 **C8/C10 那三个实际系数的非零支撑** 连接到同一原 `betaEndpointFactors`：

```text
gamma1(q) ≠ 0  =>  0 < q and q ≤ wp(weight N bP roughUpper) out.left
gamma2(q) ≠ 0  =>  0 < q and q ≤ wp(weight N bP roughUpper) out.middle
rho3(q)   ≠ 0 =>  0 < q and q ≤ N^(nu*epsilon) * wp(weight N bP roughUpper) out.right
```

这是支撑归属和旧 endpoint bound 的连接，不证明新的 monomial、Medium、PP 或全 F086。该连接对任意 endpoint 数据、label word 和 mesh 成立，故能够直接用于 **C10 返回的同一个 mesh**，完全不需要补假设 `hmesh`。

## 冻结稿依据

已读取 `recovery7/research_scope/coefficient-appendix.tex` 第 270–315 行。该处明确要求：第三组独自吸收 common beta；dyadic subdivision 的三个长度满足四个 size tests；原 normalized group convolutions 分开并 one-bounded；标记 multiplicities 保留在外部 scalar；在 N 增长前固定有限 atom/scalar norm。当前增量只补上实际系数支撑到原端点的连接。其后 analytic rough/complementary sequence、phase、spectral、summation errors 的独立义务均未在此处理。

## 已有供应者：无需重新证明

| 实际需要 | 已有声明 / 数据 | 适用范围与必要条件 |
|---|---|---|
| 原 W 三个 monomial | `OriginalWWholeAtomGroups.actual_W_whole_atom_monomials` | 使用原 W `initial`、原输入次序 `input r` 和原 `groups`；需要原 prefix endpoint order、v 非负/反单调/晚于 prefix、rough cube 与 width 条件。 |
| 第三组 beta 吸收与四个 Medium 测试 | `OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold` | 已在同一原 `betaEndpointFactors` 上调用 monomials、`third_attachment_monomials`、原 ε budget、local rescaling，给出三个因子 ≥1 和全部四个严格 `NumericGates`。 |
| 原 slot box 的乘积上界 | `ImbalancedChen.actualPrimeSlotBox_prod_le_upper` | `upper : ι → ℕ`；任意原 occurrence list，允许重复标签。只需每个原 slot 的整数上界。 |
| 任意 mixed prefix/rough slot 的素性与严格实上界 | `mem_roughPrimeFinset`，`finePrimeSet` membership | prefix 上界为 `N^bP(i)`；rough 上界为 `N^bR(labels i)`；保留原 half-open endpoint，不引入 ceiling 因子。 |
| 原 gamma 到原 occurrence coefficient | `P5OriginalWWholeAtomNormalized` 中已证 private `occurrence_set_eq`、`slotBox_map`、`groupBlocks_word`、`raw_coefficient_perm` | 可用 `open private ... from ...` 直接复用。支撑归属并不需要 disjointness；公开 `actual_group_gamma` 把 abs≤1 与 coefficient identity 包在一起才要求 hdis。 |
| 原 small Rosser 的严格 level 支撑 | `ImbalancedChen.actualSmallRosserPlus_active` / `actualSmallRosserMinus_active` | 实际系数非零 ⇒ `d ∈ actualSmallRosserSupport`、`(d:ℝ)<L`、`SmallPrimeSupportedAt w d`。不能只从显示 support membership 推 d<L。 |
| dyadic 支撑、重构和端点下降 | `UniqueHalfOpenDyadicFactors.piece_support`、`active_length_le`、`reconstruct`、`numeric_downward` | fixed half-open `[2^k,2^(k+1))`，下端点 `length k≤Q`；四个数值测试向下单调，不必另引入固定倍数膨胀。此文件源码头仍标 source-only；本子任务未核定它的现成对象/验收状态，不能计作新完成。 |

### Medium 供应者的实际类型

`betaEndpointFactors` 定义是：

```lean
let out := OriginalWWholeAtomGroups.groups N B eta u v A
let w := SelectedRealWholeAtomGroups.weight N u v
(wp w out.left, wp w out.middle, (N : ℝ)^ell * wp w out.right)
```

`exists_actual_W_whole_box_medium_threshold` 在原 common parameter order 下返回统一 `N0`，并对所选 W row、`A = innerQuery x U (zeta n eta)`、`ell = nu0*epsilon`，从原 endpoint 几何条件证明：

```lean
1 ≤ abc.1 ∧ 1 ≤ abc.2.1 ∧ 1 ≤ abc.2.2 ∧
  NumericGates N x U abc.1 abc.2.1 abc.2.2 (sigma n eta)
```

其精确现成 donor：

- source：`work11/runtime-sources/P5OriginalWWholeAtomMediumGates.lean`
- source SHA256：`56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2`
- 父代理取回的 olean SHA256：`0ea6b3a7eb0b264c9290b8afa739e24d83cef057a7bfbfc5a099514308cb3add`
- 绑定信息来源：`work11/runtime-inventory.json`；子任务未另行编译。

### `actualPrimeSlotBox_prod_le_upper` 精确类型

```lean
theorem actualPrimeSlotBox_prod_le_upper {ι : Type*}
    (B : ι → Finset ℕ) (upper : ι → ℕ) (input : List ι)
    (hsize : ∀ i ∈ input, ∀ q ∈ B i, q ≤ upper i) :
    ∀ ps ∈ actualPrimeSlotBox B input,
      ps.prod ≤ (input.map upper).prod
```

整数上界转回原实端点的最小适配：取 `upper i := Nat.floor (weight N bP roughUpper i)`，由原 prime-set membership 给出的严格实上界调用 `Nat.le_floor`；调用上述供应者；再由 `Nat.floor_le` 和 pinned Mathlib 的 `List.prod_map_le_prod_map₀` 得到 **完全原来的** `wp`。不使用 `Nat.ceil`，因此没有未支付的 endpoint 放大。

Mathlib 已核对版本：`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；Lean 工具链为 `leanprover/lean4:v4.33.0-rc1`。所用声明的实际类型：

```lean
List.prod_map_le_prod_map₀ (f g : ι → R)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    (s.map f).prod ≤ (s.map g).prod
```

核对源码保存于 `work11/geometry-sources/Mathlib_Algebra_Order_BigOperators_GroupWithZero_List.lean`，来自 pinned `Mathlib/Algebra/Order/BigOperators/GroupWithZero/List.lean`，blob `86775f08285af694bfc35d74b85f2163526bb6b0`。

## 必须保留的 witness 与 scope 边界

### C8/C10 的 mesh 没有返回 hmesh

已验收 `P5OriginalWWholeAtomGeometry.accepted.lean` 的 `actual_W_halfopen_atom_preconditions` 在内部证明 v 非负、反单调、v≤bP₂、rough cube 条件，然后调用 `actual_W_whole_atom_monomials`，最终只返回 `.1`（Trace），其余 monomial/几何信息并未公开输出。

该 theorem 本身需要：

```lean
((r : ℝ) + 2) * logPrimeMeshStep ... m ≤ delta wPolicy B eta
```

C8/C10 的 existential conclusion 没有返回该条件。不能另从 C7 取一个满足宽度要求的 mesh，然后声称它就是 C10 物理恒等式里的 witness。将来若直接闭合 Medium，应保留或重接同一 witness 的这些条件。**当前非零支撑适配器不依赖它们，故无需改变已验收 C8/C10。**

### 不可直接替换的相似结果

- `actualSmallRoughRho_ne_zero_factors` 已存在，但其类型绑定 `fixedRoughSupport` / `fixedRoughCoefficient`；C8 的第三组是 `R3` / `gamma3`，不能直接当作同一对象。当前 `rho3` 只需从 generic `smallRoughRho` 的非零有限 fibre sum 取一个非零 pair term，再应用原 Rosser active 和原 gamma 支撑即可。
- `actualSmallRosserSupport` 是全 sieve product 的 divisor display，允许 level 以上零系数。必须从 **非零 beta** 调用 active。
- `PresievedFineLabelPrimeBoxes.fixed_group_length` 处理纯 rough `finePrimeSet` 和 `Fin r → Fin 3` 分配；当前 mixed prefix/rough 原列表不应为迁就它而改成另一套自由分组。
- `actualFrozenSelectedPair_group_support`、`Part3ActualWSmallThirdAttachment` 的某些具体 row-4 caller 和 `ActualExtendedThirdDyadicCoverage` 的旧 prefix chart 都不是当前 C8/C10 的原对象。只复用其恰好匹配的 primitive 或已被原 W Medium donor 消费的声明。

## 草稿适配器

`work11/group-support-snippet.lean` 只有一个 private theorem：`actual_group_gamma_support`。

输入是当前原 W 的 literal `labelSet`、`groupBlocks (word.map occurrenceLabel)` 和 `gamma ≠ 0`；输出 `0<q` 及原 `wp` 支撑上界。证明步骤：

1. 复用已证 block-word permutation 与 occurrence-label map，把 gamma 分子转成原 mixed slot-box 的 raw coefficient。
2. 非零计数给出原 product fibre 中一个真实 tuple。
3. 复用 `actualPrimeSlotBox_prime` 得 q>0。
4. 复用整数 slot product 上界，floor 和现成实 list-product 单调性，得到原 wp。

这一步不需要 `hdis`、`htrace`、`hmesh`、N>1 或新的 arithmetic side condition。`smoothWeight * gamma ≠ 0` 对父代理的实际 gamma1/gamma2/gamma3 只需 `mul_ne_zero_iff` 取右项。第三组 beta attachment 由父代理组合。

草稿 SHA256：`8f2571a888feff6d668b748d9941d22c0375f05ee16dbbcc08244bd122fdc237`。源码未编译；根代理负责统一反馈、审计及对象绑定。

## 关键源码指纹

| 文件 | SHA256 |
|---|---|
| `work10/old-sources/P5OriginalWWholeAtomNormalized.lean` | `c8a806e82942e8dda10a2e78ca643b61a76fa645ad31faef16a5c2065aadabbe` |
| `work10/old-sources/P5ActualNormalizedPrimeLabelCoefficient.lean` | `659185c1ab8fc8c940e8df041ab3907833aff9216190c97a1ce0338211c7517a` |
| `work10/old-sources/P5OriginalWWholeAtomCoefficientRegroup.lean` | `872aade7f3749383299fad38ef3cdc15fdfa9a5fc8d129e461708cb3e8a516a2` |
| `work10/old-sources/P5OriginalWWholeAtomGroups.lean` | `321f071e4eace7a1edde55b73e16dcf62471357e87a6ef4daec59ea2378d5f33` |
| `work11/reuse-sources/ActualFrozenSlotCoefficientRegrouping.lean` | `8f609edc91cfc6afb1b1129474277c8972518303aed5f5be511b23a78465c42a` |
| `work11/reuse-sources/P5PresievedFineLabelPrimeBoxes.lean` | `66127301ab77828a1c766d1273b7144db53610101aca5d063cba1a656eb18f32` |
| `work11/reuse-sources/RoughPrimeUniverse.lean` | `3d716d89548e2e453e96c598481db2f62ae1c76e7f092a960e490a4b70688e58` |
| `work11/geometry-sources/ActualSmallRosser.lean` | `0dbcd4e45ededb9edfb601d8249cc554b3e53291985c09557ed2a9f5d4fb2cdf` |
| `work11/geometry-sources/SmallRoughAttachment.lean` | `8f69bb4f62110e54aeb69c371d4767253d8520d9d904e3dc97e578beaedfccba` |
| `work11/geometry-sources/P5UniqueHalfOpenDyadicFactors.lean` | `e9cd584e309c1f9e7c1fc44e33a2c1387bf266b11d7402d77049dfb94a1a5fd0` |
| `work8/c6/downloaded/objects/round/evidence/geometry-donor/P5OriginalWWholeAtomGeometry.accepted.lean` | `eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb` |
| `work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean` | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |

以上源码指纹证明本次阅读对象身份；除父代理提供的 Medium 现成 source/olean 绑定外，子任务不把本地文件存在或源码含 proof body 自动等同于现成对象验收。
