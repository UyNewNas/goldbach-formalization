# C5 定向复用：原 retained rough 的固定 rank / mesh-label 家族

Scope baseline: parent-verified C HEAD `cce2685d5117853afc4d92690a767bda026a6232`. This is a read-only source review and implementation recommendation; no Lean compilation, cache migration, source edit, or acceptance claim is made here.

## 推荐的具体目标

本轮优先证明 **原 `outerCells` 家族上的固定 rank 有限和分解**。每个 retained rough 整数只进入一个原半开 mesh-label word，然后其 `DR` fibre 恰好匹配 C4 已验收的物理 atom 左端。不要再证明 fixed-word 阶乘归一化；C4 已完成这一层。

下列是建议新陈述的精确数学形状，非已编译的新声明。名称可以由根任务决定。`outerCells` 使用 `ImbalancedChen.P5Z.PresievedRoughGateMeshReserve.outerCells`，`finePrimeSet` 使用 `ImbalancedChen.P5Z.PresievedFineLabelPrimeBoxes.finePrimeSet`。

```lean
-- Suggested fixed-rank consumer, not a claimed existing theorem.
{N cap r mesh : ℕ} (hN : 1 < N)
(rho zeta ell : ℝ) (hcut : rho ≤ zeta)
(hL : 1 < (N : ℝ) ^ ell) (F : ℕ → ℝ) :
  let w := (N : ℝ) ^ rho
  let Z := (N : ℝ) ^ zeta
  let L := (N : ℝ) ^ ell
  let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
  let aR := fun k : ℕ => logPrimeMeshPoint rho zeta mesh k
  let bR := fun k : ℕ => logPrimeMeshPoint rho zeta mesh (k + 1)
  let DR := fun J : Fin r → Fin (mesh + 1) =>
    (actualPrimeSlotBox
      (fun k => finePrimeSet N cap w Z (aR k) (bR k))
      (List.ofFn (fun i => (J i).val))).image List.prod
  (∑ d ∈ rough.filter (fun d => d.primeFactors.card = r), F d) =
    ∑ J ∈ outerCells r rho zeta ell mesh,
      ∑ d ∈ rough.filter (fun d => d ∈ DR J), F d
```

这比仅证明抽象 `∃! J` 更贴近现有消费者：右端已经是 C4 的 `rough.filter (fun d => d ∈ DR)`，保留原 retention，且每个 `d` 只数一次。`F` 可取既有物理 `e/t` 有限和中的原 coefficient、原四 smooth 因子、原 rank sign、原 parity beta 与完整模数 squarefree 的乘积；无需为这一重索引改变这些因子。

所需内部唯一归属可以先写为：在 `hd : d ∈ rough` 和 `hr : d.primeFactors.card = r` 下，存在唯一 `J ∈ outerCells r rho zeta ell mesh` 使 `d ∈ DR J`。组合唯一性只用 `Antitone J`；把 `outerCells` 接上时，用已有实际 rough-region 供应者即可。整体只需 `rho ≤ zeta`，包括退化区间时的空 rank 情形。`hL` 用于原 retained point 的上门/region 供应，不是新设的 whole-box retention 假设。

## 候选 1（推荐）：canonical slots + 原半开 mesh + 小型置换适配

### 已有的准确供应者

`ImbalancedChen.P5Z.OriginalPresievedRoughPrimeSlots`，本地 `audit/src/ImbalancedChen/P5OriginalPresievedRoughPrimeSlots.lean`：

```lean
canonicalSlots_descending (N cap : ℕ) (w Z : ℝ) (d : ℕ) :
  (canonicalSlots N cap w Z d).Pairwise (· > ·)

canonicalSlots_prod {N cap d : ℕ} {w Z L : ℝ}
  (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
  (canonicalSlots N cap w Z d).prod = d

canonicalSlots_length {N cap d : ℕ} {w Z L : ℝ}
  (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
  (canonicalSlots N cap w Z d).length = d.primeFactors.card

canonicalSlots_prime_data {N cap d : ℕ} {w Z : ℝ} {p : ℕ}
  (hp : p ∈ canonicalSlots N cap w Z d) :
  Nat.Prime p ∧ ¬p ∣ N ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < Z
```

`ImbalancedChen.P5Z.JointPresievedSlotAffineRealization`，本轮固定 ref 已取至 `work5/reuse-src/P5JointPresievedSlotAffineRealization.lean`：

```lean
slotVector (ps : List ℕ) (i : Fin ps.length) : ℕ := ps[i.val]
ofFn_slotVector (ps : List ℕ) : List.ofFn (slotVector ps) = ps
```

`ImbalancedChen.P5Z.PresievedRoughSmoothCover.retained_rough_point`，本轮固定 ref 已取至 `work5/reuse-src/P5PresievedRoughSmoothCover.lean`：

```lean
retained_rough_point {N cap d : ℕ} (hN : 1 < N)
  (rho zeta ell : ℝ) (hL : 1 < (N : ℝ) ^ ell)
  (hd : d ∈ fixedRoughSupport
    (ordinaryRetainOdd ((N : ℝ) ^ ell)) N cap
    ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta)) :
  let ps := canonicalSlots N cap ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta) d
  let p := slotVector ps
  actualPrimeTupleLog N p ∈
    logPrimeBox (fun _ => rho) (fun _ => zeta) ∩
      roughRegion ps.length ell
```

`ImbalancedChen`，本轮固定 ref 已取至 `work5/reuse-src/LogPrimeBoxMesh.lean`：

```lean
exists_logPrimeMeshCell {d : ℕ} (a b : ℝ) (n : ℕ)
  {x : Fin d → ℝ}
  (hx : x ∈ logPrimeBox (fun _ => a) (fun _ => b)) :
  ∃ j : Fin d → Fin (n + 1), x ∈ logPrimeMeshCell a b n j

logPrimeMeshCell_unique {d n : ℕ} {a b : ℝ} (hab : a ≤ b)
  {j k : Fin d → Fin (n + 1)} {x : Fin d → ℝ}
  (hj : x ∈ logPrimeMeshCell a b n j)
  (hk : x ∈ logPrimeMeshCell a b n k) : j = k

logPrimeMeshPoint_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
  Monotone (logPrimeMeshPoint a b n)
```

`ImbalancedChen.P5Z.PresievedFineLabelPrimeBoxes`，本地 `audit/src/ImbalancedChen/P5PresievedFineLabelPrimeBoxes.lean`：

```lean
fine_box_log_dictionary {ι : Type*} {r N : ℕ} (hN : 1 < N)
  (cap : ℕ) (w Z : ℝ) (a b : ι → ℝ)
  (labels : Fin r → ι) (p : Fin r → ℕ) :
  List.ofFn p ∈ actualPrimeSlotBox
    (fun i => finePrimeSet N cap w Z (a i) (b i))
    (List.ofFn labels) ↔
    (∀ i, p i ∈ roughPrimeFinset N cap w Z) ∧
      actualPrimeTupleLog N p ∈
        logPrimeBox (fun i => a (labels i)) (fun i => b (labels i))

mem_primeSlotBox_ofFn {ι : Type*} (B : ι → Finset ℕ) :
  ∀ {r : ℕ} (labels : Fin r → ι) (p : Fin r → ℕ),
    List.ofFn p ∈ actualPrimeSlotBox B (List.ofFn labels) ↔
      ∀ i, p i ∈ B (labels i)
```

`finePrimeSet_disjoint hN ... hbc` supplies disjointness from literal endpoint separation. For the present mesh and `i < j`, use `logPrimeMeshPoint_mono hcut mesh (Nat.succ_le_of_lt hij)` to supply `bR i ≤ aR j`. This keeps common endpoint primes on their original `[lo, hi)` side.

### 最小证明结构

1. **存在性**：令 `ps := canonicalSlots ... d`，由 `canonicalSlots_length hd` 和 `hr`把 `slotVector ps` 的维数识别为 `r`。`retained_rough_point` 给原 `[rho,zeta)` box 和原 roughRegion。`exists_logPrimeMeshCell` 选一个 `J`；同一个点直接见证 `J ∈ outerCells`。`fine_box_log_dictionary` 给 canonical slots 在这个真实 fine-prime slot box 中，`canonicalSlots_prod` 给 `d ∈ DR J`。
2. **原家族 word 自动弱降**：`J ∈ outerCells` 的 witness `v` 满足 `StrictAnti v`（`roughRegion_dictionary`）。若 `i < k` 却 `J i < J k`，mesh monotonicity 给 `hi(J i) ≤ lo(J k)`，与 `v k < v i` 冲突。因此 `Antitone J`，不把排序交给 caller。
3. **唯一性无需新计数定理**：只在证明内部令 `owner p` 为存在时选择的唯一 `i : Fin (mesh+1)`，满足 `p ∈ B i`，不存在时取 `0`。`finePrimeSet_disjoint` 给 `owner_of_mem`。任意 `d ∈ DR J` 的 raw tuple 可用 `List.ofFnRec` 与 `actualPrimeSlotBox_length` 写成 `List.ofFn q`；`mem_primeSlotBox_ofFn` 和 `owner_of_mem` 给 `(List.ofFn q).map owner = List.ofFn J`。两个同产品 prime tuples 由 `Nat.primeFactorsList_unique` 得 `Perm`，继而 `Perm.map owner` 得两个 label words 的 `Perm`。两个 word 已弱降；使用既有 `List.Perm.eq_of_pairwise`（旧 `ranked_product_unique` 已展示准确调用形状）即可得到逐点 `J = K`。这里 `owner` 只是局部证明值，不需要新增公开框架。
4. **rank 对齐**：对 `d ∈ rough ∩ DR J`，retained support 供应 `Squarefree d`；prime tuple 的 `Nat.primeFactorsList_unique`、`hsf.nodup_primeFactorsList` 与 `actualPrimeSlotBox_length` 得 `d.primeFactors.card = r`。这是 C4 私有 `rough_product_rank` 的同一短桥。C4 的该名字是 `private`，不要引用私有内核名；若不调整公共接口，可把这一步合入本轮 membership proof，而不是另造计数框架。
5. **有限和运输**：交换 `J` 与 `d` 的有限和，按唯一归属使用 `Finset.sum_eq_single`；或使用标准 finite fibre summation。每个 `d` 权重完全保留，**不新增 rank! 或 label factorial**。C4 的 `Mres` 已用于每个 raw Cartesian fibre 内部归一化，这一步只在不同 fibres 之间分区。

可消去的 caller 前提是：额外的 mesh coverage、额外的唯一 label assignment、额外的弱降 word 条件，以及 supplied fibre cardinality。实际保留的前提是原 `hd`、原 mesh 和本轮固定 `r`；它们均未被抽象新 support 替换。`r = 0` 自动包含 `d = 1` 和唯一空 label function。

## 候选 2（不推荐本轮引入）：旧 FineLabel / FineWord 三模块

已完整读到 `work4/reuse-src/ActualPrimeFineLabelSortedSelector.lean`、`ActualPrimeFineWordMultiplicity.lean`、`ActualPrimeFineWordSlotRegrouping.lean`。这是源码复用评估，不把这些本地文件当成本轮已经绑定的 donor 对象。

最强适用声明如下（均在 `ImbalancedChen` namespace）：

```lean
actualPrimeFineLabelBlocks_sort_of_subset {N : ℕ} (hN : 1 ≤ N)
  {τ : ℝ} (hτ : 0 ≤ τ) (B : ℕ → Finset ℕ)
  (hsub : ∀ j, B j ⊆ actualPrimeFineLabelFinset N τ j) :
  ∀ blocks : List (ℕ × ℕ),
    blocks.Pairwise (fun b c => c.1 < b.1) →
    ∀ ps ∈ actualPrimeSlotBox B (actualPrimeLabelBlocksWord blocks),
      ∃ qs ∈ actualPrimeSlotBox B (actualPrimeLabelBlocksWord blocks),
        qs.Perm ps ∧ qs.SortedGE

actualPrimeFineWord_literal_multiplicity {N : ℕ} (hN : 1 ≤ N)
  {τ : ℝ} (hτ : 0 ≤ τ) (input : List ℕ)
  (horder : input.Pairwise (· ≥ ·)) (n : ℕ) :
  (if Squarefree n then (actualPrimeTupleCoefficient
      (actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input) n : ℝ)
    else 0) =
    (actualPrimeFineWordMultiplicity input : ℝ) *
      (if n ∈ ((actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input)
        .filter List.SortedGT).image List.prod then 1 else 0)

actualPrimeFineWord_original_scalar {N : ℕ} (hN : 1 ≤ N)
  {τ : ℝ} (hτ : 0 ≤ τ) (input : List ℕ)
  (horder : input.Pairwise (· ≥ ·))
  (r : ℕ) (c : ℝ) (H : ℕ → ℝ) :
  (c / (actualPrimeFineWordMultiplicity input : ℝ)) *
      (∑ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input,
        (ArithmeticFunction.moebius (r * ps.prod) : ℝ) * H ps.prod) =
    c * ∑ n ∈ ((actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input)
      .filter List.SortedGT).image List.prod,
        (ArithmeticFunction.moebius (r * n) : ℝ) * H n
```

`actualPrimeFineLabelSortedTuples_product_injective` 只给**同一** `blocks` carrier 内产品注入。`actualPrimeFineWord_sameSlots_original_scalar` 进一步在 `input := p 0 :: p 1 :: p 2 :: tail` 与旧 `actualFrozenSelectedPairSlots D A yz upper p tail` 上重组为三组 normalized coefficients，假设仍有原 `horder`。它不是当前 W 四 prefix/真实 rough mesh 的全家族唯一对应声明。

这些 API 的实际收益是免去 fixed-word run-length decomposition、literal `∏ count!` 或同一 box 内 sorting-preserves-membership 的 caller 前提。C4 已用已验收的 generic disjoint-label μ-fibre 做完对应归一化。当前网格是平移后的 `[rho,zeta)` 分割；旧 `actualPrimeFineLabelFinset N τ j` 是 `[N^(τ*j),N^(τ*(j+1)))`，不能把二者直接 `rfl/simpa` 识别。即使借 `_of_subset` 保留 rough cutoffs，仍须证明原 mesh 到旧网格的索引适配和跨 word 唯一性。本轮引用这组供应者会增加依赖/接口适配，不能减少真正缺失的主证明。

## 候选 3（边界供应）：原 canonical tail 与 rank，不先闭合全 rank

`work4/reuse-src/P5OriginalPresievedWCanonicalTail.lean` 中：

```lean
ImbalancedChen.P5Z.OriginalPresievedWCanonicalTail.canonical_rough_tail_data
  {N cap d : ℕ} {w Z L : ℝ} (hL : 1 < L) (hwZ : w ≤ Z)
  (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
  actualDwellSupport L (canonicalSlots N cap w Z d) ∧
    (canonicalSlots N cap w Z d).prod = d ∧
    ∀ p ∈ canonicalSlots N cap w Z d, Nat.Prime p ∧ (p : ℝ) < Z
```

同 namespace 的 `canonical_slots_eq_native_residual hd` 给 `canonicalSlots ... d = residualPrimes d`。这可消去“canonical tail 另附 D-well”的假设，保持小 beta integer 不进入 rough tail，但不提供全 label-family 分区。

`ImbalancedChen.P5Z.OriginalPresievedRoughSlotCoefficient.ranked_product_unique` 的精确输入是 `hd`、`hps : ps ∈ rankedOrderedSlots R N cap w Z L` 与 `hprod : ps.prod = d`，输出 `ps = canonicalSlots ... d`。该 carrier 包含 `Pairwise (· > ·)` 和原 upper gates；不应为每个原 raw Cartesian tuple 先假设这些条件。推荐方案只复用其短证明里已有的 unique factorization / pairwise-permutation 方法。

已有 `ImbalancedChen.P5Z.OriginalPresievedRoughRank.actual_rough_rank_bound` 的 `ht` 是原 `t ∈ tuples n N E`，且 `D/Z` 来自这个原 tuple；不能把它直接用于 C4 独立 frozen prefix carrier。当前固定 rank 分解完全不需要这一步。

如果后续获准接全 rank，已有 `canonicalSlots_original_upper_gates hL hd` 与 `canonicalSlots_prod hd` 给严格 `d < L`。在真实 `L = N^ell`、`w = N^rho`、`rho > 0` 下，旧 `P4ASpliceDifferenceLowerModulus.retained_pow_primeFactors_card_le` 给 `N^(rho * card) ≤ d`，因此可以用既有 rpow 单调及 `Nat.le_floor_iff` 推出 `card ≤ floor(ell/rho)`。这是一个短的 frozen-row 适配，`ell/rho` 在 N 之前固定。要恢复旧 `rankBound nu epsilon = floor((5/8)/(nu*epsilon^2))` 的**同一**上界，还需从选中 row 的实际 `physicalResidual` 推出对应原常数界；本检索没有把这项前提宣称已消去。

## 与本轮消费者和验收边界的对应

- 优先实现候选 1 的原 fixed-rank 有限和；本轮不需要引入候选 2 的额外 donor，也不需要再做 multinomial 计数。
- 原 `outerCells` 是“与原 roughRegion 有交”的全部 cells；因此保留 crossing cells。唯一归属不把 `outerCells` 误改成 `innerCells`，也不要求整个 Cartesian box 都 retained。
- 右端每个 atom 保留 `rough ∩ DR_J`，恰是 C4 `ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.actual_outerSigma_fixed_atom_W` 的物理 rough carrier。对 C4 的实际 `outerSigma`、原 parity beta、原四 smooth 因子和完整模数 squarefree，只做有限和重索引即可。
- C4 的每个 W atom 仍要求它原有的 `htrace` 和 alphabet disjointness。`outerCells` membership **不自动供应 W trace**。本轮的 exact physical family partition 不应被报告为整个 family 已有 W completion、distribution、SW、signed PP 或全部 h1011 结束。
- 这里列出的新 proof adapters 尚未编译；所有新的 strict / axioms / kernel / cache 接受结论由根任务的实际 receipts 负责。

## 实际草案交接

已按根任务后续授权，将方案实现到 `work5/src/ImbalancedChen/P5OriginalWPhysicalAtomFamily.lean`。草案只导入 C4 `P5OriginalWPhysicalAtomNormalization` 和现有 `P5PresievedRoughGateMeshReserve`；没有导入缺对象的 `P5PresievedRoughSmoothCover`。上文 `retained_rough_point` 的实际局部适配改为复用 `JointPresievedSlotAffineRealization.retained_slots_log_region`，加 canonical prime 数据和 log/rpow 字典。这保留同一数学内容与 `rho ≤ zeta`。

首次交接版本为 262 行，SHA-256 `c05b68e360b447b7e6043eea322d3e8048bf96891e820bf9eb3c0fdd0062291c`。包含唯一必要的 `meshRoughProducts` 定义、两个 private helpers、`retained_mesh_ownership` 和 `retained_fixed_rank_mesh_sum`。没有 `sorry`、`admit` 或新 `axiom`。根任务已接管该 Lean 文件；此处只记录交接草案，不宣称其 strict 编译通过，也不限制根任务随后修正 proof API 的最终版本。
