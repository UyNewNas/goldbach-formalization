import ImbalancedChen.P3BAll16ComputedSelectedEndpoints
import ImbalancedChen.P5OriginalJointPresievedArithmeticSupport

/-! F043 `coef:tensor-identity`: partition the actual C marked modulus
sum by its certified whole-cell owners. The finite complement carries
exactly the remaining original coefficients. -/

namespace ImbalancedChen.P5Z.All16MarkedCommonFineSource
noncomputable section
open Classical Finset Set
open scoped BigOperators
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open OriginalOrdinaryPresievedSigma OriginalOrdinaryCommonBetaModel
open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters OriginalJointCommonBetaModel
open OriginalJointPresievedArithmeticSupport
open PresievedRoughGateMeshReserve ActualInnerMeshSeparatedGamma All16InnerCartesianDictionary All16FineMeshGateScalar
open All16MarkedFineScalarBudget All16ComputedWholeWordAssignment
open private tuplesInCell cellMark cell_mark_data physical_residual_word
  from ImbalancedChen.P3BAll16WholeCellPP
set_option autoImplicit false

/-- A rank, its original coarse owner, and both half-open fine labels. -/
abbrev RankedWholeKey (n m : ℕ) := Σ r : ℕ, Key n m r

/-- Only the original whole-cell certificates are used to select cells. -/
def certifiedWholeKeys (n m R : ℕ) (eta : ℚ) (omega : ℝ)
    (M : Set (ℝ × ℝ)) : Finset (RankedWholeKey n m) :=
  (range (R+1)).sigma fun r => univ.filter (fun k : Key n m r =>
    WholeCell eta omega M k.1 k.2.1 k.2.2)

def rankedWholeModuli {n m : ℕ} (N : ℕ) (eta : ℚ) (omega : ℝ)
    (k : RankedWholeKey n m) : Finset ℕ :=
  wholeCellModuli N eta omega k.2.1 k.2.2.1 k.2.2.2

private theorem mem_certifiedWholeKeys {n m R : ℕ} {eta : ℚ} {omega : ℝ} {M : Set (ℝ × ℝ)}
    {k : RankedWholeKey n m} :
    k ∈ certifiedWholeKeys n m R eta omega M ↔
    k.1 ≤ R ∧ WholeCell eta omega M k.2.1 k.2.2.1 k.2.2.2 := by
  rw [certifiedWholeKeys, mem_sigma]
  simp only [Finset.mem_range, Nat.lt_succ_iff, mem_filter, Finset.mem_univ, true_and]

private theorem rankedWhole_modulus_unique {n m N : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {omega : ℝ} {M : Set (ℝ × ℝ)}
    (hw : ∀ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N (nativeMask M N),
      (N : ℝ)^omega ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
    {k l : RankedWholeKey n m}
    (hk : WholeCell eta omega M k.2.1 k.2.2.1 k.2.2.2)
    (hl : WholeCell eta omega M l.2.1 l.2.2.1 l.2.2.2)
    {q : ℕ} (hqk : q ∈ rankedWholeModuli N eta omega k)
    (hql : q ∈ rankedWholeModuli N eta omega l) : k = l := by
  obtain ⟨r,c,a,j⟩ := k
  obtain ⟨s,b,u,v⟩ := l
  obtain ⟨x,hx,hxq⟩ := mem_image.mp hqk
  obtain ⟨y,hy,hyq⟩ := mem_image.mp hql
  obtain ⟨hxm,hxr,_⟩ := cell_mark_data hN heta (L := 1) hk x hx
  obtain ⟨hym,hyr,_⟩ := cell_mark_data hN heta (L := 1) hl y hy
  have hmark := joint_modulus_injective hN heta (nativeMask M N) hw hxm hym (hxq.trans hyq.symm)
  have hp : x.2.1 = y.2.1 := by
    simpa only [cellMark, slots_pack] using congrArg (fun z : Mark => slots z.1) hmark
  have hRow : x.1 * (List.ofFn x.2.2).prod = y.1 * (List.ofFn y.2.2).prod :=
    congrArg (fun z : Mark => z.2) hmark
  have hD := smallRough_factorization_unique (d := (x.1,(List.ofFn x.2.2).prod))
    (e := (y.1,(List.ofFn y.2.2).prod))
    (actualSmallRosserSupport_smallPrimeSupportedAt N (cellCap n N eta c) ((N : ℝ)^omega)
      (mem_product.mp hx).1)
    (fixedRoughSupport_roughPrimeSupportedAt (ordinaryRetainOdd ((N : ℝ)^cellEll n eta c))
      N (cellCap n N eta c) ((N : ℝ)^omega) (cellZ n N eta c) hxr)
    (actualSmallRosserSupport_smallPrimeSupportedAt N (cellCap n N eta b) ((N : ℝ)^omega)
      (mem_product.mp hy).1)
    (fixedRoughSupport_roughPrimeSupportedAt (ordinaryRetainOdd ((N : ℝ)^cellEll n eta b))
      N (cellCap n N eta b) ((N : ℝ)^omega) (cellZ n N eta b) hyr)
    hRow
  have hxp := (mem_product.mp (mem_product.mp hx).2).1
  have hyp := (mem_product.mp (mem_product.mp hy).2).1
  have hxs := (mem_product.mp (mem_product.mp hx).2).2
  have hys := (mem_product.mp (mem_product.mp hy).2).2
  obtain ⟨hxSort,hxPr,_⟩ := physical_residual_word hN hk hxs
  obtain ⟨hySort,hyPr,_⟩ := physical_residual_word hN hl hys
  have hperm : (List.ofFn x.2.2).Perm (List.ofFn y.2.2) := by
    exact (Nat.primeFactorsList_unique rfl (fun p hp => mem_roughPrimeUniverse_prime (hxPr p hp))).trans
      (Nat.primeFactorsList_unique (congrArg Prod.snd hD).symm
        (fun p hp => mem_roughPrimeUniverse_prime (hyPr p hp))).symm
  have hrs : r = s := by simpa only [List.length_ofFn] using hperm.length_eq
  subst s
  have hrough := List.ofFn_injective (hperm.eq_of_sortedGE
    (hxSort.imp (fun hh => hh.le)).sortedGE (hySort.imp (fun hh => hh.le)).sortedGE)
  have hcb : c = b := (whole_prefix_owner hN hk hxp).symm.trans
    ((congrArg (fun p => U1011OriginalFifteenNativeGridCells.owner n (coordinates N (pack p))) hp).trans
      (whole_prefix_owner hN hl hyp))
  have hau : a = u := logPrimeMeshCell_unique (by norm_num) (vectors_log_cell hN hxp)
    (hp.symm ▸ vectors_log_cell hN hyp)
  have hjv : j = v := logPrimeMeshCell_unique (by norm_num) (vectors_log_cell hN hxs)
    (hrough.symm ▸ vectors_log_cell hN hys)
  subst b u v
  rfl

/-- The original physical signed modulus sum is the disjoint sum over
the certified whole cells and its exact complement. A caller's original
modulus restriction is applied after whole-cell ownership. -/
theorem certified_wholeCells_partition_signed_error {n m R N : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {nu eps : ℝ}
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    (M : Set (ℝ × ℝ)) (keep : ℕ → Prop) [DecidablePred keep] (H : ℕ → ℂ) :
    let omega := nu*eps^2
    let w := (N : ℝ)^omega
    let L := (N : ℝ)^(nu*eps)
    let Q := (jointSupport n N eta w (nativeMask M N)).filter keep
    let rho := jointPresievedSigma n N eta w L (nativeMask M N)
    let keys := certifiedWholeKeys n m R eta omega M
    let Qcell := fun k => (rankedWholeModuli N eta omega k).filter keep
    let Rest := Q \ keys.biUnion Qcell
    (∑ q ∈ Q, (rho q : ℂ)*H q) =
      (∑ k ∈ keys, ∑ q ∈ Qcell k, (rho q : ℂ)*H q) + ∑ q ∈ Rest, (rho q : ℂ)*H q := by
  intro omega w L Q rho keys Qcell Rest
  have hw (t : Four) (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (nativeMask M N)) : w ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta t :=
    (parameters_on_joint_row hN heta hnu heps he ht).1
  have hsubset : keys.biUnion Qcell ⊆ Q := by
    intro q hq
    obtain ⟨k,hk,hcell⟩ := mem_biUnion.mp hq
    obtain ⟨hmod,hkeep⟩ := mem_filter.mp hcell
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmod
    exact mem_filter.mpr ⟨mem_image.mpr ⟨cellMark x,
      (cell_mark_data hN heta (L := L) (mem_certifiedWholeKeys.mp hk).2 x hx).1,rfl⟩,hkeep⟩
  have hdisj : (keys : Set (RankedWholeKey n m)).PairwiseDisjoint Qcell := by
    intro k hk l hl hne
    change Disjoint (Qcell k) (Qcell l)
    rw [Finset.disjoint_left]
    intro q hqk hql
    exact hne (rankedWhole_modulus_unique hN heta hw (mem_certifiedWholeKeys.mp hk).2
      (mem_certifiedWholeKeys.mp hl).2 (mem_filter.mp hqk).1 (mem_filter.mp hql).1)
  rw [←Finset.sum_biUnion hdisj, add_comm]
  exact (Finset.sum_sdiff hsubset).symm

open PresievedRoughSlotAffineGates PresievedFineLabelPrimeBoxes JointPresievedSlotAffineRealization
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

/-- The uncovered original marks lie within one fine-mesh step of a
marked face, an original affine rough gate, or a cutoff face. The
marked complement includes the actual paired deletion region. -/
def actualWholeCellBoundary {n r : ℕ} (eta : ℚ) (omega : ℝ) (M : Set (ℝ × ℝ))
    (m : ℕ) (c : CoarseGrid n) (x : Fin 4 → ℝ) (y : Fin r → ℝ) : Prop :=
  let Δ := logPrimeMeshStep 0 1 m
  (∃ v, ‖x-v‖ ≤ Δ ∧ ¬ prefixGeometry M v) ∨
  (∃ i : Fin 4,
    x i - ((U1011OriginalFifteenNativeGridCells.gridBox n c).lo i : ℝ) ≤ Δ ∨
      ((U1011OriginalFifteenNativeGridCells.gridBox n c).hi i : ℝ) - x i ≤ Δ) ∨
  (∃ g : GateSlot r, row g ≠ 0 ∧
    |row g y - offset (cellEll n eta c) g| ≤ ‖row g‖*Δ) ∨
  (∃ i : Fin r, y i-omega ≤ Δ ∨ cellZeta n eta c-y i ≤ Δ) ∨
  ∃ i : Fin 4, x i-cellZeta n eta c ≤ Δ

private theorem same_fine_cell_distance {r m : ℕ} {j : Grid r m}
    {x y : Fin r → ℝ} (hx : x ∈ cell 0 1 m j) (hy : y ∈ cell 0 1 m j) :
    ‖x-y‖ ≤ logPrimeMeshStep 0 1 m := by
  apply (pi_norm_le_iff_of_nonneg (logPrimeMeshStep_pos (by norm_num : (0 : ℝ) < 1) m).le).mpr
  intro i
  have hxi := mem_logPrimeMeshCell.mp hx i
  have hyi := mem_logPrimeMeshCell.mp hy i
  have hstep := logPrimeMeshHi_eq_lo_add_step 0 1 m j i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [hxi.1,hyi.2,hstep],by linarith only [hxi.2,hyi.1,hstep]⟩

private theorem point_inside_or_boundary {n m r : ℕ} {eta : ℚ} {omega : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    {x : Fin 4 → ℝ} {y : Fin r → ℝ}
    (htag : U1011OriginalSixteenStaticCellWinner.chosenTag
      (U1011OriginalFifteenNativeGridCells.gridBox n c) ≠ 0)
    (hx : x ∈ cell 0 1 m a) (hy : y ∈ cell 0 1 m j)
    (hR : y ∈ roughRegion r (cellEll n eta c)) :
    WholeCell eta omega M c a j ∨ actualWholeCellBoundary eta omega M m c x y := by
  by_cases hB : actualWholeCellBoundary eta omega M m c x y
  · exact Or.inr hB
  left
  have hNo (v : Fin 4 → ℝ) (hv : v ∈ cell 0 1 m a) :
      ∀ i, |x i-v i| ≤ logPrimeMeshStep 0 1 m := by
    intro i
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      ((pi_norm_le_iff_of_nonneg (logPrimeMeshStep_pos (by norm_num : (0 : ℝ) < 1) m).le).mp
        (same_fine_cell_distance hx hv) i)
  refine ⟨htag,?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    by_contra hn
    exact hB (Or.inl ⟨v,same_fine_cell_distance hx hv,hn⟩)
  · intro v hv
    apply mem_logPrimeMeshCell.mpr
    intro i
    rw [←U1011OriginalFifteenNativeGridCells.cast_grid_lo,←U1011OriginalFifteenNativeGridCells.cast_grid_hi]
    have hg := abs_le.mp (hNo v hv i)
    have hh : ¬ (x i-((U1011OriginalFifteenNativeGridCells.gridBox n c).lo i : ℝ) ≤
        logPrimeMeshStep 0 1 m ∨ ((U1011OriginalFifteenNativeGridCells.gridBox n c).hi i : ℝ)-x i ≤
        logPrimeMeshStep 0 1 m) := fun h => hB (Or.inr (Or.inl ⟨i,h⟩))
    push Not at hh
    exact ⟨by linarith only [hh.1,hg.2],by linarith only [hh.2,hg.1]⟩
  · apply mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro v hv g
    by_contra hg
    have hRow : row g ≠ 0 := by
      intro hz
      exact hg (by simpa only [hz,zero_apply] using hR g)
    have hOp := (row g).le_opNorm (y-v)
    rw [map_sub,Real.norm_eq_abs] at hOp
    have hOsc := hOp.trans (mul_le_mul_of_nonneg_left
      (same_fine_cell_distance hy hv) (norm_nonneg _))
    have hgood := hR g
    have hbad := le_of_not_gt hg
    exact hB (Or.inr (Or.inr (Or.inl ⟨g,hRow,
      abs_le.mpr ⟨by linarith only [(abs_le.mp hOsc).1,hbad],
        by linarith only [hgood,mul_nonneg (norm_nonneg (row g)) (logPrimeMeshStep_pos (by norm_num : (0 : ℝ) < 1) m).le]⟩⟩)))
  · intro i
    by_contra hh
    have hyi := (mem_logPrimeMeshCell.mp hy i).2
    have hstep := logPrimeMeshHi_eq_lo_add_step 0 1 m j i
    exact hB (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,Or.inl (by linarith only [hyi,hstep,lt_of_not_ge hh])⟩))))
  · intro i
    by_contra hh
    have hyi := (mem_logPrimeMeshCell.mp hy i).1
    have hstep := logPrimeMeshHi_eq_lo_add_step 0 1 m j i
    exact hB (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,Or.inr (by linarith only [hyi,hstep,lt_of_not_ge hh])⟩))))
  · intro i
    by_contra hh
    have hxi := (mem_logPrimeMeshCell.mp hx i).2
    have hstep := logPrimeMeshHi_eq_lo_add_step 0 1 m a i
    exact hB (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,by linarith only [hxi,hstep,lt_of_not_ge hh]⟩))))

private theorem common_vectors_at_label {N r m : ℕ} (hN : 1 < N)
    {a : Grid r m} {p : Fin r → ℕ} (hp : ∀ i, p i ∈ chenAdditivePrimeCarrier N)
    (ha : actualPrimeTupleLog N p ∈ cell 0 1 m a) : p ∈ commonVectors N m r a := by
  apply (vectors_list_iff a p).mpr
  apply (mesh_box_dictionary (cap := N) hN 1 N a p).mpr
  refine ⟨?_,ha⟩
  intro i
  obtain ⟨hi,hp',hcop⟩ := mem_chenAdditivePrimeCarrier.mp (hp i)
  exact mem_roughPrimeFinset.mpr ⟨hi,hp',
    hp'.coprime_iff_not_dvd.mp hcop,by exact_mod_cast hp'.pos,by exact_mod_cast hi⟩

private theorem actual_prime_vector_logs_in_unit {r N : ℕ} (hN : 1 < N)
    (p : Fin r → ℕ) (hp : ∀ i, p i ∈ chenAdditivePrimeCarrier N) :
    actualPrimeTupleLog N p ∈ logPrimeBox (fun _ => 0) (fun _ => 1) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  apply mem_logPrimeBox.mpr
  intro i
  obtain ⟨hi,hpi,_⟩ := mem_chenAdditivePrimeCarrier.mp (hp i)
  have hh := actualPrimeTupleLog_rpow hN p (fun i => (mem_chenAdditivePrimeCarrier.mp (hp i)).2.1.pos) i
  constructor
  · apply (Real.rpow_le_rpow_left_iff hn).mp
    rw [Real.rpow_zero,hh]
    exact_mod_cast hpi.pos
  · apply (Real.rpow_lt_rpow_left_iff hn).mp
    rw [Real.rpow_one,hh]
    exact_mod_cast hi

/-- Each active modulus left by the certified-cell sum is localized to an
actual mesh face. Its original four marks and its retained descending
rough slots are derived from the original coefficient, including rank
zero. The small beta factor is unchanged and outside the slot vector. -/
theorem active_whole_cell_remainder_near_faces {n m N q : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {nu eps : ℝ}
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    (M : Set (ℝ × ℝ))
    (hActive : jointPresievedSigma n N eta ((N : ℝ)^(nu*eps^2)) ((N : ℝ)^(nu*eps))
      (nativeMask M N) q ≠ 0)
    (hRest : q ∉ (certifiedWholeKeys n m ⌊(5/8 : ℝ)/(nu*eps^2)⌋₊ eta (nu*eps^2) M).biUnion
      (rankedWholeModuli N eta (nu*eps^2))) :
    ∃ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N (nativeMask M N),
      ∃ e : ℕ, ∃ ps : List ℕ,
        q = fullPrefix t*(e*ps.prod) ∧
        e ∈ actualSmallRosserSupport N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
          ((N : ℝ)^(nu*eps^2)) ∧ (e : ℝ) < (N : ℝ)^(nu*eps) ∧
        ps.length ≤ ⌊(5/8 : ℝ)/(nu*eps^2)⌋₊ ∧ ps.Pairwise (· > ·) ∧
        (∀ p ∈ ps, p.Prime ∧ ¬ p ∣ N ∧ (N : ℝ)^(nu*eps^2) ≤ (p : ℝ) ∧
          (p : ℝ) < U1011OriginalSixteenJointNearCapCompiler.Z n N eta t) ∧
        prefixGeometry M (coordinates N t) ∧
        actualWholeCellBoundary eta (nu*eps^2) M m
          (U1011OriginalFifteenNativeGridCells.owner n (coordinates N t))
          (coordinates N t) (actualPrimeTupleLog N (slotVector ps)) := by
  let omega := nu*eps^2
  let w := (N : ℝ)^omega
  let L := (N : ℝ)^(nu*eps)
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  let Q := jointSupport n N eta w (nativeMask M N)
  have hq : q ∈ Q := by
    by_contra h
    exact hActive (jointSigma_zero_off_support n N eta w L (nativeMask M N) h)
  have hw (t : Four) (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (nativeMask M N)) : w ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta t :=
    (parameters_on_joint_row hN heta hnu heps he ht).1
  obtain ⟨mark,hm,hqmark⟩ := mem_image.mp hq
  obtain ⟨t,s⟩ := mark
  have ht := (mem_sigma.mp hm).1
  have hJoint := (mem_filter.mp ht).1
  have hRow : rowCoefficient n N eta w L t s ≠ 0 := by
    rw [←jointSigma_eq_row hN heta hw hm,hqmark]
    exact hActive
  let c := U1011OriginalFifteenNativeGridCells.owner n (coordinates N t)
  let Z := cellZ n N eta c
  let cap := cellCap n N eta c
  let D := (N : ℝ)^cellEll n eta c
  have hZ : U1011OriginalSixteenJointNearCapCompiler.Z n N eta t = Z := rfl
  have hD : U1011OriginalSixteenJointNearCapCompiler.D n N eta t = D := rfl
  have hLeg := U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht
  have hD1 : 1 < D := hD ▸ hLeg.2.1
  rw [rowCoefficient,hZ,hD] at hRow
  obtain ⟨e,heSmall,d,hd,hs,heL,hdNZ⟩ :=
    actualSmallRoughRho_ne_zero_factors (ordinaryRetainOdd D) N cap w Z L hRow
  obtain ⟨leaf,hLeaf,hProd⟩ := (mem_oddFirstExitRetainedModuli (ordinaryRetainOdd D)
    (fun _ => 1) (roughPrimeUniverse N cap w Z) d).mp hd
  let ps := leaf.selected.reverse
  let p := slotVector ps
  let x := coordinates N t
  let y := actualPrimeTupleLog N p
  have hProd' : ps.prod = d := by simpa only [ps,List.prod_reverse] using hProd
  have hSub : List.Sublist ps (roughPrimeUniverse N cap w Z) :=
    mem_oddFirstExitRetainedLeaves_selected_reverse_sublist _ _ _ _ hLeaf
  have hDesc : ps.Pairwise (· > ·) := (roughPrimeUniverse_pairwise_gt N cap w Z).sublist hSub
  have hPr (p : ℕ) (hp : p ∈ ps) : p.Prime ∧ ¬ p ∣ N ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < Z :=
    (mem_roughPrimeUniverse.mp (hSub.subset hp)).2
  have hqFull : q = fullPrefix t*(e*ps.prod) := by
    have h := hqmark.symm
    change q = fullPrefix t*s at h
    rw [hs,←hProd'] at h
    exact h
  have hqData := actual_joint_arithmetic_support hN heta hnu heps he (nativeMask M N) hActive
  have hqN : (q : ℝ) < N := calc
    _ < (N : ℝ)^(153/256 : ℝ) := hqData.2.2.2.2
    _ ≤ (N : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
    _ = _ := Real.rpow_one _
  have hdq : d ∣ q := by
    rw [hqFull,hProd']
    exact ⟨fullPrefix t*e,by ring⟩
  have hdq' : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hqData.1 hdq
  have hLower := List.prod_map_le_prod_map₀ (fun _ : ℕ => w) (fun v : ℕ => (v : ℝ))
    (fun _ _ => Real.rpow_nonneg hn0.le _) (fun v hv => (hPr v hv).2.2.1)
  have hLen : ps.length ≤ ⌊(5/8 : ℝ)/omega⌋₊ := by
    have hh : (N : ℝ)^(omega*(ps.length : ℝ)) ≤ (N : ℝ)^(5/8 : ℝ) := by
      rw [Real.rpow_mul hn0.le,Real.rpow_natCast]
      have hpw : w^ps.length ≤ (d : ℝ) := by
        simpa only [List.map_const',List.prod_replicate,actualNatList_cast_prod,hProd'] using hLower
      exact hpw.trans (hdq'.trans (hqData.2.2.2.2.le.trans
        (Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num))))
    have homega : 0 < omega := by dsimp [omega]; positivity
    exact Nat.le_floor ((le_div_iff₀ homega).mpr (by
      simpa only [mul_comm] using (Real.rpow_le_rpow_left_iff hn).mp hh))
  have hxCarrier (i : Fin 4) := slots_carrier hJoint i
  have hyCarrier (i : Fin ps.length) : p i ∈ chenAdditivePrimeCarrier N := by
    have hi := hPr (p i) (List.getElem_mem i.isLt)
    have hpi : p i ∣ d := by rw [←hProd']; exact List.dvd_prod (List.getElem_mem i.isLt)
    have hpiN : (p i : ℝ) < N :=
      ((Nat.cast_le.mpr (Nat.le_of_dvd hqData.1 (hpi.trans hdq))) : (p i : ℝ) ≤ q).trans_lt hqN
    exact mem_chenAdditivePrimeCarrier.mpr ⟨by exact_mod_cast hpiN,hi.1,hi.1.coprime_iff_not_dvd.mpr hi.2.1⟩
  obtain ⟨a,hx⟩ := exists_logPrimeMeshCell 0 1 m (actual_prime_vector_logs_in_unit hN (slots t) hxCarrier)
  obtain ⟨j,hy⟩ := exists_logPrimeMeshCell 0 1 m (actual_prime_vector_logs_in_unit hN p hyCarrier)
  have hu := upperWeight_active (by rwa [ordinary_rough_coefficient N cap w Z D hD1 d] at hdNZ)
  have hpf : d.primeFactors = ps.reverse.toFinset := by
    rw [show ps.reverse = leaf.selected by simp [ps],←hProd]
    exact mem_oddFirstExitRetainedLeaves_primeFactors_selectedProd _ _ _
      (roughPrimeUniverse_nodup N cap w Z) (fun _ hp => mem_roughPrimeUniverse_prime hp) leaf hLeaf
  have hAd : ordinaryRosserPrefixAdmissible false D ps.reverse := by
    change (ps.reverse.prod : ℝ) < D ∧ UpperAdmissibleSet D ps.reverse.toFinset
    rw [List.prod_reverse,hProd',←hpf]
    exact ⟨hu.2.1,hu.2.2⟩
  have hpairs : (List.ofFn p).Pairwise (· > ·) := by rw [ofFn_slotVector]; exact hDesc
  have ho : StrictAnti p := fun _ _ hij => List.pairwise_ofFn.mp hpairs hij
  have hpos : ∀ i, 0 < p i := fun i => (mem_chenAdditivePrimeCarrier.mp (hyCarrier i)).2.1.pos
  have hR : y ∈ roughRegion ps.length (cellEll n eta c) := (roughRegion_dictionary _ _).mpr
    ⟨(original_upper_prefix_iff_log hN _ p hpos ho).mp (by rwa [ofFn_slotVector]),
      (actualPrimeTupleLog_strictAnti_iff hN p hpos).mpr ho⟩
  have htag : U1011OriginalSixteenStaticCellWinner.chosenTag
      (U1011OriginalFifteenNativeGridCells.gridBox n c) ≠ 0 := (mem_filter.mp ht).2
  have hPrefix : prefixGeometry M x := by
    obtain ⟨hA,hMid,hHigh,hMask⟩ := joint_band_and_mask hJoint
    have hpw (i : Fin 4) : (N : ℝ)^(x i) = (slots t i : ℝ) :=
      actualPrimeTupleLog_rpow hN (slots t) (slots_pos hJoint) i
    refine ⟨?_,?_,?_,(actualPrimeTupleLog_strictAnti_iff hN (slots t)
      (slots_pos hJoint)).mpr (slots_strictAnti hJoint),?_⟩
    · apply (Real.rpow_le_rpow_left_iff hn).mp
      rw [hpw]
      exact hA
    · apply (Real.rpow_lt_rpow_left_iff hn).mp
      rw [hpw]
      exact hMid
    · apply (Real.rpow_lt_rpow_left_iff hn).mp
      rw [hpw]
      exact hHigh
    · rcases hMask with h | h
      · left
        apply (Real.rpow_lt_rpow_left_iff hn).mp
        rw [hpw]
        exact h
      · exact Or.inr h
  refine ⟨t,ht,e,ps,hqFull,?_,heL,hLen,hDesc,?_,hPrefix,?_⟩
  · rw [hZ]
    exact heSmall
  · simpa only [hZ] using hPr
  · rcases point_inside_or_boundary htag hx hy hR with hc | hc
    · exfalso
      apply hRest
      let k : RankedWholeKey n m := ⟨ps.length,c,a,j⟩
      apply mem_biUnion.mpr
      refine ⟨k,mem_certifiedWholeKeys.mpr ⟨hLen,hc⟩,?_⟩
      apply mem_image.mpr
      refine ⟨(e,slots t,p),mem_product.mpr ⟨heSmall,mem_product.mpr ⟨
        common_vectors_at_label hN hxCarrier hx,common_vectors_at_label hN hyCarrier hy⟩⟩,?_⟩
      have hpack : pack (slots t) = t := by
        obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := t
        rfl
      change fullPrefix (pack (slots t))*(e*(List.ofFn p).prod) = q
      rw [hpack,ofFn_slotVector,hqFull]
    · exact hc

end
end ImbalancedChen.P5Z.All16MarkedCommonFineSource
