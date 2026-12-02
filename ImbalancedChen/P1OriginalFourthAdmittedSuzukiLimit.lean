import ImbalancedChen.P1OriginalFourthAdmittedResidualSum
import ImbalancedChen.P1OriginalVariableFourthEligibilityPartition

/-!
The actual original fourth trim is cut by the historical half-open third
mesh and by every face of the complete original producer row bank.
This transports the literal Suzuki test, not a rowwise substitute.
-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthArchiveSuzuki (archiveSuzukiKernel)
open P1OriginalVariableFourthContinuation (producerProfile4)
open P1OriginalVariableFourthEligibilityPartition
open P1OriginalVariableFourthCellTestLimit
open P1FourthFullCellIntegral (extendedProfile)
open P1FourthNearOneKernel (maxOneNormalized residual closedUpper closedUpper_eq_actual)
open HistoricalThirdCoarse
open MathlibNt.SieveTheory

private def trimCell (δ : ℝ) (raw : FourthWireRow) (m : ℕ) (j : Cell m) : Set Point :=
  trimmedBox raw.toProducerRow δ ∩ prefix3 ⁻¹' logPrimeMeshCell 0 (19 / 96) m j

private theorem measurableSet_trimCell (δ : ℝ) (raw : FourthWireRow) (m : ℕ) (j : Cell m) :
    MeasurableSet (trimCell δ raw m j) := by
  have htrim : MeasurableSet (trimmedBox raw.toProducerRow δ) := by
    simpa only [supportTrim, union_empty] using measurableSet_supportTrim δ [raw]
  have hp : Continuous prefix3 := by unfold prefix3; fun_prop
  exact htrim.inter ((measurableSet_logPrimeMeshCell 0 (19 / 96) m j).preimage hp.measurable)

private abbrev TrimGate := Sum (Fin 4 × Bool) (Fin 3 × Bool)

private def trimForm : TrimGate → Point →L[ℝ] ℝ
  | .inl (i,b) => if b then ContinuousLinearMap.proj i else -ContinuousLinearMap.proj i
  | .inr (i,b) => if b then ContinuousLinearMap.proj i.castSucc else -ContinuousLinearMap.proj i.castSucc

private def trimBound (δ : ℝ) (raw : FourthWireRow) (m : ℕ) (j : Cell m) :
    TrimGate → ℝ
  | .inl (i,b) => if b then (raw.toProducerRow.upper i : ℝ) - δ
      else -((raw.toProducerRow.lower i : ℝ) + δ)
  | .inr (i,b) => if b then logPrimeMeshHi 0 (19 / 96) m j i
      else -logPrimeMeshLo 0 (19 / 96) m j i

private theorem trimForm_ne_zero (k : TrimGate) : trimForm k ≠ 0 := by
  have hp (i : Fin 4) : (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ) ≠ 0 := by
    intro h
    have hh := congrArg (fun F : Point →L[ℝ] ℝ => F (fun _ => 1)) h
    simp at hh
  rcases k with ⟨i,b⟩ | ⟨i,b⟩ <;> cases b <;> simp only [trimForm, Bool.false_eq_true, if_false, if_true]
  · exact neg_ne_zero.mpr (hp i)
  · exact hp i
  · exact neg_ne_zero.mpr (hp i.castSucc)
  · exact hp i.castSucc

private theorem trimCell_strict_gates (δ : ℝ) (raw : FourthWireRow) (m : ℕ) (j : Cell m)
    (t : Point) (ht : ∀ k, trimForm k t < trimBound δ raw m j k) :
    t ∈ trimCell δ raw m j := by
  refine ⟨?_, ?_⟩
  · intro i
    have hl := ht (Sum.inl (i,false))
    have hu := ht (Sum.inl (i,true))
    simp only [trimForm, trimBound, Bool.false_eq_true, if_false, if_true,
      neg_apply, ContinuousLinearMap.proj_apply, neg_lt_neg_iff] at hl hu
    exact ⟨hl.le, hu.le⟩
  · change prefix3 t ∈ logPrimeMeshCell 0 (19 / 96) m j
    apply mem_logPrimeMeshCell.mpr
    intro i
    have hl := ht (Sum.inr (i,false))
    have hu := ht (Sum.inr (i,true))
    simp only [trimForm, trimBound, Bool.false_eq_true, if_false, if_true,
      neg_apply, ContinuousLinearMap.proj_apply, neg_lt_neg_iff] at hl hu
    exact ⟨hl.le, hu⟩

private theorem trimCell_weak_gates (δ : ℝ) (raw : FourthWireRow) (m : ℕ) (j : Cell m)
    (t : Point) (ht : t ∈ trimCell δ raw m j) (k : TrimGate) :
    trimForm k t ≤ trimBound δ raw m j k := by
  have hm : prefix3 t ∈ logPrimeMeshCell 0 (19 / 96) m j := ht.2
  rcases k with ⟨i,b⟩ | ⟨i,b⟩
  · cases b
    · simpa only [trimForm, trimBound, Bool.false_eq_true, if_false, neg_apply,
        ContinuousLinearMap.proj_apply, neg_le_neg_iff] using (ht.1 i).1
    · simpa only [trimForm, trimBound, if_true, ContinuousLinearMap.proj_apply] using (ht.1 i).2
  · cases b
    · simpa only [trimForm, trimBound, Bool.false_eq_true, if_false, neg_apply,
        ContinuousLinearMap.proj_apply, neg_le_neg_iff, prefix3] using (mem_logPrimeMeshCell.mp hm i).1
    · simpa only [trimForm, trimBound, if_true, ContinuousLinearMap.proj_apply,
        prefix3] using (mem_logPrimeMeshCell.mp hm i).2.le

private def trimAtom (δ : ℝ) (raw : FourthWireRow) (m : ℕ) (j : Cell m)
    (s : Pattern originalRows4) : Set Point :=
  trimCell δ raw m j ∩ wallAtom originalRows4 s

private def archiveCellTest (e : ℝ) (m : ℕ) (j : Cell m) (s : Pattern originalRows4) : Point → ℝ :=
  fixedCellTest e originalRows4 (eligibleRows originalRows4 originalAdmission4 s)
    (levelExponent e (box m j))

/-- Genuine reciprocal-prime test on the original trim/cell/row-wall atom.
The original full producer row bank is present in both test and atom. -/
theorem tendsto_first1500_trim_cell_atom_test
    (δ e : ℝ) (raw : FourthWireRow) (m : ℕ) (j : Cell m) (s : Pattern originalRows4) :
    Tendsto (fun N : ℕ => actualPrimeBoxTestSum N (fun _ : Fin 4 => (3 / 200 : ℝ))
      (fun _ => (19 / 96 : ℝ)) ((trimAtom δ raw m j s).indicator (archiveCellTest e m j s)))
      atTop
      (𝓝 (∫ t in logPrimeBox (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ)) ∩
          trimAtom δ raw m j s, archiveCellTest e m j s t * ∏ i, 1 / t i)) := by
  exact tendsto_test_source_wallAtom (3 / 200) (19 / 96) (by norm_num) (by norm_num)
    trimForm (trimBound δ raw m j) trimForm_ne_zero (trimCell δ raw m j)
    (measurableSet_trimCell δ raw m j) (trimCell_strict_gates δ raw m j)
    (trimCell_weak_gates δ raw m j) originalRows4 s (archiveCellTest e m j s)
    (continuousOn_fixedCellTest e originalRows4 (eligibleRows originalRows4 originalAdmission4 s)
      (levelExponent e (box m j)) (3 / 200) (19 / 96) (by norm_num))

private theorem extendedProfile_eq_suzuki (seed : ℝ) (t : Point)
    (h : 1 < (seed - total t) / t 3) :
    extendedProfile seed t = (2 * Real.exp (-Real.eulerMascheroniConstant) / t 3) *
      suzukiContinuousUpperFactor ((seed - total t) / t 3) := by
  have hs : 1 < P1FourthNearOneKernel.residual seed t := h
  rw [extendedProfile, maxOneNormalized, max_eq_right hs.le, closedUpper_eq_actual hs]
  change (2 * Real.exp (-Real.eulerMascheroniConstant)) *
      (suzukiContinuousUpperFactor ((seed - total t) / t 3) / t 3) = _
  ring

/-- Exact identification of the continuous atom extension with the original
historical Suzuki kernel, including its full variable producer maximum.
Strict residual legality is supplied by the already proved trim bounds. -/
theorem archiveCellTest_mul_reciprocal_eq_kernel (δ e chi : ℝ) (raw : FourthWireRow)
    (m : ℕ) (j : Cell m) (hj : j ∈ cells e chi m) (s : Pattern originalRows4)
    (t : Point) (ht : t ∈ trimAtom δ raw m j s)
    (hold : 1 < (exponent e chi m (prefix3 t) - total t) / t 3)
    (hnew : 1 < (producerProfile4 e originalRows4 originalAdmission4
      (exponent e chi m (prefix3 t)) t - total t) / t 3) :
    archiveCellTest e m j s t * (∏ i : Fin 4, 1 / t i) =
      archiveSuzukiKernel e (exponent e chi m (prefix3 t)) t := by
  have hs := exponent_on_cell e chi m (prefix3 t) j hj ht.1.2
  let seed := levelExponent e (box m j)
  have hp := producerProfile_eq_fixed_on_atom e seed originalRows4 originalAdmission4 s ht.2
  rw [hs] at hold hnew ⊢
  change (extendedProfile seed t -
    extendedProfile (fixedCellExponent e originalRows4
      (eligibleRows originalRows4 originalAdmission4 s) seed t) t) * _ = _
  rw [← hp, extendedProfile_eq_suzuki _ _ hold, extendedProfile_eq_suzuki _ _ hnew]
  rfl

private abbrev ArchiveIndex (e chi : ℝ) (m : ℕ) :=
  {r : FourthWireRow // r ∈ (originalFourthWireRows.take 1500).toFinset} ×
    ({j : Cell m // j ∈ cells e chi m} × Pattern originalRows4)

private def archivePiece (δ : ℝ) {e chi : ℝ} {m : ℕ} (i : ArchiveIndex e chi m) : Set Point :=
  trimAtom δ i.1.val m i.2.1.val i.2.2

private def archivePieceTest {e chi : ℝ} {m : ℕ} (i : ArchiveIndex e chi m) : Point → ℝ :=
  archiveCellTest e m i.2.1.val i.2.2

private theorem trim_mem_halfOpen (δ : ℝ) (hδ : 0 < δ) (raw : FourthWireRow)
    {t : Point} (ht : t ∈ trimmedBox raw.toProducerRow δ) :
    t ∈ P1OriginalFourthGuillotineBlocks.box raw := by
  apply mem_logPrimeBox.mpr
  intro i
  exact ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩

private theorem prefix_rows_sep (r u : FourthWireRow)
    (hr : r ∈ originalFourthWireRows.take 1500)
    (hu : u ∈ originalFourthWireRows.take 1500) (hne : r ≠ u) :
    P1OriginalFourthGuillotineBlocks.Sep r u := by
  let : Std.Symm P1OriginalFourthGuillotineBlocks.Sep := ⟨fun _ _ h => h.symm⟩
  exact (List.Pairwise.sublist (List.take_sublist_take_left (by decide : 1500 ≤ 2210))
    P1OriginalFourthIndexedStripCertificates.first2210_halfOpen_disjoint).forall hr hu hne

/-- The exact original first-1500 trimmed Suzuki sum converges to its physical
archive integral. The same cofinal historical mesh is fixed before N.
The full producer bank, the target-deletion prime weights, and all faces
are retained. No extra distribution or geometric partition premise. -/
theorem exists_first1500_trim_suzuki_limit (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) (mMin qMin : ℕ) :
    ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      mMin ≤ P1OriginalFifthGrid400RefinedFullBoxCover.refinedMesh q ∧
      IntegrableOn (fun t => archiveSuzukiKernel e (exponent e chi
        (P1OriginalFifthGrid400RefinedFullBoxCover.refinedMesh q) (prefix3 t)) t)
        (supportTrim δ (originalFourthWireRows.take 1500)) ∧
      Tendsto (fun N : ℕ => first1500TrimSuzukiSum δ e chi
        (P1OriginalFifthGrid400RefinedFullBoxCover.refinedMesh q) N) atTop
        (𝓝 (∫ t in supportTrim δ (originalFourthWireRows.take 1500),
          archiveSuzukiKernel e (exponent e chi
            (P1OriginalFifthGrid400RefinedFullBoxCover.refinedMesh q) (prefix3 t)) t)) := by
  obtain ⟨q₁, hq₁Min, hq₁⟩ := exists_first1500_actual_refined_mesh
    δ hδ e he he0 chi hchi hchie mMin qMin
  obtain ⟨q₂, _, hq₂⟩ := exists_first1500_actual_refined_residual_bounds
    δ hδ e he he0 chi hchi hchie mMin qMin
  refine ⟨max q₁ q₂, hq₁Min.trans (le_max_left _ _), ?_⟩
  intro q hq
  have hm := hq₁ q ((le_max_left _ _).trans hq)
  have hb := hq₂ q ((le_max_right _ _).trans hq)
  refine ⟨hm.1, ?_⟩
  let m := P1OriginalFifthGrid400RefinedFullBoxCover.refinedMesh q
  let I := ArchiveIndex e chi m
  let R := supportTrim δ (originalFourthWireRows.take 1500)
  let B := logPrimeBox (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ))
  let K (t : Point) := archiveSuzukiKernel e (exponent e chi m (prefix3 t)) t
  let A (i : I) := archivePiece δ i
  let F (i : I) := archivePieceTest i
  have hR : MeasurableSet R := measurableSet_supportTrim _ _
  have hA (i : I) : MeasurableSet (A i) :=
    (measurableSet_trimCell δ i.1.val m i.2.1.val).inter
      (measurableSet_wallAtom originalRows4 i.2.2)
  have hsub (i : I) : A i ⊆ R := by
    intro t ht
    exact (mem_supportTrim _ _ _).mpr
      ⟨i.1.val, List.mem_toFinset.mp i.1.property, ht.1.1⟩
  have hRB : R ⊆ B := by
    intro t ht
    obtain ⟨raw, hr, htrim⟩ := (mem_supportTrim _ _ _).mp ht
    have hlow := (hb.2 raw hr t htrim).1
    have hg := originalAdmission4_geometry _ (P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hr)
    have ho := raw.toProducerRow.ordered hg t (trimmedBox_subset _ hδ.le htrim)
    have htop : t 0 < (19 / 96 : ℝ) :=
      ho.1.2.2.2.trans_lt (by norm_num [VariableEnvelope.mu])
    apply mem_logPrimeBox.mpr
    intro i
    refine ⟨hlow i, ?_⟩
    fin_cases i
    · exact htop
    · exact ho.1.2.2.1.trans_lt htop
    · exact ho.1.2.1.trans_lt (ho.1.2.2.1.trans_lt htop)
    · exact ho.2.2.trans_lt (ho.1.2.1.trans_lt (ho.1.2.2.1.trans_lt htop))
  have hcover : ∀ t ∈ R, ∃ i : I, t ∈ A i := by
    intro t ht
    obtain ⟨raw, hr, htrim⟩ := (mem_supportTrim _ _ _).mp ht
    obtain ⟨j, hj, hjt, _⟩ := hm.2 raw hr t htrim
    exact ⟨(⟨raw, List.mem_toFinset.mpr hr⟩, ⟨j, hj⟩, actualPattern originalRows4 t),
      ⟨⟨htrim, hjt⟩, mem_actual_wallAtom originalRows4 t⟩⟩
  have hunique (i k : I) (t : Point) (hi : t ∈ A i) (hk : t ∈ A k) : i = k := by
    have hr : i.1.val = k.1.val := by
      by_contra hne
      have hd := prefix_rows_sep i.1.val k.1.val
        (List.mem_toFinset.mp i.1.property) (List.mem_toFinset.mp k.1.property) hne
      exact Set.disjoint_left.mp hd (trim_mem_halfOpen δ hδ _ hi.1.1)
        (trim_mem_halfOpen δ hδ _ hk.1.1)
    have hj : i.2.1.val = k.2.1.val :=
      logPrimeMeshCell_unique (by norm_num : (0 : ℝ) ≤ 19 / 96) hi.1.2 hk.1.2
    have hs : i.2.2 = k.2.2 := wallAtom_unique hi.2 hk.2
    exact Prod.ext (Subtype.ext hr) (Prod.ext (Subtype.ext hj) hs)
  have hkernel (i : I) (t : Point) (ht : t ∈ A i) :
      F i t * (∏ j : Fin 4, 1 / t j) = K t := by
    obtain ⟨_, _, hlo, hord, _⟩ := hb.2 i.1.val (List.mem_toFinset.mp i.1.property) t ht.1.1
    have hmargin : (1 : ℝ) < 1 + cubeMargin / 2 := by norm_num [cubeMargin]
    exact archiveCellTest_mul_reciprocal_eq_kernel δ e chi i.1.val m i.2.1.val
      i.2.1.property i.2.2 t ht (hmargin.trans_le hlo) (hmargin.trans_le (hlo.trans hord))
  have htest (i : I) (t : Point) (ht : t ∈ A i) :
      F i t = K t * (∏ j : Fin 4, t j) := by
    have hpos (j : Fin 4) : 0 < t j :=
      (by norm_num : (0 : ℝ) < 3 / 200).trans_le
        ((mem_logPrimeBox.mp (hRB (hsub i ht))) j).1
    have hp : (∏ j : Fin 4, 1 / t j) * (∏ j : Fin 4, t j) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro j _
      simp only [div_mul_cancel₀ 1 (hpos j).ne']
    calc
      F i t = (F i t * (∏ j : Fin 4, 1 / t j)) * (∏ j : Fin 4, t j) := by
        rw [mul_assoc, hp, mul_one]
      _ = _ := by rw [hkernel i t ht]
  have hpartition (f : I → Point → ℝ) (g : Point → ℝ)
      (hmatch : ∀ i t, t ∈ A i → f i t = g t) (t : Point) :
      (∑ i : I, (A i).indicator (f i) t) = R.indicator g t := by
    by_cases ht : t ∈ R
    · obtain ⟨i, hi⟩ := hcover t ht
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), indicator_of_mem hi,
        indicator_of_mem ht, hmatch i t hi]
      intro k _ hne
      exact indicator_of_notMem (fun hk => hne (hunique k i t hk hi)) _
    · rw [indicator_of_notMem ht]
      exact Finset.sum_eq_zero (fun i _ => indicator_of_notMem (fun hi => ht (hsub i hi)) _)
  have hpartInt (i : I) : IntegrableOn ((A i).indicator
      (fun t => F i t * ∏ j : Fin 4, 1 / t j)) B :=
    (integrableOn_logPrimeBox_test_cube (by norm_num : (0 : ℝ) < 3 / 200)
      (F i) (continuousOn_fixedCellTest e originalRows4
        (eligibleRows originalRows4 originalAdmission4 i.2.2)
        (levelExponent e (box m i.2.1.val)) (3 / 200) (19 / 96) (by norm_num))).indicator (hA i)
  have hKint : IntegrableOn K R := by
    have hi := integrable_finsetSum (Finset.univ : Finset I)
      (fun i _ => hpartInt i)
    have hi' := hi.congr (ae_of_all _ (hpartition
      (fun i t => F i t * ∏ j : Fin 4, 1 / t j) K hkernel))
    have h := (integrable_indicator_iff hR).mp hi'
    rw [IntegrableOn, Measure.restrict_restrict hR, inter_eq_left.mpr hRB] at h
    exact h
  refine ⟨hKint, ?_⟩
  have hInt : (∑ i : I, ∫ t in B ∩ A i, F i t * ∏ j : Fin 4, 1 / t j) =
      ∫ t in R, K t := by
    calc
      _ = ∑ i : I, ∫ t in B, (A i).indicator
          (fun t => F i t * ∏ j : Fin 4, 1 / t j) t := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_indicator (hA i), Measure.restrict_restrict (hA i), Set.inter_comm (A i) B]
      _ = ∫ t in B, ∑ i : I, (A i).indicator
          (fun t => F i t * ∏ j : Fin 4, 1 / t j) t := by
        symm
        apply integral_finsetSum
        intro i _
        exact hpartInt i
      _ = ∫ t in B, R.indicator K t := by
        apply integral_congr_ae
        exact ae_of_all _ (hpartition (fun i t => F i t * ∏ j : Fin 4, 1 / t j) K hkernel)
      _ = _ := by
        rw [integral_indicator hR, Measure.restrict_restrict hR, inter_eq_left.mpr hRB]
  have hlim : Tendsto (fun N : ℕ => ∑ i : I, actualPrimeBoxTestSum N
      (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ))
        ((A i).indicator (F i))) atTop
        (𝓝 (∑ i : I, ∫ t in B ∩ A i, F i t * ∏ j : Fin 4, 1 / t j)) := by
    apply tendsto_finsetSum
    intro i _
    exact tendsto_first1500_trim_cell_atom_test δ e i.1.val m i.2.1.val i.2.2
  rw [hInt] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
  have hcarrier : first1500TrimPrimeTuples δ N =
      (actualPrimeBoxTuples N (fun _ : Fin 4 => (3 / 200 : ℝ))
        (fun _ => (19 / 96 : ℝ))).filter (fun p => actualPrimeTupleLog N p ∈ R) := by
    ext p
    simp only [first1500TrimPrimeTuples, Finset.mem_filter]
    rw [mem_actualPrimeBoxTuples_log_iff hN, mem_actualPrimeBoxTuples_log_iff hN]
    constructor
    · rintro ⟨⟨hprime, _⟩, ht⟩
      exact ⟨⟨hprime, hRB ht⟩, ht⟩
    · rintro ⟨⟨hprime, htB⟩, ht⟩
      refine ⟨⟨hprime, mem_logPrimeBox.mpr (fun i => ⟨?_, (mem_logPrimeBox.mp htB i).2⟩)⟩, ht⟩
      exact (by norm_num : (0 : ℝ) ≤ 3 / 200).trans (mem_logPrimeBox.mp htB i).1
  change (∑ i : I, actualPrimeBoxTestSum N
    (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ))
    ((A i).indicator (F i))) = first1500TrimSuzukiSum δ e chi m N
  unfold actualPrimeBoxTestSum first1500TrimSuzukiSum
  rw [hcarrier, Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum, hpartition F (fun t => K t * ∏ j : Fin 4, t j) htest]
  by_cases ht : actualPrimeTupleLog N p ∈ R
  · simp only [indicator_of_mem ht, if_pos ht, K]
  · simp only [indicator_of_notMem ht, if_neg ht, mul_zero]

/-- Transfer the just-proved physical archive integral to the SAME literal
actual admitted residual sum, along positive even targets. -/
theorem exists_first1500_actual_trimmed_residual_limit (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) (mMin qMin : ℕ) :
    ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      let m := P1OriginalFifthGrid400RefinedFullBoxCover.refinedMesh q
      mMin ≤ m ∧
      IntegrableOn (fun t => archiveSuzukiKernel e (exponent e chi m (prefix3 t)) t)
        (supportTrim δ (originalFourthWireRows.take 1500)) ∧
      ∀ (cap : ℕ → ℕ) (omega : ℕ → ℝ),
        (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
          (N : ℝ)^(19 / 96 : ℝ) ≤ (cap N : ℝ)) →
        (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
          omega N ≤ 3 / 200) →
        (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
          (firstExitAdmittedTuples 4 (policy e chi m (omega N) (N : ℝ))
            (roughPrimeUniverse N (cap N) 0 ((N : ℝ)^(19 / 96 : ℝ)))).filter
              (fun p => actualPrimeTupleLog N p ∈ supportTrim δ (originalFourthWireRows.take 1500)) =
            first1500TrimPrimeTuples δ N) ∧
        Tendsto (fun N : ℕ => first1500TrimResidualSum δ e chi m (omega N) N (cap N))
          (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
          (𝓝 (∫ t in supportTrim δ (originalFourthWireRows.take 1500),
            archiveSuzukiKernel e (exponent e chi m (prefix3 t)) t)) := by
  obtain ⟨q₁, hqMin, hq₁⟩ := exists_first1500_trim_suzuki_limit
    δ hδ e he he0 chi hchi hchie mMin qMin
  obtain ⟨q₂, _, hq₂⟩ := exists_first1500_actual_trimmed_residual_sum_error
    δ hδ e he he0 chi hchi hchie mMin qMin
  refine ⟨max q₁ q₂, hqMin.trans (le_max_left _ _), ?_⟩
  intro q hq
  obtain ⟨hm, hint, hlim⟩ := hq₁ q ((le_max_left _ _).trans hq)
  refine ⟨hm, hint, ?_⟩
  intro cap omega hc hω
  obtain ⟨hcarrier, herr⟩ := (hq₂ q ((le_max_right _ _).trans hq)).2 cap omega hc hω
  refine ⟨hcarrier, ?_⟩
  have hl := hlim.mono_left
    (show atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N} ≤ atTop from inf_le_left)
  simpa only [sub_add_cancel, zero_add] using herr.add hl

/-- The certified Q80 prefix lower gain survives the actual historical
seed and the genuine prime arithmetic. This only concerns the positive
trim of the first 1500 rows, not the signed complement. -/
theorem exists_first1500_actual_trimmed_residual_gain (η : ℝ) (hη : 0 < η) :
    ∃ δ e₀ : ℝ, 0 < δ ∧ 0 < e₀ ∧
      ∀ e : ℝ, 0 < e → e < e₀ → ∀ chi : ℝ, 0 < chi → chi ≤ e / 20 →
      ∀ mMin qMin : ℕ, ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
        let m := P1OriginalFifthGrid400RefinedFullBoxCover.refinedMesh q
        mMin ≤ m ∧ ∀ (cap : ℕ → ℕ) (omega : ℕ → ℝ),
          (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
            (N : ℝ)^(19 / 96 : ℝ) ≤ (cap N : ℝ)) →
          (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
            omega N ≤ 3 / 200) →
          ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
            (3342323542555344579 : ℝ) / 2^80 - η <
              first1500TrimResidualSum δ e chi m (omega N) N (cap N) := by
  obtain ⟨δ, e₁, hδ, he₁, hgain⟩ := exists_first1500_trimmed_archive_gain (η / 2) (by linarith)
  refine ⟨δ, min e₁ (commonE0 δ), hδ, lt_min he₁ (commonE0_pos hδ), ?_⟩
  intro e he hes chi hchi hchie mMin qMin
  have he0 : e < commonE0 δ := (lt_min_iff.mp hes).2
  obtain ⟨q₁, hqMin, hq₁⟩ := exists_first1500_actual_trimmed_residual_limit
    δ hδ e he he0 chi hchi hchie mMin qMin
  obtain ⟨q₂, _, hq₂⟩ := exists_first1500_actual_refined_residual_bounds
    δ hδ e he he0 chi hchi hchie mMin qMin
  refine ⟨max q₁ q₂, hqMin.trans (le_max_left _ _), ?_⟩
  intro q hq
  obtain ⟨hm, hint, hl⟩ := hq₁ q ((le_max_left _ _).trans hq)
  have hb := hq₂ q ((le_max_right _ _).trans hq)
  refine ⟨hm, ?_⟩
  intro cap omega hc hω
  have hlim := (hl cap omega hc hω).2
  have hfloor := hgain e he.le (lt_min_iff.mp hes).1
  have hcompare :
      (∫ t in supportTrim δ (originalFourthWireRows.take 1500),
        P1OriginalFourthBufferedArchiveIntegral.archiveDensityAt e t) ≤
      ∫ t in supportTrim δ (originalFourthWireRows.take 1500),
        archiveSuzukiKernel e (exponent e chi
          (P1OriginalFifthGrid400RefinedFullBoxCover.refinedMesh q) (prefix3 t)) t := by
    apply setIntegral_mono_on
      ((P1OriginalFourthBufferedArchiveIntegral.archiveDensityAt_integrableOn_prefix
        (show 1500 ≤ 1500 by decide) he.le).mono_set (supportTrim_subset _ hδ))
      hint (measurableSet_supportTrim _ _)
    intro t ht
    obtain ⟨raw, hr, htrim⟩ := (mem_supportTrim _ _ _).mp ht
    obtain ⟨hc', hseed, hlo, _, _⟩ := hb.2 raw hr t htrim
    exact P1OriginalFourthArchiveSuzuki.archiveDensityAt_le_legalSuzukiSeed e _ t
      (fun i => (by norm_num : (0 : ℝ) < 3 / 200).trans_le (hc' i)) hseed
      ((by norm_num [cubeMargin] : (1 : ℝ) < 1 + cubeMargin / 2).trans_le hlo)
  exact hlim.eventually (lt_mem_nhds
    (lt_of_lt_of_le (show (3342323542555344579 : ℝ) / 2^80 - η <
        (3342323542555344579 : ℝ) / 2^80 - η / 2 by linarith)
      (hfloor.le.trans hcompare)))

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
