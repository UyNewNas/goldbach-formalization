import ImbalancedChen.P1Full87ActualSixthComparison
import ImbalancedChen.P4AOriginalFull87GammaApproximation

/-! Reuse existing Full87CompleteSixthBound and CommonHistoricalMesh
candidate proof bodies, with the actual byte-bound saved-sixth parent
from the accepted branch. Only the needed mesh primitives are retained
from P2OriginalSaving16HistoricalMesh; no unrelated certificate imports.
No density gain or error payment is claimed here. -/
namespace ImbalancedChen.P1Full87ActualParentMesh
noncomputable section
open scoped Classical BigOperators Topology
open Set Filter VariableEnvelope HistoricalThirdCoarse
open P4AOriginalFull87SourceDictionary (Cell Point Source comparison)
open P4AOriginalFull87HistoryCore
open P4AOriginalFull87GammaApproximation
open P5OriginalCommonRefinedConstructor
open P1OriginalVariableFourthContinuation (finiteMax_le)
open P1HistoricalFifthFiniteFallbackPolicy (point)
open P1HistoricalFifthFiniteFallbackLaterPreservation
open P1HistoricalFifthFiniteFallbackArchivePreservation
  (firstCoord firstCoord_eq firstCoord_ancestor)
open P1SavedSixthFirstKeyBinding (actualSaved)
open P1Full87ActualSixthComparison

private def slots (mask : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter fun i => Certificates.P2OriginalSixthElevenLogSemantics.bit mask i.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slots_complete : ∀ I : Finset (Fin 6),
    ∃ mask ∈ Finset.Icc 0 63, slots mask = I := by decide

theorem source_ancestor_tent_le_comparison (N : ℝ) (pre : List ℕ)
    (hlen : pre.length = 8) (c : Cell)
    (h : Source c (primeHistoryLogCoordinates N 8 pre))
    (k : ℕ) (hk : k ≤ 6) (I : Finset (Fin k)) :
    v (∑ i ∈ I, primeHistoryLogCoordinates N k (rosserAncestor k pre) i) ≤
      comparison c (primeHistoryLogCoordinates N 8 pre) := by
  let emb : Fin k ↪ Fin 6 :=
    ⟨fun i => i.castLE hk, by intro i j hij; exact Fin.ext (congrArg (fun x : Fin 6 => x.val) hij)⟩
  obtain ⟨mask, hm, hmask⟩ := slots_complete (I.map emb)
  have heq : (∑ i ∈ I, primeHistoryLogCoordinates N k (rosserAncestor k pre) i) =
      Certificates.P2OriginalSixthElevenLogSemantics.selectedSum mask
        (primeHistoryLogCoordinates N 6 (rosserAncestor 6 pre)) := by
    rw [← show (∑ j ∈ slots mask, primeHistoryLogCoordinates N 6 (rosserAncestor 6 pre) j) =
      Certificates.P2OriginalSixthElevenLogSemantics.selectedSum mask
        (primeHistoryLogCoordinates N 6 (rosserAncestor 6 pre)) by
      simp only [slots, Finset.sum_filter, Certificates.P2OriginalSixthElevenLogSemantics.selectedSum]]
    rw [hmask,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    have h6 : (rosserAncestor 6 pre).length = 6 := by simp [hlen]
    rw [← rosserAncestor_nested k 6 hk]
    exact primeHistoryLogCoordinates_ancestor N h6 hk i
  rw [heq]
  by_cases hzero : mask = 0
  · subst mask
    have h0 := P4AOriginalFull87SourceDictionary.source_all_old_tents h 1 (by decide)
    rw [(P4AOriginalFull87SourceDictionary.oldSubsetSum_third_masks c _).1] at h0
    have ho := P4AOriginalFull87SourceDictionary.source_ordered h
    have hpos := ho.1.trans (ho.2.1.trans ho.2.2.1)
    rw [v_eq_A ho.2.2.2] at h0
    have hsum : Certificates.P2OriginalSixthElevenLogSemantics.selectedSum 0
        (primeHistoryLogCoordinates N 6 (rosserAncestor 6 pre)) = 0 := by
      unfold Certificates.P2OriginalSixthElevenLogSemantics.selectedSum
      apply Finset.sum_eq_zero
      intro i _
      have hb : Certificates.P2OriginalSixthElevenLogSemantics.bit 0 i.val = false := by
        unfold Certificates.P2OriginalSixthElevenLogSemantics.bit
        simp
      simp [hb]
    rw [hsum,v_eq_A (by norm_num [mu] : (0:ℝ) ≤ mu)]
    dsimp [A] at *
    linarith
  · have hm' : mask ∈ Finset.Icc 1 63 := by
      have hu := (Finset.mem_Icc.mp hm).2
      simp only [Finset.mem_Icc]; omega
    have hc : Source c (point N 8 pre) := by
      simpa only [point,rosserAncestor_self_of_length 8 pre hlen] using h
    simpa only [point,rosserAncestor_self_of_length 8 pre hlen] using
      actual_sixth_mask_le N pre hlen hc mask hm'

theorem source_original_endpoint_le_comparison (c : P4AOriginalFull87SourceDictionary.Cell) (t : P4AOriginalFull87SourceDictionary.Point)
    (h : P4AOriginalFull87SourceDictionary.Source c t) : original (t 0) (t 1) (t 2) ≤ P4AOriginalFull87SourceDictionary.comparison c t := by
  obtain ⟨he1,he3,he7,he5,he6⟩ := P4AOriginalFull87SourceDictionary.oldSubsetSum_third_masks c t
  have h1 := P4AOriginalFull87SourceDictionary.source_all_old_tents h 1 (by decide)
  have h3 := P4AOriginalFull87SourceDictionary.source_all_old_tents h 3 (by decide)
  have h7 := P4AOriginalFull87SourceDictionary.source_all_old_tents h 7 (by decide)
  have h5 := P4AOriginalFull87SourceDictionary.source_all_old_tents h 5 (by decide)
  have h6 := P4AOriginalFull87SourceDictionary.source_all_old_tents h 6 (by decide)
  rw [he1] at h1
  rw [he3] at h3
  rw [he7] at h7
  rw [he5] at h5
  rw [he6] at h6
  rw [original_eq_six (P4AOriginalFull87SourceDictionary.source_ordered h)]
  exact max_le h1 (max_le h3 (max_le h7 (max_le (P4AOriginalFull87SourceDictionary.source_old_w h).le (max_le h5 h6))))

/-- Both above-mu fallbacks are absent on the original87 source. -/
theorem actual_third_eq_original (d : OriginalData) (N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 8) (c : P4AOriginalFull87SourceDictionary.Cell)
    (h : P4AOriginalFull87SourceDictionary.Source c (primeHistoryLogCoordinates N 8 pre)) :
    lambda3 d N (rosserAncestor 4 pre) =
      P1CoarseFirstCubeFallbackMargin.effectiveExponent (d.e : ℝ) d.chi d.m
        d.omega N (rosserAncestor 3 pre) := by
  have hx := (P4AOriginalFull87SourceDictionary.source_basic h).1.le
  have h2 := primeHistoryLogCoordinates_ancestor N hlen (by decide : 2 ≤ 8) (0 : Fin 2)
  have h3 := primeHistoryLogCoordinates_ancestor N hlen (by decide : 3 ≤ 8) (0 : Fin 3)
  have hn2 : ¬P5OriginalAboveMuThirdLowerPhysicalCoefficient.secondGuard N (rosserAncestor 4 pre) := by
    intro hh
    have hh' := hh.1
    rw [rosserAncestor_nested 2 4 (by decide)] at hh'
    exact (not_lt_of_ge hx) (h2 ▸ hh')
  have hn3 : ¬P5OriginalAboveMuThirdLowerPhysicalCoefficient.thirdGuard N (rosserAncestor 4 pre) := by
    intro hh
    have hh' := hh.1
    rw [rosserAncestor_nested 3 4 (by decide)] at hh'
    exact (not_lt_of_ge hx) (h3 ▸ hh')
  simp only [lambda3, fallbackSeed, if_neg hn3, if_neg hn2, max_self,
    originalSeed, P1OriginalVariableFourthContinuation.seedExponent,
    rosserAncestor_nested 3 4 (by decide)]

theorem supported_third_le_comparison (d : OriginalData) (N : ℝ)
    (he : 0 ≤ d.e) (pre : List ℕ) (hlen : pre.length = 8) (c : P4AOriginalFull87SourceDictionary.Cell)
    (h : P4AOriginalFull87SourceDictionary.Source c (primeHistoryLogCoordinates N 8 pre))
    (hs : P1ThirdFallbackSupport.supported (d.e : ℝ) d.chi d.m d.omega N
      (rosserAncestor 3 pre)) :
    lambda3 d N (rosserAncestor 4 pre) ≤ P4AOriginalFull87SourceDictionary.comparison c (primeHistoryLogCoordinates N 8 pre) := by
  have heR : (0 : ℝ) ≤ d.e := by exact_mod_cast he
  rw [actual_third_eq_original d N pre hlen c h,
    P1CoarseFirstCubeFallbackMargin.effectiveExponent, if_pos hs]
  obtain ⟨j, hj, ht⟩ := hs.2
  rw [HistoricalThirdCoarse.exponent_on_cell _ _ _ _ j hj ht]
  let t := primeHistoryLogCoordinates N 8 pre
  have h0 := primeHistoryLogCoordinates_ancestor N hlen (by decide : 3 ≤ 8) (0 : Fin 3)
  have h1 := primeHistoryLogCoordinates_ancestor N hlen (by decide : 3 ≤ 8) (1 : Fin 3)
  have h2 := primeHistoryLogCoordinates_ancestor N hlen (by decide : 3 ≤ 8) (2 : Fin 3)
  have hb := HistoricalThirdCoarse.inBox_of_cell ht
  rw [h0,h1,h2] at hb
  change (HistoricalThirdCoarse.box d.m j).InBox
    (primeHistoryLogCoordinates N 8 pre 0)
    (primeHistoryLogCoordinates N 8 pre 1)
    (primeHistoryLogCoordinates N 8 pre 2) at hb
  have ho := P4AOriginalFull87SourceDictionary.source_ordered h
  have hg := HistoricalThirdCoarse.gamma_le_endpoint (d.e : ℝ)
    (HistoricalThirdCoarse.box d.m j) heR hb ho.1 ho.2.1 ho.2.2.1
  rw [HistoricalThirdCoarse.endpoint, if_pos ho.2.2.2] at hg
  have hh := source_original_endpoint_le_comparison c t h
  dsimp only [HistoricalThirdCoarse.levelExponent]
  linarith

theorem supported_fifth_le_comparison (d : OriginalData) (N : ℝ)
    (he : 0 ≤ d.e) (pre : List ℕ) (hlen : pre.length = 8) (c : P4AOriginalFull87SourceDictionary.Cell)
    (h : P4AOriginalFull87SourceDictionary.Source c (primeHistoryLogCoordinates N 8 pre))
    (hs : P1ThirdFallbackSupport.supported (d.e : ℝ) d.chi d.m d.omega N
      (rosserAncestor 3 pre)) :
    actualParent5 d N (rosserAncestor 6 pre) ≤ P4AOriginalFull87SourceDictionary.comparison c (primeHistoryLogCoordinates N 8 pre) := by
  have heR : (0 : ℝ) ≤ d.e := by exact_mod_cast he
  have h4len : (rosserAncestor 4 pre).length = 4 := by simp [hlen]
  have h5len : (rosserAncestor 5 pre).length = 5 := by simp [hlen]
  have h4 : exponent4 d N (rosserAncestor 4 pre) ≤ P4AOriginalFull87SourceDictionary.comparison c (primeHistoryLogCoordinates N 8 pre) := by
    rw [exponent4, if_pos h4len]
    apply finiteMax_le
    · exact supported_third_le_comparison d N he pre hlen c h hs
    · intro r _ _
      rw [r.bufferedCandidate_eq]
      have hh := source_ancestor_tent_le_comparison N pre hlen c h 4 (by decide) r.selected
      linarith
  change exponent5 d N (rosserAncestor 5 (rosserAncestor 6 pre)) ≤ _
  rw [rosserAncestor_nested 5 6 (by decide), exponent5, if_pos h5len,
    rosserAncestor_nested 4 5 (by decide)]
  apply finiteMax_le _ _ _ _ _ h4
  intro r _ _
  rw [P1OriginalVariableFifthContinuation.candidate,
    P1OriginalVariableFifthContinuation.envelope_eq_v]
  have hh := source_ancestor_tent_le_comparison N pre hlen c h 5 (by decide) r.selected
  linarith

theorem actual_parent6_le_comparison (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) (hlen : pre.length = 8)
    (c : Cell) (h : Source c (primeHistoryLogCoordinates N 8 pre))
    (he : 0 ≤ d.e)
    (hs : P1ThirdFallbackSupport.supported (d.e : ℝ) d.chi d.m d.omega N
      (rosserAncestor 3 pre)) :
    complete6 actualSaved d m N finite (rosserAncestor 6 pre) ≤
      comparison c (primeHistoryLogCoordinates N 8 pre) := by
  have hc : Source c (point N 8 pre) := by
    simpa only [point,rosserAncestor_self_of_length 8 pre hlen] using h
  have H := (actual_complete6_le_comparison_iff d m N finite pre hlen hc).mpr
  rw [show point N 8 pre = primeHistoryLogCoordinates N 8 pre by
    simp only [point,rosserAncestor_self_of_length 8 pre hlen]] at H
  apply H
  have hp := supported_fifth_le_comparison d N he pre hlen c h hs
  have h0 := firstCoord_eq N 8 (by decide) pre hlen.ge
  rw [show point N 8 pre = primeHistoryLogCoordinates N 8 pre by
    simp only [point,rosserAncestor_self_of_length 8 pre hlen]] at h0
  have hx : firstCoord N (rosserAncestor 6 pre) ≤ mu := by
    rw [firstCoord_ancestor N 6 (by decide),← h0]
    exact (P4AOriginalFull87SourceDictionary.source_basic h).1.le
  cases finite
  · exact hp
  · rw [← parent5_below_agree d m N (rosserAncestor 6 pre)
          (by simp [hlen]) hx]
    exact hp

private def firstThree (t : Point) : Fin 3 → ℝ := fun i => t ⟨i.val, by omega⟩

private theorem firstThree_ancestor (N : ℝ) (pre : List ℕ) (hlen : pre.length = 8) :
    primeHistoryLogCoordinates N 3 (rosserAncestor 3 pre) =
      firstThree (primeHistoryLogCoordinates N 8 pre) := by
  funext i
  exact primeHistoryLogCoordinates_ancestor N hlen (by decide : 3 ≤ 8) i

theorem mesh_box_width (m : ℕ) (j : HistoricalThirdCoarse.Cell m) :
    ((box m j).width : ℝ) = logPrimeMeshStep 0 (19 / 96) m := by
  have hside (i : Fin 3) :
      qLogPrimeMeshHi 0 (19 / 96) m j i - qLogPrimeMeshLo 0 (19 / 96) m j i =
        (19 / 96 : ℚ) / (m + 1 : ℚ) := by
    simp only [qLogPrimeMeshHi, qLogPrimeMeshLo, qLogPrimeMeshPoint]
    push_cast
    ring
  have hp : (0 : ℚ) ≤ (19 / 96 : ℚ) / (m + 1 : ℚ) := by positivity
  simp only [RationalBox.width, box, hside, max_self, max_eq_right hp]
  simp [logPrimeMeshStep]

theorem mesh_box_lower_nonneg (m : ℕ) (j : HistoricalThirdCoarse.Cell m) :
    0 ≤ (box m j).lz := by
  dsimp [box, qLogPrimeMeshLo, qLogPrimeMeshPoint]
  positivity

/-- Original joint mesh membership supplies the actual coordinate lookup.
No supported-third, history comparison, current-parent or frontier premise
is present. All original87 branches use ONE resolution threshold. -/
theorem exists_common_actual_mesh (delta : ℝ) (hdelta : 0 < delta) :
    ∃ e0 : ℝ, 0 < e0 ∧
      ∀ e : ℝ, 0 < e → e < e0 →
      ∀ chi : ℝ, 0 < chi → chi ≤ e / 10 →
      ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ c : Cell, ∀ t : Point,
      Source c t → t ∈ core delta →
        ∃ j ∈ HistoricalThirdCoarse.cells e chi m,
          firstThree t ∈ logPrimeMeshCell 0 (19 / 96) m j ∧
          (∀ h : Fin 4, oldHistory t h < exponent e chi m (firstThree t)) ∧
          thirdValue t - ((9 / 2 : ℝ) * chi + 2 * e) ≤
            exponent e chi m (firstThree t) ∧
          exponent e chi m (firstThree t) ≤ thirdValue t := by
  refine ⟨min delta (3 / 256) / 20, by positivity, ?_⟩
  intro e he he0 chi hchi hchie
  have hed : 20 * e < delta := by
    have hh := min_le_left delta (3 / 256 : ℝ)
    linarith
  have heg : 20 * e < (3 / 256 : ℝ) := by
    have hh := min_le_right delta (3 / 256 : ℝ)
    linarith
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp
    ((tendsto_logPrimeMeshStep 0 (19 / 96)).eventually (gt_mem_nhds hchi))
  refine ⟨m0, ?_⟩
  intro m hm c t hs ht
  obtain ⟨hmu, h01, h12, hhist⟩ := core_margins ht
  obtain ⟨hlo, hup, _⟩ := (mem_core delta t).mp ht
  have ho := P4AOriginalFull87SourceDictionary.source_ordered hs
  have hbox : firstThree t ∈ logPrimeBox
      (fun _ => (0 : ℝ)) (fun _ => (19 / 96 : ℝ)) := by
    apply mem_logPrimeBox.mpr
    intro k
    change 0 ≤ t ⟨k.val, by omega⟩ ∧ t ⟨k.val, by omega⟩ < (19 / 96 : ℝ)
    exact ⟨hlo _, (hup _).trans_lt (by norm_num [mu])⟩
  obtain ⟨j, hjt⟩ := exists_logPrimeMeshCell 0 (19 / 96) m hbox
  have hb := inBox_of_cell hjt
  change (box m j).InBox (t 0) (t 1) (t 2) at hb
  have hw : ((box m j).width : ℝ) ≤ chi := by
    rw [mesh_box_width]
    exact (hm0 m hm).le
  obtain ⟨hx, hy, hz⟩ := side_widths hw
  have hfull : ((box m j).ux : ℝ) ≤ mu - 4 * e := by
    linarith [hb.1]
  have hj : j ∈ HistoricalThirdCoarse.cells e chi m := by
    apply (mem_cells e chi m j).mpr
    refine ⟨RationalBox.wellFormed_of_inBox hb, mesh_box_lower_nonneg m j,
      ?_, ?_, ?_, hw⟩
    · have hh : ((box m j).uz : ℝ) ≤ (box m j).ly := by
        linarith [hb.2.2.2.1, hb.2.2.2.2.1]
      exact_mod_cast hh
    · have hh : ((box m j).uy : ℝ) ≤ (box m j).lx := by
        linarith [hb.2.1, hb.2.2.1]
      exact_mod_cast hh
    · have hh : mu ≤ extendedFirstStop := by norm_num [mu, extendedFirstStop]
      linarith
  have hsmall : e + 7 * chi ≤ 3 / 256 := by linarith
  have hg := P4AOriginalFull87GammaApproximation.actual_gamma_sandwich
    he.le ho hb hw hfull hsmall
  refine ⟨j, hj, hjt, ?_⟩
  rw [exponent_on_cell e chi m _ j hj hjt]
  refine ⟨?_, hg.1, hg.2⟩
  intro h
  have hh := hhist h
  change delta ≤ six (t 0) (t 1) (t 2) - oldHistory t h at hh
  linarith [hg.1]

/-- The original rough activation, with equality retained at the cutoff.
Positivity is supplied by the actual prime tuple (or any positive labels),
not by already-selected-frontier membership. -/
theorem actual_third_active (omega N : ℝ) (hN : 1 < N)
    (homega : omega ≤ 1 / 100) (pre : List ℕ) (hlen : pre.length = 8)
    (hpos : ∀ p ∈ pre, 0 < p) (c : Cell)
    (hs : Source c (primeHistoryLogCoordinates N 8 pre)) :
    active omega N (rosserAncestor 3 pre) := by
  have hlen3 : (rosserAncestor 3 pre).length = 3 := by simp [hlen]
  have hpos3 : ∀ p ∈ rosserAncestor 3 pre, 0 < p := by
    intro p hp
    exact hpos p (List.mem_of_mem_drop hp)
  refine ⟨hlen3, ?_⟩
  rw [← rpow_primeHistoryLogCoordinates N hN hlen3 hpos3 (2 : Fin 3)]
  apply Real.rpow_le_rpow_of_exponent_le hN.le
  rw [firstThree_ancestor N pre hlen]
  exact homega.trans (P4AOriginalFull87SourceDictionary.source_basic hs).2.1.le

theorem actual_supported_of_joint_cell (d : OriginalData) (N : ℝ) (hN : 1 < N)
    (homega : d.omega ≤ 1/100) (pre : List ℕ) (hlen : pre.length = 8)
    (hpos : ∀ p ∈ pre, 0 < p) (c : Cell)
    (hs : Source c (primeHistoryLogCoordinates N 8 pre))
    (j : HistoricalThirdCoarse.Cell d.m)
    (hj : j ∈ cells (d.e : ℝ) d.chi d.m)
    (hjt : firstThree (primeHistoryLogCoordinates N 8 pre) ∈
      logPrimeMeshCell 0 (19/96) d.m j) :
    P1ThirdFallbackSupport.supported (d.e : ℝ) d.chi d.m d.omega N
      (rosserAncestor 3 pre) := by
  refine ⟨actual_third_active d.omega N hN homega pre hlen hpos c hs,
    j,hj,?_⟩
  rw [firstThree_ancestor N pre hlen]
  exact hjt

/-- All original87 positive trims use one historical mesh threshold,
chosen before N and every tuple. No assumed support or parent bound. -/
theorem exists_actual_parent_mesh (delta : ℝ) (hd : 0 < delta) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
      ∀ chi : ℝ, 0 < chi → chi ≤ (e:ℝ)/10 →
      ∃ m0 : ℕ, ∀ d : OriginalData, d.e = e → d.chi = chi →
        m0 ≤ d.m → d.omega ≤ 1/100 →
        ∀ (m : ℕ) (N : ℝ), 1 < N → ∀ (pre : List ℕ), pre.length = 8 →
          (∀ p ∈ pre, 0 < p) → ∀ c : Cell,
          Source c (primeHistoryLogCoordinates N 8 pre) →
          primeHistoryLogCoordinates N 8 pre ∈ core delta →
          (∀ finite : Bool, complete6 actualSaved d m N finite
            (rosserAncestor 6 pre) ≤ comparison c (primeHistoryLogCoordinates N 8 pre)) ∧
          (∀ h : Fin 4, oldHistory (primeHistoryLogCoordinates N 8 pre) h <
            P5OriginalCommonRefinedConstructor.originalSeed d N (rosserAncestor 4 pre)) := by
  obtain ⟨e0,he0,H⟩ := exists_common_actual_mesh delta hd
  refine ⟨e0,he0,?_⟩
  intro e he he' chi hchi hchie
  obtain ⟨m0,hm0⟩ := H e he he' chi hchi hchie
  refine ⟨m0,?_⟩
  intro d hde hdc hdm hom m N hN pre hl hp c hs ht
  obtain ⟨j,hj,hjt,hh,_,_⟩ := hm0 d.m hdm c _ hs ht
  have hj' : j ∈ cells (d.e:ℝ) d.chi d.m := by simpa only [hde,hdc] using hj
  have hsup := actual_supported_of_joint_cell d N hN hom pre hl hp c hs j hj' hjt
  have heR : 0 ≤ d.e := by rw [hde]; exact_mod_cast he.le
  refine ⟨fun f => actual_parent6_le_comparison d m N f pre hl c hs heR hsup,?_⟩
  intro h
  unfold P5OriginalCommonRefinedConstructor.originalSeed P1OriginalVariableFourthContinuation.seedExponent
  rw [rosserAncestor_nested 3 4 (by decide),
    P1CoarseFirstCubeFallbackMargin.effectiveExponent,if_pos hsup,
    firstThree_ancestor N pre hl,hde,hdc]
  exact hh h

end
end ImbalancedChen.P1Full87ActualParentMesh

