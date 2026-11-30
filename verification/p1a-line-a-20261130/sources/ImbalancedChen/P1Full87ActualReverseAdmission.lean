import ImbalancedChen.P1Full87ActualSignedGain
import ImbalancedChen.P4AOriginalFull87SevenCubeAdmission

/-! F020/F026/F030: reverse admission of the original retained source on the
actual byte-bound chronology. The first stop and third lookup are the
original historical mesh; fifth and seventh tests use their own caps. -/
namespace ImbalancedChen.P1Full87ActualReverseAdmission
noncomputable section
open scoped Classical BigOperators
open Set VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData originalSeed old3)
open P1HistoricalFifthFiniteFallbackLaterPreservation
open P1HistoricalFifthFiniteFallbackLateLedger (policy5 parent fifthExponent)
open P1HistoricalFifthFiniteFallbackArchivePreservation
  (firstCoord firstCoord_ancestor firstCoord_eq base_below_eq_old fifth_below_eq_old)
open P1HistoricalFifthChangedParentFallbackReduction (original_seed_le_old_five)
open P1HistoricalFifthFiniteFallbackSignedTree (base)
open P1SavedSixthFirstKeyBinding (actualSaved)
open P1Full87ActualFiniteEighth (parent6 policy)
open P1Full87ActualSignedGain (HistoryOnTrim actualParent admitted tupleResidual weight)
open P4AOriginalFull87SourceDictionary (Cell Source comparison)
open P4AOriginalFull87StrictActionTrim (trim trim_subset_source trim_subset_core)
open P4AOriginalFull87HistoryCore (width width_pos oldHistory)
open P4AOriginalFull87SevenCubeAdmission
open P4AOriginalFull87EighthKernelControl (cutoff source_coordinate_lower)
open P4AOriginalVariableFifthPhysicalLedger (raw)

private theorem firstCoord_source (d : OriginalData) (N : ℕ) (p : Fin 8 → ℕ)
    (c : Cell) (hs : Source c (point (N:ℝ) p)) :
    firstCoord (N:ℝ) (pre p) ≤ mu := by
  have h := firstCoord_eq (N:ℝ) 8 (by decide) (pre p) (pre_length p).ge
  rw [show P1HistoricalFifthFiniteFallbackPolicy.point (N:ℝ) 8 (pre p) =
      point (N:ℝ) p by
    simp only [P1HistoricalFifthFiniteFallbackPolicy.point,point,rosserAncestor_self_of_length 8 _ (pre_length p)]] at h
  rw [← h]
  exact (P4AOriginalFull87SourceDictionary.source_basic hs).1.le

theorem validSelection_of_history
    (d : OriginalData) (m N : ℕ) (f : Bool) (he : 0 ≤ d.e) (hN : 1 < (N:ℝ))
    (p : Fin 8 → ℕ) (hp : ∀ i, (p i).Prime) (c : Cell)
    (hs : Source c (point (N:ℝ) p))
    (hsup : P1ThirdFallbackSupport.supported (d.e:ℝ) d.chi d.m d.omega (N:ℝ)
      (rosserAncestor 3 (pre p)))
    (hh : ∀ j : Fin 4, oldHistory (point (N:ℝ) p) j <
      originalSeed d (N:ℝ) (rosserAncestor 4 (pre p))) :
    FirstExitValidSelection (parent6 d m N f) [] true (List.ofFn p) := by
  let L := originalSeed d (N:ℝ) (rosserAncestor 4 (pre p))
  have heR : (0:ℝ) ≤ d.e := by exact_mod_cast he
  have hpos : ∀ i, 0 < p i := fun i => (hp i).pos
  have hord := source_strictAnti (N:ℝ) hN p hpos c hs
  have hsort7 : [p 6, p 5, p 4, p 3, p 2, p 1, p 0].Pairwise (· < ·) :=
    (List.pairwise_cons.mp (pre_pairwise p hord)).2
  have hprime7 : ∀ r ∈ [p 6, p 5, p 4, p 3, p 2, p 1, p 0], r.Prime := by
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hp _
  have hadm7 := seven_admissible_of_histories (N:ℝ) hN p hpos hord L hh
  have hadm5 : ordinaryRosserPrefixAdmissible false ((N:ℝ)^L)
      [p 4, p 3, p 2, p 1, p 0] :=
    ordinaryRosserPrefixAdmissible_of_append false _ [p 6, p 5]
      [p 4, p 3, p 2, p 1, p 0] hprime7 hsort7 hadm7
  have hadm3 : ordinaryRosserPrefixAdmissible false ((N:ℝ)^L) [p 2, p 1, p 0] :=
    ordinaryRosserPrefixAdmissible_of_append false _ [p 6, p 5, p 4, p 3]
      [p 2, p 1, p 0] hprime7 hsort7 hadm7
  have hadm1 : ordinaryRosserPrefixAdmissible false ((N:ℝ)^L) [p 0] :=
    ordinaryRosserPrefixAdmissible_of_append false _ [p 6, p 5, p 4, p 3, p 2, p 1]
      [p 0] hprime7 hsort7 hadm7
  have hL : L = P1CoarseFirstCubeFallbackMargin.effectiveExponent
      (d.e:ℝ) d.chi d.m d.omega (N:ℝ) (rosserAncestor 3 (pre p)) := by
    simp only [L,originalSeed,P1OriginalVariableFourthContinuation.seedExponent,
      rosserAncestor_nested 3 4 (by decide)]
  have hLinitial : L < HistoricalThirdCoarse.initial (d.e:ℝ) := by
    obtain ⟨j,hj,ht⟩ := hsup.2
    rw [hL,P1CoarseFirstCubeFallbackMargin.effectiveExponent,if_pos hsup,
      HistoricalThirdCoarse.exponent_on_cell _ _ _ _ j hj ht]
    have hf := (HistoricalThirdCoarse.mem_cells _ _ _ _).mp hj
    exact HistoricalThirdCoarse.levelExponent_lt_initial _ _ heR hf.1 hf.2.1
  have hfirst : ordinaryRosserPrefixAdmissible false
      ((N:ℝ)^HistoricalThirdCoarse.initial (d.e:ℝ)) [p 0] :=
    ordinaryRosserPrefixAdmissible_mono false _
      (Real.rpow_le_rpow_of_exponent_le hN.le hLinitial.le) hadm1
  have hstop : HistoricalThirdCoarse.firstStop (d.e:ℝ) d.m (N:ℝ) [p 0] := by
    obtain ⟨j,hj,ht⟩ := hsup.2
    have h3 : rosserAncestor 3 (pre p) = [p 2,p 1,p 0] := by simp [pre,rosserAncestor]
    rw [h3] at ht
    exact HistoricalThirdCoarse.firstStop_of_triple_cell _ _ _ _ _ _ _ j hj ht
  have hx := firstCoord_source d N p c hs
  have hx1 : firstCoord (N:ℝ) [p 0] ≤ mu := by
    simpa [firstCoord,pre,rosserAncestor] using hx
  have hx3 : firstCoord (N:ℝ) [p 2,p 1,p 0] ≤ mu := by
    simpa [firstCoord,pre,rosserAncestor] using hx
  have hx5 : firstCoord (N:ℝ) [p 4,p 3,p 2,p 1,p 0] ≤ mu := by
    simpa [firstCoord,pre,rosserAncestor] using hx
  have hfirstOld : old3 d (N:ℝ) false [p 0] = true := by
    change HistoricalThirdCoarse.policy (d.e:ℝ) d.chi d.m d.omega (N:ℝ) false [p 0] = true
    rw [HistoricalThirdCoarse.policy_through_two _ _ _ _ _ _ _ (by simp)]
    simp [HistoricalThirdCoarse.initialPolicy,oddFirstExitPolicy,hfirst,hstop]
  have hseed : originalSeed d (N:ℝ) [p 2,p 1,p 0] = L := by
    simp [L,originalSeed,P1OriginalVariableFourthContinuation.seedExponent,pre,rosserAncestor]
  have hthirdOld : old3 d (N:ℝ) false [p 2,p 1,p 0] = true := by
    rw [P5OriginalCommonRefinedPreservation.old3_after_two d (N:ℝ) false _ (by simp),hseed]
    simpa only [ordinaryParityRosserPolicy,Bool.false_eq_true,if_false,
      oddFirstExitPolicy,Bool.false_or,decide_eq_true_eq] using hadm3
  have hL5 : L ≤ fifthExponent d m (N:ℝ) f [p 4,p 3,p 2,p 1,p 0] := by
    rw [fifth_below_eq_old d m (N:ℝ) f _ (by simp) hx5]
    have H := original_seed_le_old_five d (N:ℝ) [p 4,p 3,p 2,p 1,p 0]
    simpa [L,pre,rosserAncestor] using H
  have hL6 : L ≤ actualParent d m N f (pre p) :=
    P1Full87ActualEighthKernel.actual_seed_le_sixth d m (N:ℝ) f _ (pre_length p) c hs
  have hadm5actual := ordinaryRosserPrefixAdmissible_mono false _
    (Real.rpow_le_rpow_of_exponent_le hN.le hL5) hadm5
  have hadm7actual := ordinaryRosserPrefixAdmissible_mono false _
    (Real.rpow_le_rpow_of_exponent_le hN.le hL6) hadm7
  have htest1 : parent6 d m N f false [p 0] = true := by
    change splice6 d m N f _ false [p 0] = true
    rw [splice6_through d m N f _ false _ (by simp)]
    change base d m (N:ℝ) f false [p 0] = true
    rw [base_below_eq_old d m (N:ℝ) hN.le f false _ hx1]
    exact hfirstOld
  have htest3 : parent6 d m N f false [p 2,p 1,p 0] = true := by
    change splice6 d m N f _ false [p 2,p 1,p 0] = true
    rw [splice6_through d m N f _ false _ (by simp)]
    change base d m (N:ℝ) f false [p 2,p 1,p 0] = true
    rw [base_below_eq_old d m (N:ℝ) hN.le f false _ hx3]
    exact hthirdOld
  have htest5 : parent6 d m N f false [p 4,p 3,p 2,p 1,p 0] = true := by
    change splice6 d m N f _ false [p 4,p 3,p 2,p 1,p 0] = true
    rw [splice6_through d m N f _ false _ (by simp)]
    simpa [policy5,firstExitDepthSplicePolicy,frozenParityRosserPolicy,ancestorFrozenPolicy,
      ordinaryParityRosserPolicy,oddFirstExitPolicy,P1HistoricalFifthFiniteFallbackLateLedger.Q5,
      rosserAncestor] using hadm5actual
  have htest7 : parent6 d m N f false [p 6,p 5,p 4,p 3,p 2,p 1,p 0] = true := by
    change splice6 d m N f (complete6 actualSaved d m (N:ℝ) f) false
      [p 6,p 5,p 4,p 3,p 2,p 1,p 0] = true
    simpa [splice6,firstExitDepthSplicePolicy,frozenParityRosserPolicy,ancestorFrozenPolicy,
      ordinaryParityRosserPolicy,oddFirstExitPolicy,actualParent,pre,rosserAncestor] using hadm7actual
  have hEven (xs : List ℕ) : parent6 d m N f true xs = true :=
    splice6_even d m N f (complete6 actualSaved d m (N:ℝ) f) xs
  rw [← List.reverse_reverse (List.ofFn p),← pre_ofFn]
  simp only [pre,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.append_assoc,List.singleton_append,FirstExitValidSelection,Bool.not_true,Bool.not_false]
  exact ⟨htest1,hEven _,htest3,hEven _,htest5,hEven _,htest7,hEven _,trivial⟩

/-- Actual historical cell support on the same trim, uniformly before N. -/
theorem exists_joint_history_support (r : ℕ) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
      ∀ chi : ℝ, 0 < chi → chi ≤ (e:ℝ)/10 →
      ∃ m0 : ℕ, ∀ d : OriginalData, d.e = e → d.chi = chi →
        m0 ≤ d.m → d.omega ≤ 1/100 → ∀ m N : ℕ, 1 < (N:ℝ) →
          HistoryOnTrim r d m N ∧
          ∀ (h : List ℕ), h.length = 8 → (∀ p ∈ h, 0 < p) → ∀ c : Cell,
            primeHistoryLogCoordinates (N:ℝ) 8 h ∈ trim c (width r) →
            P1ThirdFallbackSupport.supported (d.e:ℝ) d.chi d.m d.omega (N:ℝ)
              (rosserAncestor 3 h) := by
  obtain ⟨e0,he0,H⟩ := P1Full87ActualSignedGain.exists_history_on_trim r
  obtain ⟨e1,he1,G⟩ := P1Full87ActualParentMesh.exists_common_actual_mesh (width r) (width_pos r)
  refine ⟨min e0 e1,lt_min he0 he1,?_⟩
  intro e he he' chi hchi hchie
  obtain ⟨m0,hm0⟩ := H e he (he'.trans_le (min_le_left _ _)) chi hchi hchie
  obtain ⟨m1,hm1⟩ := G e he (he'.trans_le (min_le_right _ _)) chi hchi hchie
  refine ⟨max m0 m1,?_⟩
  intro d hde hdc hdm hom m N hN
  refine ⟨hm0 d hde hdc ((le_max_left _ _).trans hdm) hom m N hN,?_⟩
  intro h hl hp c ht
  have hs := trim_subset_source c (width_pos r) ht
  obtain ⟨j,hj,hjt,_,_,_⟩ := hm1 d.m ((le_max_right _ _).trans hdm) c _
    hs (trim_subset_core c (width r) ht)
  have hj' : j ∈ HistoricalThirdCoarse.cells (d.e:ℝ) d.chi d.m := by
    simpa only [hde,hdc] using hj
  exact P1Full87ActualParentMesh.actual_supported_of_joint_cell d (N:ℝ) hN hom h hl hp c hs j hj' hjt

abbrev tuples (N : ℕ) :=
  actualPrimeBoxTuples N (fun _ : Fin 8 => cutoff) (fun _ => mu)

private theorem point_eq_tuple_log (N : ℕ) (p : Fin 8 → ℕ) :
    point (N:ℝ) p = actualPrimeTupleLog N p := by
  change primeHistoryLogCoordinates (N:ℝ) 8 (pre p) = actualPrimeTupleLog N p
  unfold primeHistoryLogCoordinates actualPrimeTupleLog
  rw [tuple_pre]

/-- The finite arithmetic carrier and genuine stopped frontier agree
on every retained original source, not just almost everywhere. -/
theorem admitted_iff_box_on_trim
    (r : ℕ) (d : OriginalData) (m N cap : ℕ) (f : Bool) (z : ℝ)
    (he : 0 ≤ d.e) (hN : 1 < N) (hz : (N:ℝ)^mu ≤ z) (hcap : z ≤ (cap:ℝ))
    (hh : HistoryOnTrim r d m N)
    (hsup : ∀ h : List ℕ, h.length = 8 → (∀ p ∈ h, 0 < p) → ∀ c : Cell,
      primeHistoryLogCoordinates (N:ℝ) 8 h ∈ trim c (width r) →
      P1ThirdFallbackSupport.supported (d.e:ℝ) d.chi d.m d.omega (N:ℝ)
        (rosserAncestor 3 h))
    (p : Fin 8 → ℕ) (c : Cell) (ht : actualPrimeTupleLog N p ∈ trim c (width r)) :
    p ∈ admitted d m N cap f z ↔ p ∈ tuples N := by
  have hNr : 1 < (N:ℝ) := by exact_mod_cast hN
  rw [← point_eq_tuple_log] at ht
  have hs := trim_subset_source c (width_pos r) ht
  have hanti : StrictAnti (point (N:ℝ) p) :=
    Fin.strictAnti_iff_succ_lt.mpr (P4AOriginalFull87SourceDictionary.source_basic hs).2.2.2
  have hbox : actualPrimeTupleLog N p ∈ logPrimeBox (fun _ : Fin 8 => cutoff) (fun _ => mu) := by
    rw [← point_eq_tuple_log]
    exact mem_logPrimeBox.mpr (fun i =>
      ⟨(source_coordinate_lower hs i).le,
       (hanti.antitone (Fin.zero_le i)).trans_lt (P4AOriginalFull87SourceDictionary.source_basic hs).1⟩)
  change p ∈ admitted d m N cap f z ↔
    p ∈ actualPrimeBoxTuples N (fun _ : Fin 8 => cutoff) (fun _ => mu)
  rw [mem_actualPrimeBoxTuples_log_iff hN]
  rw [admitted,mem_actualPrimeAdmittedTuples_iff_of_cutoff_le_cap 8 _ N cap 0 z hcap p]
  constructor
  · rintro ⟨_,hp,_⟩
    exact ⟨fun i => ⟨(hp i).1,(hp i).2.1⟩,hbox⟩
  · rintro ⟨hp,_⟩
    have hpos : ∀ i, 0 < p i := fun i => (hp i).1.pos
    have hpospre : ∀ x ∈ pre p, 0 < x := by
      intro x hx
      rw [pre_ofFn] at hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
      exact hpos i
    have hhist := (hh (pre p) (pre_length p) hpospre c ht).2
    have hthird := hsup (pre p) (pre_length p) hpospre c ht
    have hv := validSelection_of_history d m N f he hNr p (fun i => (hp i).1) c hs hthird hhist
    refine ⟨source_strictAnti (N:ℝ) hNr p hpos c hs,?_,hv⟩
    intro i
    refine ⟨(hp i).1,(hp i).2,by positivity,?_⟩
    have hlog := (hanti.antitone (Fin.zero_le i)).trans_lt
      (P4AOriginalFull87SourceDictionary.source_basic hs).1
    calc
      (p i:ℝ) = (N:ℝ)^point (N:ℝ) p i := (point_rpow (N:ℝ) hNr p hpos i).symm
      _ < (N:ℝ)^mu := Real.rpow_lt_rpow_of_exponent_lt hNr hlog
      _ ≤ z := hz

/-- The exact raw saving is now a complete, target-deleted prime box sum.
No unadmitted tuple with a nonzero residual can occur. -/
theorem raw_difference_eq_box
    (r n : ℕ) (d : OriginalData) (m N cap : ℕ) (f : Bool) (z : ℝ)
    (he : 0 ≤ d.e) (hN : 1 < N) (hz : (N:ℝ)^mu ≤ z) (hcap : z ≤ (cap:ℝ))
    (hn : 4 * width n < width r) (hh : HistoryOnTrim r d m N)
    (hsup : ∀ h : List ℕ, h.length = 8 → (∀ p ∈ h, 0 < p) → ∀ c : Cell,
      primeHistoryLogCoordinates (N:ℝ) 8 h ∈ trim c (width r) →
      P1ThirdFallbackSupport.supported (d.e:ℝ) d.chi d.m d.omega (N:ℝ)
        (rosserAncestor 3 h)) :
    (raw (parent6 d m N f) N cap 0 z -
      raw (policy (width r) n d m N f) N cap 0 z) * Real.log (N:ℝ) / singularSeries N =
      ∑ p ∈ tuples N, (∏ i, weight (p i)) * tupleResidual r n d m N cap f p := by
  let active := fun p : Fin 8 → ℕ => ∃ c : Cell, actualPrimeTupleLog N p ∈ trim c (width r)
  let F := fun p : Fin 8 → ℕ => (∏ i, weight (p i)) * tupleResidual r n d m N cap f p
  have hnz (p) (hp : ¬active p) : F p = 0 := by
    have ho (c : Cell) : primeHistoryLogCoordinates (N:ℝ) 8
        (P1Full87ActualSignedGain.pre p) ∉ trim c (width r) := by
      intro ht
      apply hp
      refine ⟨c,?_⟩
      rw [← point_eq_tuple_log]
      simpa only [point,pre_ofFn] using ht
    exact mul_eq_zero.mpr (Or.inr (P1Full87ActualSignedGain.tupleResidual_off r n d m N cap f p ho))
  have hf (B : Finset (Fin 8 → ℕ)) : (∑ p ∈ B.filter active, F p) = ∑ p ∈ B, F p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : active p
    · rw [if_pos hp]
    · rw [if_neg hp,hnz p hp]
  have hset : (admitted d m N cap f z).filter active = (tuples N).filter active := by
    ext p
    simp only [Finset.mem_filter]
    by_cases hp : active p
    · obtain ⟨c,hc⟩ := hp
      rw [admitted_iff_box_on_trim r d m N cap f z he hN hz hcap hh hsup p c hc]
    · simp [hp]
  rw [P1Full87ActualSignedGain.raw_difference_eq_admitted r n d m N cap f z hn
    (by exact_mod_cast hN) hh]
  exact (hf _).symm.trans ((congrArg (fun B : Finset (Fin 8 → ℕ) => ∑ p ∈ B, F p) hset).trans (hf _))

end
end ImbalancedChen.P1Full87ActualReverseAdmission

