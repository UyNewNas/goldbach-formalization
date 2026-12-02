import ImbalancedChen.P5OriginalLowerGainAdmission
import ImbalancedChen.ActualPrimeOwnCubeIcoIntegral

/-! F089 fourth ordinary lower gain: actual common-cell sum, with the
old fourth cube imposed before either residual. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators Topology
open Filter Topology MeasureTheory Set
open P2LowerCapPlanIntegerRetention P2OriginalLowerCompactStartCapConstructor
open P5OriginalStartsCommonBetaCount

def lowerGainFourForms : Fin 5 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
  let E (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  ![E 1-E 0,E 2-E 1,E 3-E 2,E 0+(3:ℝ) • E 1,
    E 0+E 1+E 2+(3:ℝ) • E 3]

def lowerGainFourBounds (seed C3 : ℝ) : Fin 5 → ℝ := ![0,0,0,seed,C3]

theorem lowerGainFourForms_ne_zero : ∀ i, lowerGainFourForms i ≠ 0 := by
  intro i hi
  have h := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ =>
    L (fun j => (j.val:ℝ)+1)) hi
  fin_cases i <;> norm_num [lowerGainFourForms] at h

theorem mem_lowerGainFourRegion (seed C3 : ℝ) (t : Fin 4 → ℝ) :
    t ∈ primeAffineGateRegion lowerGainFourForms (lowerGainFourBounds seed C3) ↔
      StrictAnti t ∧ t 0+3*t 1 < seed ∧ t 0+t 1+t 2+3*t 3 < C3 := by
  have hs : StrictAnti t ↔ t 1 < t 0 ∧ t 2 < t 1 ∧ t 3 < t 2 := by
    constructor
    · intro h
      exact ⟨h (by decide),h (by decide),h (by decide)⟩
    · rintro ⟨h1,h2,h3⟩
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
  simp only [hs]
  simp [primeAffineGateRegion,lowerGainFourForms,lowerGainFourBounds,
    Fin.forall_fin_succ,and_assoc]

def lowerGainFourOld (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 4 → Fin (m+1)) : ℝ :=
  cap3 S (originalLowerSourceTable S m e rho) rho
    (lowerGainCellCode S m 3 (historicalPrefixProject (by decide : 3 ≤ 4) j))

def lowerGainFourNew (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 4 → Fin (m+1)) : ℝ :=
  cap4 S (originalLowerSourceTable S m e rho) rho (lowerGainCellCode S m 4 j)

theorem lowerGainFourOld_le_new (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 4 → Fin (m+1)) :
    lowerGainFourOld S m e rho j ≤ lowerGainFourNew S m e rho j := by
  let t := logPrimeMeshLo (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  have ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j := by
    apply mem_logPrimeMeshCell.mpr
    intro i
    exact ⟨le_rfl,(logPrimeMeshLoHi_bounds hab m j i).2.1⟩
  have hp := mem_logPrimeMeshCell_historicalPrefixProject (by decide : 3 ≤ 4) ht
  have h3 := lowerGainCodeAt_eq_cell S m 3 (by decide)
    (historicalPrefixProject (by decide : 3 ≤ 4) j)
    (historicalPrefixProject (by decide : 3 ≤ 4) t) hp
  have h4 := lowerGainCodeAt_eq_cell S m 4 (by decide) j t ht
  have hword : List.ofFn t =
      List.ofFn (historicalPrefixProject (by decide : 3 ≤ 4) t) ++ [t 3] := by
    simp [List.ofFn_succ,historicalPrefixProject]
  have hpre := lowerGainCodeAt_prefix_invariant S m 3
    (List.ofFn (historicalPrefixProject (by decide : 3 ≤ 4) t)) (t 3) (by simp)
  rw [← hword,h4,h3] at hpre
  have hid := lowerGainCodeAt_prefix_idem S m 3
    (List.ofFn (historicalPrefixProject (by decide : 3 ≤ 4) t))
  rw [h3] at hid
  have hc := lowerGainCap3_prefix_congr S (originalLowerSourceTable S m e rho) rho
    _ _ (hpre.trans hid.symm)
  unfold lowerGainFourOld lowerGainFourNew
  rw [← hc]
  exact checkedCap_monotone S _ 4 _ _

def lowerGainFourCellSum (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 4 → Fin (m+1)) (N : ℕ) : ℝ :=
  ∑ p ∈ (firstExitAdmittedTuples 4
    (evenFirstExitPolicy (lowerGainPolicy S m e rho 3 N))
    (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^(startCutoff S.start:ℝ)))).filter
      (fun p => actualPrimeTupleLog N p ∈
        logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j),
    (∏ i, 1/((p i:ℝ)-1)) *
      lowerGainResidualDifference S m e rho 3 N (List.ofFn p).reverse *
        Real.log (N:ℝ) / singularSeries N

def lowerGainFourCellIntegral (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 4 → Fin (m+1)) : ℝ :=
  ∫ t in logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
      primeAffineGateRegion lowerGainFourForms
        (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j)),
    (primeOwnCubeGatedProfile (lowerGainFourNew S m e rho j) t -
      primeOwnCubeGatedProfile (lowerGainFourOld S m e rho j) t) *
      ∏ i, 1/t i

theorem lowerGainFour_cell_sum_eq (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (j : Fin 4 → Fin (m+1)) (N : ℕ)
    (hN : 1 < N) (hmargin : 2*(startCutoff S.start:ℝ) < baselineCap rho)
    (hcap : (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ)) :
    lowerGainFourCellSum S m e rho j N =
      ∑ p ∈ actualPrimeBoxTuples N (fun _ : Fin 4 => (S.epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)),
        (∏ i, 1/((p i:ℝ)-1)) *
        (if actualPrimeTupleLog N p ∈
          logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
          primeAffineGateRegion lowerGainFourForms
            (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j))
        then actualPrimeTupleOwnCubeMinus N (commonCap N) (lowerGainFourNew S m e rho j) p -
          actualPrimeTupleOwnCubeMinus N (commonCap N) (lowerGainFourOld S m e rho j) p
        else 0) := by
  unfold lowerGainFourCellSum
  rw [lowerGainAdmitted_four_cell_filter S m e rho N hN hmargin hcap j, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  let t := actualPrimeTupleLog N p
  have he : (t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
      StrictAnti t ∧ t 0+3*t 1 < baselineCap rho ∧
        t 0+t 1+t 2+3*t 3 < lowerGainFourOld S m e rho j) ↔
      t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
      primeAffineGateRegion lowerGainFourForms
        (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j)) := by
    simp only [mem_inter_iff,mem_lowerGainFourRegion]
  change (if t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
      StrictAnti t ∧ t 0+3*t 1 < baselineCap rho ∧
        t 0+t 1+t 2+3*t 3 < lowerGainFourOld S m e rho j
    then _ else (0:ℝ)) = _ *
      (if t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
        primeAffineGateRegion lowerGainFourForms
          (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j))
      then _ else (0:ℝ))
  by_cases h : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
      primeAffineGateRegion lowerGainFourForms
        (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j))
  · have h' := he.mpr h
    rw [if_pos h', if_pos h]
    have ht := h.1
    have hg := (mem_lowerGainFourRegion _ _ t).mp h.2
    have hOld : primeTupleOwnCubeForm t < lowerGainFourOld S m e rho j := by
      change (∑ i : Fin 4, t i) + 2*t (3:Fin 4) < lowerGainFourOld S m e rho j
      rw [Fin.sum_univ_four]
      linarith only [hg.2.2]
    have hNew := hOld.trans_le (lowerGainFourOld_le_new S m e rho j)
    have hpos := fun i => ((mem_actualPrimeBoxTuples_iff.mp hp) i).1.pos
    have ho := (actualPrimeTupleOwnCube_iff hN p hpos _).mpr hOld
    have hn := (actualPrimeTupleOwnCube_iff hN p hpos _).mpr hNew
    have h4 := lowerGainLevel_stage4_cell S m e rho N p j ht
    have h3 := lowerGainLevel_stage3_inherited_cell S m e rho N p
      (historicalPrefixProject (by decide : 3 ≤ 4) j)
      (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 3 ≤ 4) ht)
    change lowerGainLevel S m e rho 4 N (List.ofFn p).reverse =
      (N:ℝ)^(lowerGainFourNew S m e rho j) at h4
    change lowerGainLevel S m e rho 3 N (List.ofFn p).reverse =
      (N:ℝ)^(lowerGainFourOld S m e rho j) at h3
    rw [lowerGainResidualDifference_four _ _ _ _ _ _ (by simp), h4,h3]
    have hpProd : ((List.ofFn p).reverse.prod : ℝ) = (∏ i, p i : ℕ) := by
      rw [List.prod_reverse, List.prod_ofFn]
    have hpHead : (List.ofFn p).reverse.headD 0 = p (Fin.last 3) := by
      simp [List.ofFn_succ,Fin.last]
    rw [hpHead,hpProd]
    simp only [actualPrimeTupleOwnCubeMinus,if_pos ho,if_pos hn]
    ring
  · have h' := mt he.mp h
    rw [if_neg h', if_neg h, mul_zero]

theorem lowerGain_start_margin (S : CompactStart) (rho : ℝ) (hrho : rho ≤ 1/2500) :
    2*(startCutoff S.start:ℝ) < baselineCap rho := by
  cases S.start <;> norm_num [startCutoff,baselineCap] <;> linarith

theorem lowerGain_commonCap_cover (S : CompactStart) (N : ℕ) (hN : 1 < N) :
    (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hw : (startCutoff S.start:ℝ) ≤ 19/125 := by
    cases S.start <;> norm_num [startCutoff]
  exact (Real.rpow_le_rpow_of_exponent_le hN' hw).trans (Nat.le_ceil (cutoffH N))

theorem tendsto_lowerGainFourCellSum (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (hrho : rho ≤ 1/2500) (j : Fin 4 → Fin (m+1)) :
    Tendsto (lowerGainFourCellSum S m e rho j)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (lowerGainFourCellIntegral S m e rho j)) := by
  have ha : (0:ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by exact_mod_cast S.epsilon_lt_start
  have hN : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N}, 1<N :=
    (eventually_gt_atTop 1).filter_mono inf_le_left
  have hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N},
      (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ) :=
    hN.mono (fun N h => lowerGain_commonCap_cover S N h)
  have hl := tendsto_actualPrimeBoxOwnCubeMinus_weighted_difference_IcoCell_affineGates
    3 (S.epsilon:ℝ) (startCutoff S.start:ℝ) (lowerGainFourOld S m e rho j)
    (lowerGainFourNew S m e rho j) ha hab m j lowerGainFourForms
    (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j))
    lowerGainFourForms_ne_zero commonCap hcap
  apply hl.congr'
  filter_upwards [hN,hcap] with N hN hc
  exact (lowerGainFour_cell_sum_eq S m e rho j N hN
    (lowerGain_start_margin S rho hrho) hc).symm


/-- On the original admitted fourth region, both old and new own-cube
gates are already true. The limit is exactly the manuscript's ordinary
lower residual difference, not a second restoration integral. -/
theorem lowerGainFourCellIntegral_eq_raw (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (j : Fin 4 → Fin (m+1)) :
    lowerGainFourCellIntegral S m e rho j =
      ∫ t in logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
        primeAffineGateRegion lowerGainFourForms
          (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j)),
      (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last 3)) *
        (MathlibNt.SieveTheory.suzukiContinuousLowerFactor
            ((lowerGainFourNew S m e rho j - ∑ i, t i) / t (Fin.last 3)) -
          MathlibNt.SieveTheory.suzukiContinuousLowerFactor
            ((lowerGainFourOld S m e rho j - ∑ i, t i) / t (Fin.last 3))) *
        ∏ i, 1/t i := by
  unfold lowerGainFourCellIntegral
  apply setIntegral_congr_fun
    ((measurableSet_logPrimeMeshCell _ _ _ _).inter
      (measurableSet_primeAffineGateRegion _ _))
  intro t ht
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  have ha : (0:ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hu : 0 < t (Fin.last 3) :=
    ha.trans_le (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht.1) _).1
  have hg := (mem_lowerGainFourRegion _ _ t).mp ht.2
  have ho : primeTupleOwnCubeForm t < lowerGainFourOld S m e rho j := by
    change (∑ i : Fin 4, t i) + 2*t (3:Fin 4) < lowerGainFourOld S m e rho j
    rw [Fin.sum_univ_four]
    linarith only [hg.2.2]
  have hn := ho.trans_le (lowerGainFourOld_le_new S m e rho j)
  simp only [primeOwnCubeGatedProfile, if_pos ho, if_pos hn,
    primeTupleMinusProfile_of_ownCube hu ho.le, primeTupleMinusProfile_of_ownCube hu hn.le]
  ring

/-- The sum uses every cell of the common finite mesh, with exact
half-open ownership and no loss on a discrete internal boundary. -/
def lowerGainFourIntegral (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) : ℝ :=
  ∑ j : Fin 4 → Fin (m+1), lowerGainFourCellIntegral S m e rho j

theorem actualLowerStageGain_four_normalized_eq_cells
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ) :
    actualLowerStageGain S m e rho (startCutoff S.start:ℝ) 3 N *
      Real.log (N:ℝ) / singularSeries N =
      ∑ j : Fin 4 → Fin (m+1), lowerGainFourCellSum S m e rho j N := by
  rw [actualLowerStageGain_eq_compact_admitted_tuple_sum S m e rho
    (startCutoff S.start:ℝ) 3 N (by decide) (by decide), Finset.sum_mul, Finset.sum_div]
  simp only [lowerGainFourCellSum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _hp
  let t := actualPrimeTupleLog N p
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let v := (∏ i, 1/((p i:ℝ)-1)) *
    lowerGainResidualDifference S m e rho 3 N (List.ofFn p).reverse *
      Real.log (N:ℝ) / singularSeries N
  change (if ∀ i, t i ∈ Ico a b then v else 0) =
    ∑ j : Fin 4 → Fin (m+1), if t ∈ logPrimeMeshCell a b m j then v else 0
  have hab : a < b := by
    dsimp [a,b]
    exact_mod_cast S.epsilon_lt_start
  by_cases ht : ∀ i, t i ∈ Ico a b
  · have hb : t ∈ logPrimeBox (fun _ => a) (fun _ => b) :=
      mem_logPrimeBox.mpr ht
    obtain ⟨j,hj⟩ := exists_logPrimeMeshCell a b m hb
    rw [if_pos ht]
    symm
    calc
      _ = (if t ∈ logPrimeMeshCell a b m j then v else 0) := by
        apply Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        intro q _ hq
        apply if_neg
        intro hqmem
        exact hq (logPrimeMeshCell_unique hab.le hqmem hj)
      _ = v := if_pos hj
  · rw [if_neg ht]
    symm
    apply Finset.sum_eq_zero
    intro j _hj
    apply if_neg
    intro hj
    exact ht (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j hj))

/-- Both original starting cutoffs are instances of this true fourth-layer
ordinary gain limit, for the exact policy fixed before the even target. -/
theorem tendsto_actualLowerStageGain_four_normalized
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (hrho : rho ≤ 1/2500) :
    Tendsto (fun N : ℕ => actualLowerStageGain S m e rho
        (startCutoff S.start:ℝ) 3 N * Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (lowerGainFourIntegral S m e rho)) := by
  have hl := tendsto_finsetSum
    (Finset.univ : Finset (Fin 4 → Fin (m+1)))
    (fun j _ => tendsto_lowerGainFourCellSum S m e rho hrho j)
  change Tendsto _ _ (𝓝 (lowerGainFourIntegral S m e rho)) at hl
  apply hl.congr'
  exact Eventually.of_forall (fun N =>
    (actualLowerStageGain_four_normalized_eq_cells S m e rho N).symm)

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

