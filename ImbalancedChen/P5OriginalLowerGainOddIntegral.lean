import ImbalancedChen.P5OriginalLowerGainOddResidual

/-! F089 ordinary odd gains, on the very same original generated table
and the historical retained parent. Fixed eps, rho and mesh precede N. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor P5OriginalStartsCommonBetaCount
open P2LowerCapPlanIntegerRetention

def lowerGainThreeForms : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let E (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  ![E 1-E 0,E 2-E 1,E 0+(3:ℝ) • E 1]

def lowerGainThreeBounds (seed : ℝ) : Fin 3 → ℝ := ![0,0,seed]

theorem lowerGainThreeForms_ne_zero : ∀ i,lowerGainThreeForms i ≠ 0 := by
  intro i hi
  have h := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (fun j => (j.val:ℝ)+1)) hi
  fin_cases i <;> norm_num [lowerGainThreeForms] at h

theorem mem_lowerGainThreeRegion (seed : ℝ) (t : Fin 3 → ℝ) :
    t ∈ primeAffineGateRegion lowerGainThreeForms (lowerGainThreeBounds seed) ↔
      StrictAnti t ∧ t 0+3*t 1 < seed := by
  have hs : StrictAnti t ↔ t 1 < t 0 ∧ t 2 < t 1 := by
    constructor
    · intro h
      exact ⟨h (by decide),h (by decide)⟩
    · rintro ⟨h1,h2⟩
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      fin_cases i
      · exact h1
      · exact h2
  simp only [hs]
  simp [primeAffineGateRegion,lowerGainThreeForms,lowerGainThreeBounds,
    Fin.forall_fin_succ,and_assoc]

def lowerGainFiveForms : Fin 6 → (Fin 5 → ℝ) →L[ℝ] ℝ :=
  let E (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  ![E 1-E 0,E 2-E 1,E 3-E 2,E 4-E 3,E 0+(3:ℝ) • E 1,
    E 0+E 1+E 2+(3:ℝ) • E 3]

def lowerGainFiveBounds (seed C3 : ℝ) : Fin 6 → ℝ := ![0,0,0,0,seed,C3]

theorem lowerGainFiveForms_ne_zero : ∀ i,lowerGainFiveForms i ≠ 0 := by
  intro i hi
  have h := congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ => L (fun j => (j.val:ℝ)+1)) hi
  fin_cases i <;> norm_num [lowerGainFiveForms] at h

theorem mem_lowerGainFiveRegion (seed C3 : ℝ) (t : Fin 5 → ℝ) :
    t ∈ primeAffineGateRegion lowerGainFiveForms (lowerGainFiveBounds seed C3) ↔
      StrictAnti t ∧ t 0+3*t 1 < seed ∧ t 0+t 1+t 2+3*t 3 < C3 := by
  have hs : StrictAnti t ↔ t 1 < t 0 ∧ t 2 < t 1 ∧ t 3 < t 2 ∧ t 4 < t 3 := by
    constructor
    · intro h
      exact ⟨h (by decide),h (by decide),h (by decide),h (by decide)⟩
    · rintro ⟨h1,h2,h3,h4⟩
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
  simp only [hs]
  simp [primeAffineGateRegion,lowerGainFiveForms,lowerGainFiveBounds,
    Fin.forall_fin_succ,and_assoc]

def lowerGainThreeNew (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 3 → Fin (m+1)) : ℝ :=
  cap3 S (originalLowerSourceTable S m e rho) rho (lowerGainCellCode S m 3 j)

def lowerGainFiveThird (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) : ℝ :=
  lowerGainFourOld S m e rho (historicalPrefixProject (by decide : 4 ≤ 5) j)

def lowerGainFiveOld (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) : ℝ :=
  lowerGainFourNew S m e rho (historicalPrefixProject (by decide : 4 ≤ 5) j)

def lowerGainFiveNew (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) : ℝ :=
  cap5 S (originalLowerSourceTable S m e rho) rho (lowerGainCellCode S m 5 j)

theorem lowerGainThreeOld_le_new (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 3 → Fin (m+1)) :
    baselineCap rho ≤ lowerGainThreeNew S m e rho j :=
  checkedCap_monotone S _ 3 _ _

theorem lowerGainFiveThird_le_old (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) :
    lowerGainFiveThird S m e rho j ≤ lowerGainFiveOld S m e rho j :=
  lowerGainFourOld_le_new S m e rho _

theorem lowerGainFiveOld_le_new (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) :
    lowerGainFiveOld S m e rho j ≤ lowerGainFiveNew S m e rho j := by
  let t := logPrimeMeshLo (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by exact_mod_cast S.epsilon_lt_start
  have ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j := by
    apply mem_logPrimeMeshCell.mpr
    intro i
    exact ⟨le_rfl,(logPrimeMeshLoHi_bounds hab m j i).2.1⟩
  have hp := mem_logPrimeMeshCell_historicalPrefixProject (by decide : 4 ≤ 5) ht
  have h4 := lowerGainCodeAt_eq_cell S m 4 (by decide)
    (historicalPrefixProject (by decide : 4 ≤ 5) j)
    (historicalPrefixProject (by decide : 4 ≤ 5) t) hp
  have h5 := lowerGainCodeAt_eq_cell S m 5 (by decide) j t ht
  have hword : List.ofFn t =
      List.ofFn (historicalPrefixProject (by decide : 4 ≤ 5) t) ++ [t 4] := by
    simp [List.ofFn_succ,historicalPrefixProject]
  have hpre := lowerGainCodeAt_prefix_invariant S m 4
    (List.ofFn (historicalPrefixProject (by decide : 4 ≤ 5) t)) (t 4) (by simp)
  rw [← hword,h5,h4] at hpre
  have hid := lowerGainCodeAt_prefix_idem S m 4
    (List.ofFn (historicalPrefixProject (by decide : 4 ≤ 5) t))
  rw [h4] at hid
  have hc := lowerGainCap4_prefix_congr S (originalLowerSourceTable S m e rho) rho
    _ _ (hpre.trans hid.symm)
  unfold lowerGainFiveOld lowerGainFiveNew lowerGainFourNew
  rw [← hc]
  exact checkedCap_monotone S _ 5 _ _

/-- Both start cutoffs: the two odd rank ordinary gains share the same
positive weighted compact mesh sum. -/
def lowerGainOddCellSum (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (k : ℕ) (j : Fin (k+1) → Fin (m+1)) (N : ℕ) : ℝ :=
  ∑ p ∈ (firstExitAdmittedTuples (k+1)
    (evenFirstExitPolicy (lowerGainPolicy S m e rho k N))
    (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^(startCutoff S.start:ℝ)))).filter
      (fun p => actualPrimeTupleLog N p ∈
        logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j),
    (∏ i,1/((p i:ℝ)-1)) *
      lowerGainResidualDifference S m e rho k N (List.ofFn p).reverse *
        Real.log (N:ℝ) / singularSeries N

theorem actualLowerStageGain_odd_normalized_eq_cells
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N k : ℕ)
    (hk : 2 ≤ k) (hk5 : k+1 ≤ 5) :
    actualLowerStageGain S m e rho (startCutoff S.start:ℝ) k N *
      Real.log (N:ℝ) / singularSeries N =
      ∑ j : Fin (k+1) → Fin (m+1), lowerGainOddCellSum S m e rho k j N := by
  rw [actualLowerStageGain_eq_compact_admitted_tuple_sum S m e rho
    (startCutoff S.start:ℝ) k N hk hk5,Finset.sum_mul,Finset.sum_div]
  simp only [lowerGainOddCellSum,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _hp
  let t := actualPrimeTupleLog N p
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let v := (∏ i,1/((p i:ℝ)-1)) *
    lowerGainResidualDifference S m e rho k N (List.ofFn p).reverse *
      Real.log (N:ℝ) / singularSeries N
  change (if ∀ i,t i ∈ Ico a b then v else 0) =
    ∑ j : Fin (k+1) → Fin (m+1), if t ∈ logPrimeMeshCell a b m j then v else 0
  have hab : a < b := by dsimp [a,b]; exact_mod_cast S.epsilon_lt_start
  by_cases ht : ∀ i,t i ∈ Ico a b
  · have hb : t ∈ logPrimeBox (fun _ => a) (fun _ => b) := mem_logPrimeBox.mpr ht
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


/-- The literal rank-3 cell carries the original inherited cube(s)
and no new odd-rank cube. -/
def lowerGainThreeRegion (S : CompactStart) (m : ℕ) (_e : ℚ) (rho : ℝ)
    (j : Fin 3 → Fin (m+1)) : Set (Fin 3 → ℝ) :=
  logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
        primeAffineGateRegion lowerGainThreeForms (lowerGainThreeBounds (baselineCap rho))

theorem lowerGainThree_region_legal (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (j : Fin 3 → Fin (m+1)) (lambda : ℝ)
    (hlevel : baselineCap rho ≤ lambda)
    (t : Fin 3 → ℝ) (ht : t ∈ lowerGainThreeRegion S m e rho j) :
    (∑ i,t i)+t (Fin.last 2) < lambda := by
  have hg := (mem_lowerGainThreeRegion (baselineCap rho) t).mp ht.2
  have h21 : t 2 < t 1 := hg.1 (by decide : (1:Fin 3) < 2)
  change (∑ i : Fin 3,t i)+t (2:Fin 3) < lambda
  rw [Fin.sum_univ_three]
  linarith only [hg.2,h21,hlevel]

theorem lowerGainThree_cell_sum_eq (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (j : Fin 3 → Fin (m+1)) (N : ℕ)
    (hN : 1 < N) (hmargin : 2*(startCutoff S.start:ℝ) < baselineCap rho)
    (hcap : (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ)) :
    lowerGainOddCellSum S m e rho 2 j N =
      lowerGainPlusCellSum 2 N (commonCap N) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
        (baselineCap rho) (lowerGainThreeRegion S m e rho j) -
      lowerGainPlusCellSum 2 N (commonCap N) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
        (lowerGainThreeNew S m e rho j) (lowerGainThreeRegion S m e rho j) := by
  unfold lowerGainOddCellSum lowerGainPlusCellSum
  rw [lowerGainAdmitted_three_cell_filter S m e rho N hN hmargin hcap j,
    Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  let t := actualPrimeTupleLog N p
  have he : (t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
      StrictAnti t ∧ t 0+3*t 1 < baselineCap rho) ↔
      t ∈ lowerGainThreeRegion S m e rho j := by
    exact ⟨fun h => ⟨h.1,(mem_lowerGainThreeRegion (baselineCap rho) t).mpr h.2⟩,
      fun h => ⟨h.1,(mem_lowerGainThreeRegion (baselineCap rho) t).mp h.2⟩⟩
  change (if t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
      StrictAnti t ∧ t 0+3*t 1 < baselineCap rho
    then _ else (0:ℝ)) =
      _ * (if t ∈ lowerGainThreeRegion S m e rho j then _ else (0:ℝ)) -
      _ * (if t ∈ lowerGainThreeRegion S m e rho j then _ else (0:ℝ))
  by_cases h : t ∈ lowerGainThreeRegion S m e rho j
  · have h' := he.mpr h
    rw [if_pos h',if_pos h,if_pos h]
    have ht := h.1
    have hold := lowerGainLevel_stage2_eq_seed S m e rho N p
    have hnew := lowerGainLevel_stage3_cell S m e rho N p j ht
    change lowerGainLevel S m e rho 2 N (List.ofFn p).reverse = (N:ℝ)^(baselineCap rho) at hold
    change lowerGainLevel S m e rho 3 N (List.ofFn p).reverse = (N:ℝ)^(lowerGainThreeNew S m e rho j) at hnew
    rw [lowerGainResidualDifference_three _ _ _ _ _ _ (by simp),hold,hnew]
    have hpProd : ((List.ofFn p).reverse.prod : ℝ) = (∏ i,p i : ℕ) := by
      rw [List.prod_reverse,List.prod_ofFn]
    have hpHead : (List.ofFn p).reverse.headD 0 = p (Fin.last 2) := by
      simp [List.ofFn_succ,Fin.last]
    rw [hpHead,hpProd]
    unfold lowerGainPlusResidual
    ring
  · have h' := mt he.mp h
    simp only [if_neg h',if_neg h,mul_zero,sub_zero]

/-- Integral difference on the SAME original parent region. -/
def lowerGainThreeCellIntegral (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 3 → Fin (m+1)) : ℝ :=
    (∫ t in lowerGainThreeRegion S m e rho j, lowerGainPlusProfile (baselineCap rho) t * ∏ i,1/t i) -
    (∫ t in lowerGainThreeRegion S m e rho j, lowerGainPlusProfile (lowerGainThreeNew S m e rho j) t * ∏ i,1/t i)

theorem tendsto_lowerGainThreeCellSum (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (hrho : rho ≤ 1/2500) (j : Fin 3 → Fin (m+1)) :
    Tendsto (lowerGainOddCellSum S m e rho 2 j)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (lowerGainThreeCellIntegral S m e rho j)) := by
  have ha : (0:ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by exact_mod_cast S.epsilon_lt_start
  have hN : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N}, 1<N :=
    (eventually_gt_atTop 1).filter_mono inf_le_left
  have hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N},
      (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ) :=
    hN.mono (fun N h => lowerGain_commonCap_cover S N h)
  have ho := tendsto_lowerGainPlusCellSum 2 (S.epsilon:ℝ) (startCutoff S.start:ℝ)
    (baselineCap rho) ha hab m j lowerGainThreeForms (lowerGainThreeBounds (baselineCap rho))
    lowerGainThreeForms_ne_zero
    (lowerGainThree_region_legal S m e rho j _ le_rfl) commonCap hcap
  have hn := tendsto_lowerGainPlusCellSum 2 (S.epsilon:ℝ) (startCutoff S.start:ℝ)
    (lowerGainThreeNew S m e rho j) ha hab m j lowerGainThreeForms (lowerGainThreeBounds (baselineCap rho))
    lowerGainThreeForms_ne_zero
    (lowerGainThree_region_legal S m e rho j _ (lowerGainThreeOld_le_new S m e rho j)) commonCap hcap
  have hlim := ho.sub hn
  change Tendsto _ _ (𝓝 (lowerGainThreeCellIntegral S m e rho j)) at hlim
  apply hlim.congr'
  filter_upwards [hN,hcap] with N hN hc
  exact (lowerGainThree_cell_sum_eq S m e rho j N hN
    (lowerGain_start_margin S rho hrho) hc).symm

def lowerGainThreeIntegral (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) : ℝ :=
  ∑ j : Fin 3 → Fin (m+1),lowerGainThreeCellIntegral S m e rho j

theorem tendsto_actualLowerStageGain_three_normalized
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (hrho : rho ≤ 1/2500) :
    Tendsto (fun N : ℕ => actualLowerStageGain S m e rho
        (startCutoff S.start:ℝ) 2 N * Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (lowerGainThreeIntegral S m e rho)) := by
  have hl := tendsto_finsetSum (Finset.univ : Finset (Fin 3 → Fin (m+1)))
    (fun j _ => tendsto_lowerGainThreeCellSum S m e rho hrho j)
  change Tendsto _ _ (𝓝 (lowerGainThreeIntegral S m e rho)) at hl
  apply hl.congr'
  exact Eventually.of_forall (fun N =>
    (actualLowerStageGain_odd_normalized_eq_cells S m e rho N 2 (by decide) (by decide)).symm)

/-- The literal rank-5 cell carries the original inherited cube(s)
and no new odd-rank cube. -/
def lowerGainFiveRegion (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) : Set (Fin 5 → ℝ) :=
  logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
        primeAffineGateRegion lowerGainFiveForms (lowerGainFiveBounds (baselineCap rho) (lowerGainFiveThird S m e rho j))

theorem lowerGainFive_region_legal (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (j : Fin 5 → Fin (m+1)) (lambda : ℝ)
    (hlevel : lowerGainFiveOld S m e rho j ≤ lambda)
    (t : Fin 5 → ℝ) (ht : t ∈ lowerGainFiveRegion S m e rho j) :
    (∑ i,t i)+t (Fin.last 4) < lambda := by
  have hg := (mem_lowerGainFiveRegion (baselineCap rho) (lowerGainFiveThird S m e rho j) t).mp ht.2
  have h54 : t 4 < t 3 := hg.1 (by decide : (3:Fin 5) < 4)
  have hc := lowerGainFiveThird_le_old S m e rho j
  change (∑ i : Fin 5,t i)+t (4:Fin 5) < lambda
  have hsum : (∑ i : Fin 5,t i) = t 0+t 1+t 2+t 3+t 4 := by
    simp [Fin.sum_univ_succ]; ring
  rw [hsum]
  linarith only [hg.2.2,h54,hc,hlevel]

theorem lowerGainFive_cell_sum_eq (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (j : Fin 5 → Fin (m+1)) (N : ℕ)
    (hN : 1 < N) (hmargin : 2*(startCutoff S.start:ℝ) < baselineCap rho)
    (hcap : (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ)) :
    lowerGainOddCellSum S m e rho 4 j N =
      lowerGainPlusCellSum 4 N (commonCap N) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
        (lowerGainFiveOld S m e rho j) (lowerGainFiveRegion S m e rho j) -
      lowerGainPlusCellSum 4 N (commonCap N) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
        (lowerGainFiveNew S m e rho j) (lowerGainFiveRegion S m e rho j) := by
  unfold lowerGainOddCellSum lowerGainPlusCellSum
  rw [lowerGainAdmitted_five_cell_filter S m e rho N hN hmargin hcap j,
    Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  let t := actualPrimeTupleLog N p
  have he : (t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
      StrictAnti t ∧ t 0+3*t 1 < baselineCap rho ∧
        t 0+t 1+t 2+3*t 3 < lowerGainFiveThird S m e rho j) ↔
      t ∈ lowerGainFiveRegion S m e rho j := by
    exact ⟨fun h => ⟨h.1,(mem_lowerGainFiveRegion (baselineCap rho)
        (lowerGainFiveThird S m e rho j) t).mpr h.2⟩,
      fun h => ⟨h.1,(mem_lowerGainFiveRegion (baselineCap rho)
        (lowerGainFiveThird S m e rho j) t).mp h.2⟩⟩
  change (if t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
      StrictAnti t ∧ t 0+3*t 1 < baselineCap rho ∧
        t 0+t 1+t 2+3*t 3 < lowerGainFiveThird S m e rho j
    then _ else (0:ℝ)) =
      _ * (if t ∈ lowerGainFiveRegion S m e rho j then _ else (0:ℝ)) -
      _ * (if t ∈ lowerGainFiveRegion S m e rho j then _ else (0:ℝ))
  by_cases h : t ∈ lowerGainFiveRegion S m e rho j
  · have h' := he.mpr h
    rw [if_pos h',if_pos h,if_pos h]
    have ht := h.1
    have hold := lowerGainLevel_stage4_inherited_cell S m e rho N p
      (historicalPrefixProject (by decide : 4 ≤ 5) j)
      (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 4 ≤ 5) ht)
    have hnew := lowerGainLevel_stage5_cell S m e rho N p j ht
    change lowerGainLevel S m e rho 4 N (List.ofFn p).reverse = (N:ℝ)^(lowerGainFiveOld S m e rho j) at hold
    change lowerGainLevel S m e rho 5 N (List.ofFn p).reverse = (N:ℝ)^(lowerGainFiveNew S m e rho j) at hnew
    rw [lowerGainResidualDifference_five _ _ _ _ _ _ (by simp),hold,hnew]
    have hpProd : ((List.ofFn p).reverse.prod : ℝ) = (∏ i,p i : ℕ) := by
      rw [List.prod_reverse,List.prod_ofFn]
    have hpHead : (List.ofFn p).reverse.headD 0 = p (Fin.last 4) := by
      simp [List.ofFn_succ,Fin.last]
    rw [hpHead,hpProd]
    unfold lowerGainPlusResidual
    ring
  · have h' := mt he.mp h
    simp only [if_neg h',if_neg h,mul_zero,sub_zero]

/-- Integral difference on the SAME original parent region. -/
def lowerGainFiveCellIntegral (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) : ℝ :=
    (∫ t in lowerGainFiveRegion S m e rho j, lowerGainPlusProfile (lowerGainFiveOld S m e rho j) t * ∏ i,1/t i) -
    (∫ t in lowerGainFiveRegion S m e rho j, lowerGainPlusProfile (lowerGainFiveNew S m e rho j) t * ∏ i,1/t i)

theorem tendsto_lowerGainFiveCellSum (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (hrho : rho ≤ 1/2500) (j : Fin 5 → Fin (m+1)) :
    Tendsto (lowerGainOddCellSum S m e rho 4 j)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (lowerGainFiveCellIntegral S m e rho j)) := by
  have ha : (0:ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by exact_mod_cast S.epsilon_lt_start
  have hN : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N}, 1<N :=
    (eventually_gt_atTop 1).filter_mono inf_le_left
  have hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N},
      (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ) :=
    hN.mono (fun N h => lowerGain_commonCap_cover S N h)
  have ho := tendsto_lowerGainPlusCellSum 4 (S.epsilon:ℝ) (startCutoff S.start:ℝ)
    (lowerGainFiveOld S m e rho j) ha hab m j lowerGainFiveForms (lowerGainFiveBounds (baselineCap rho) (lowerGainFiveThird S m e rho j))
    lowerGainFiveForms_ne_zero
    (lowerGainFive_region_legal S m e rho j _ le_rfl) commonCap hcap
  have hn := tendsto_lowerGainPlusCellSum 4 (S.epsilon:ℝ) (startCutoff S.start:ℝ)
    (lowerGainFiveNew S m e rho j) ha hab m j lowerGainFiveForms (lowerGainFiveBounds (baselineCap rho) (lowerGainFiveThird S m e rho j))
    lowerGainFiveForms_ne_zero
    (lowerGainFive_region_legal S m e rho j _ (lowerGainFiveOld_le_new S m e rho j)) commonCap hcap
  have hlim := ho.sub hn
  change Tendsto _ _ (𝓝 (lowerGainFiveCellIntegral S m e rho j)) at hlim
  apply hlim.congr'
  filter_upwards [hN,hcap] with N hN hc
  exact (lowerGainFive_cell_sum_eq S m e rho j N hN
    (lowerGain_start_margin S rho hrho) hc).symm

def lowerGainFiveIntegral (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) : ℝ :=
  ∑ j : Fin 5 → Fin (m+1),lowerGainFiveCellIntegral S m e rho j

theorem tendsto_actualLowerStageGain_five_normalized
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (hrho : rho ≤ 1/2500) :
    Tendsto (fun N : ℕ => actualLowerStageGain S m e rho
        (startCutoff S.start:ℝ) 4 N * Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (lowerGainFiveIntegral S m e rho)) := by
  have hl := tendsto_finsetSum (Finset.univ : Finset (Fin 5 → Fin (m+1)))
    (fun j _ => tendsto_lowerGainFiveCellSum S m e rho hrho j)
  change Tendsto _ _ (𝓝 (lowerGainFiveIntegral S m e rho)) at hl
  apply hl.congr'
  exact Eventually.of_forall (fun N =>
    (actualLowerStageGain_odd_normalized_eq_cells S m e rho N 4 (by decide) (by decide)).symm)


/-- The six fixed-mesh integrals in F089 have exactly the original
multiplicities, with the common buffer and common source selector. -/
theorem tendsto_actualLowerStageGain_grouped_normalized
    (Sa Sh : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (hrho : rho ≤ 1/2500) :
    Tendsto (fun N : ℕ =>
      (3*(actualLowerStageGain Sa m e rho (417/5000) 2 N +
          actualLowerStageGain Sa m e rho (417/5000) 3 N +
          actualLowerStageGain Sa m e rho (417/5000) 4 N) +
        (actualLowerStageGain Sh m e rho (19/125) 2 N +
          actualLowerStageGain Sh m e rho (19/125) 3 N +
          actualLowerStageGain Sh m e rho (19/125) 4 N)) *
        Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (3*(lowerGainThreeIntegral Sa m e rho + lowerGainFourIntegral Sa m e rho +
          lowerGainFiveIntegral Sa m e rho) +
        (lowerGainThreeIntegral Sh m e rho + lowerGainFourIntegral Sh m e rho +
          lowerGainFiveIntegral Sh m e rho))) := by
  have ha3 := tendsto_actualLowerStageGain_three_normalized Sa m e rho hrho
  have ha4 := tendsto_actualLowerStageGain_four_normalized Sa m e rho hrho
  have ha5 := tendsto_actualLowerStageGain_five_normalized Sa m e rho hrho
  have hh3 := tendsto_actualLowerStageGain_three_normalized Sh m e rho hrho
  have hh4 := tendsto_actualLowerStageGain_four_normalized Sh m e rho hrho
  have hh5 := tendsto_actualLowerStageGain_five_normalized Sh m e rho hrho
  have ha := (ha3.add ha4).add ha5
  have hh := (hh3.add hh4).add hh5
  apply ((ha.const_mul 3).add hh).congr'
  exact Eventually.of_forall (fun N => by
    dsimp only
    rw [hSa,hSh]
    norm_num [startCutoff]
    ring)

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

