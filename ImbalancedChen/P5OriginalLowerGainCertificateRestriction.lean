import ImbalancedChen.P5OriginalLowerGainOddIntegral
import ImbalancedChen.P1HistoricalFifthJointIntegralSign

/-! F089 numerical lower bounds: certificate subsets may be omitted
only on the actual same-policy nonnegative ordinary gain integrands.
This file proves positivity and whole-cell subset admission; it does
not transport any historical numeric endpoint across different caps. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor
open MathlibNt.SieveTheory

private theorem lowerGainCell_coord_pos (S : CompactStart) (m d : ℕ)
    (j : Fin d → Fin (m+1)) (t : Fin d → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (i : Fin d) : 0 < t i := by
  have ha : (0:ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  exact ha.trans_le (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht) i).1

/-- Actual upper Rosser factor is antitone on the strict legal region;
no approximation or comparison between different causal histories. -/
theorem lowerGainPlusProfile_antitone {k : ℕ}
    (t : Fin (k+1) → ℝ) (hu : 0 < t (Fin.last k))
    {old new : ℝ} (hlevel : old ≤ new)
    (hlegal : (∑ i,t i)+t (Fin.last k) < old) :
    lowerGainPlusProfile new t ≤ lowerGainPlusProfile old t := by
  let x := (old-∑ i,t i)/t (Fin.last k)
  let y := (new-∑ i,t i)/t (Fin.last k)
  have hx : 1 < x := (lt_div_iff₀ hu).mpr (by linarith)
  have hxy : x ≤ y := div_le_div_of_nonneg_right (sub_le_sub_right hlevel _) hu.le
  have hy := hx.trans_le hxy
  have h := OriginalU2CoupledRecurrenceSourceOnly.upper_antitone_gt_one
    (show x ∈ Ioi (1:ℝ) from hx) (show y ∈ Ioi (1:ℝ) from hy) hxy
  have hF : suzukiContinuousUpperFactor y ≤ suzukiContinuousUpperFactor x := by
    unfold OriginalU2CoupledRecurrenceSourceOnly.upper at h
    have hp := OriginalU2CoupledRecurrenceSourceOnly.A_pos
    have hh := mul_le_mul_of_nonneg_right h hp.le
    simpa only [div_mul_cancel₀ _ hp.ne'] using hh
  exact mul_le_mul_of_nonneg_left hF (by positivity)

private theorem lowerGainPlus_integrable_cell {k r : ℕ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (m : ℕ) (j : Fin (k+1) → Fin (m+1))
    (L : Fin r → (Fin (k+1) → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ) (lambda : ℝ)
    (hlegal : ∀ t ∈ logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c,
      (∑ i,t i)+t (Fin.last k) < lambda) :
    IntegrableOn (fun t => lowerGainPlusProfile lambda t * ∏ i,1/t i)
      (logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c) := by
  have he := (integrableOn_logPrimeBox_test_cube ha
    (lowerGainPlusExtended lambda)
    (continuousOn_lowerGainPlusExtended ha lambda)).mono_set
      (show logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c ⊆
        logPrimeBox (fun _ : Fin (k+1) => a) (fun _ => b) from
        fun _ ht => logPrimeMeshCell_subset_box hab m j ht.1)
  apply he.congr_fun _ ((measurableSet_logPrimeMeshCell _ _ _ _).inter
    (measurableSet_primeAffineGateRegion _ _))
  intro t ht
  dsimp only
  have hu := ha.trans_le
    (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht.1) (Fin.last k)).1
  rw [lowerGainPlusExtended_eq_profile lambda t hu (hlegal t ht)]

theorem lowerGainThreeCellIntegral_eq_difference
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 3 → Fin (m+1)) :
    lowerGainThreeCellIntegral S m e rho j =
      ∫ t in lowerGainThreeRegion S m e rho j,
        (lowerGainPlusProfile (baselineCap rho) t -
          lowerGainPlusProfile (lowerGainThreeNew S m e rho j) t) * ∏ i,1/t i := by
  have ha : (0:ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  unfold lowerGainThreeCellIntegral lowerGainThreeRegion
  rw [← integral_sub
    (lowerGainPlus_integrable_cell ha hab m j lowerGainThreeForms
      (lowerGainThreeBounds (baselineCap rho)) (baselineCap rho)
      (lowerGainThree_region_legal S m e rho j _ le_rfl))
    (lowerGainPlus_integrable_cell ha hab m j lowerGainThreeForms
      (lowerGainThreeBounds (baselineCap rho)) (lowerGainThreeNew S m e rho j)
      (lowerGainThree_region_legal S m e rho j _ (lowerGainThreeOld_le_new S m e rho j)))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by ring)

theorem lowerGainFiveCellIntegral_eq_difference
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) :
    lowerGainFiveCellIntegral S m e rho j =
      ∫ t in lowerGainFiveRegion S m e rho j,
        (lowerGainPlusProfile (lowerGainFiveOld S m e rho j) t -
          lowerGainPlusProfile (lowerGainFiveNew S m e rho j) t) * ∏ i,1/t i := by
  have ha : (0:ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  unfold lowerGainFiveCellIntegral lowerGainFiveRegion
  rw [← integral_sub
    (lowerGainPlus_integrable_cell ha hab m j lowerGainFiveForms
      (lowerGainFiveBounds (baselineCap rho) (lowerGainFiveThird S m e rho j))
      (lowerGainFiveOld S m e rho j)
      (lowerGainFive_region_legal S m e rho j _ le_rfl))
    (lowerGainPlus_integrable_cell ha hab m j lowerGainFiveForms
      (lowerGainFiveBounds (baselineCap rho) (lowerGainFiveThird S m e rho j))
      (lowerGainFiveNew S m e rho j)
      (lowerGainFive_region_legal S m e rho j _ (lowerGainFiveOld_le_new S m e rho j)))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by ring)

theorem lowerGainThreeCellIntegral_nonneg
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 3 → Fin (m+1)) : 0 ≤ lowerGainThreeCellIntegral S m e rho j := by
  rw [lowerGainThreeCellIntegral_eq_difference]
  apply setIntegral_nonneg ((measurableSet_logPrimeMeshCell _ _ _ _).inter
    (measurableSet_primeAffineGateRegion _ _))
  intro t ht
  have hp := lowerGainCell_coord_pos S m 3 j t ht.1
  exact mul_nonneg (sub_nonneg.mpr (lowerGainPlusProfile_antitone t (hp _)
    (lowerGainThreeOld_le_new S m e rho j)
    (lowerGainThree_region_legal S m e rho j _ le_rfl t ht)))
    (Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (hp i).le))

theorem lowerGainFourCellIntegral_nonneg
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 4 → Fin (m+1)) : 0 ≤ lowerGainFourCellIntegral S m e rho j := by
  unfold lowerGainFourCellIntegral
  apply setIntegral_nonneg ((measurableSet_logPrimeMeshCell _ _ _ _).inter
    (measurableSet_primeAffineGateRegion _ _))
  intro t ht
  have hp := lowerGainCell_coord_pos S m 4 j t ht.1
  exact mul_nonneg (sub_nonneg.mpr (p1PrimeOwnCubeGatedProfile_mono t (hp _)
    (lowerGainFourOld_le_new S m e rho j)))
    (Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (hp i).le))

theorem lowerGainFiveCellIntegral_nonneg
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) : 0 ≤ lowerGainFiveCellIntegral S m e rho j := by
  rw [lowerGainFiveCellIntegral_eq_difference]
  apply setIntegral_nonneg ((measurableSet_logPrimeMeshCell _ _ _ _).inter
    (measurableSet_primeAffineGateRegion _ _))
  intro t ht
  have hp := lowerGainCell_coord_pos S m 5 j t ht.1
  exact mul_nonneg (sub_nonneg.mpr (lowerGainPlusProfile_antitone t (hp _)
    (lowerGainFiveOld_le_new S m e rho j)
    (lowerGainFive_region_legal S m e rho j _ le_rfl t ht)))
    (Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (hp i).le))

/-- Omitting unselected cells is legal for all three actual integrals.
The finite sum is over exactly the current common mesh. -/
theorem lowerGain_selected_cells_le
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (J3 : Finset (Fin 3 → Fin (m+1))) (J4 : Finset (Fin 4 → Fin (m+1)))
    (J5 : Finset (Fin 5 → Fin (m+1))) :
    (∑ j ∈ J3,lowerGainThreeCellIntegral S m e rho j) +
    (∑ j ∈ J4,lowerGainFourCellIntegral S m e rho j) +
    (∑ j ∈ J5,lowerGainFiveCellIntegral S m e rho j) ≤
      lowerGainThreeIntegral S m e rho + lowerGainFourIntegral S m e rho +
        lowerGainFiveIntegral S m e rho := by
  unfold lowerGainThreeIntegral lowerGainFourIntegral lowerGainFiveIntegral
  exact add_le_add
    (add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J3)
        (fun j _ _ => lowerGainThreeCellIntegral_nonneg S m e rho j))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J4)
        (fun j _ _ => lowerGainFourCellIntegral_nonneg S m e rho j)))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J5)
      (fun j _ _ => lowerGainFiveCellIntegral_nonneg S m e rho j))


/-- A historical slab lying inside one actual joint cell may contribute
its own integral, without requiring the rest of the cell to be covered. -/
private theorem lowerGainPlus_subregion_le {k r : ℕ} {a b : ℝ}
    (ha : 0<a) (hab : a<b) (m : ℕ) (j : Fin (k+1) → Fin (m+1))
    (L : Fin r → (Fin (k+1) → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (old new : ℝ) (hle : old ≤ new)
    (hlegal : ∀ t ∈ logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c,
      (∑ i,t i)+t (Fin.last k) < old)
    (R : Set (Fin (k+1) → ℝ))
    (hR : R ⊆ logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c) :
    (∫ t in R, (lowerGainPlusProfile old t-lowerGainPlusProfile new t) * ∏ i,1/t i) ≤
      ∫ t in logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c,
        (lowerGainPlusProfile old t-lowerGainPlusProfile new t) * ∏ i,1/t i := by
  let D := logPrimeMeshCell a b m j ∩ primeAffineGateRegion L c
  let f := fun t : Fin (k+1) → ℝ =>
    (lowerGainPlusProfile old t-lowerGainPlusProfile new t) * ∏ i,1/t i
  have hi : IntegrableOn f D := by
    have ho := lowerGainPlus_integrable_cell ha hab m j L c old hlegal
    have hn := lowerGainPlus_integrable_cell ha hab m j L c new
      (fun t ht => (hlegal t ht).trans_le hle)
    have heq : f =
        (fun t => lowerGainPlusProfile old t * ∏ i,1/t i) -
        (fun t => lowerGainPlusProfile new t * ∏ i,1/t i) := by
      funext t
      simp only [f,Pi.sub_apply,sub_mul]
    rw [heq]
    exact ho.sub hn
  have hD : MeasurableSet D :=
    (measurableSet_logPrimeMeshCell _ _ _ _).inter (measurableSet_primeAffineGateRegion _ _)
  have hf : ∀ᵐ t ∂volume.restrict D, 0 ≤ f t := by
    filter_upwards [ae_restrict_mem hD] with t ht
    have hp (i : Fin (k+1)) : 0<t i :=
      ha.trans_le (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht.1) i).1
    exact mul_nonneg (sub_nonneg.mpr (lowerGainPlusProfile_antitone t
      (hp _) hle (hlegal t ht))) (Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (hp i).le))
  exact setIntegral_mono_set hi hf (Eventually.of_forall (fun _ ht => hR ht))

theorem lowerGainThree_subregion_le
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 3 → Fin (m+1)) (R : Set (Fin 3 → ℝ))
    (hR : R ⊆ lowerGainThreeRegion S m e rho j) :
    (∫ t in R, (lowerGainPlusProfile (baselineCap rho) t -
      lowerGainPlusProfile (lowerGainThreeNew S m e rho j) t) * ∏ i,1/t i) ≤
      lowerGainThreeCellIntegral S m e rho j := by
  rw [lowerGainThreeCellIntegral_eq_difference]
  exact lowerGainPlus_subregion_le
    (by exact_mod_cast S.epsilon_pos) (by exact_mod_cast S.epsilon_lt_start)
    m j lowerGainThreeForms (lowerGainThreeBounds (baselineCap rho))
    _ _ (lowerGainThreeOld_le_new S m e rho j)
    (lowerGainThree_region_legal S m e rho j _ le_rfl) R hR

theorem lowerGainFive_subregion_le
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 5 → Fin (m+1)) (R : Set (Fin 5 → ℝ))
    (hR : R ⊆ lowerGainFiveRegion S m e rho j) :
    (∫ t in R, (lowerGainPlusProfile (lowerGainFiveOld S m e rho j) t -
      lowerGainPlusProfile (lowerGainFiveNew S m e rho j) t) * ∏ i,1/t i) ≤
      lowerGainFiveCellIntegral S m e rho j := by
  rw [lowerGainFiveCellIntegral_eq_difference]
  exact lowerGainPlus_subregion_le
    (by exact_mod_cast S.epsilon_pos) (by exact_mod_cast S.epsilon_lt_start)
    m j lowerGainFiveForms
    (lowerGainFiveBounds (baselineCap rho) (lowerGainFiveThird S m e rho j))
    _ _ (lowerGainFiveOld_le_new S m e rho j)
    (lowerGainFive_region_legal S m e rho j _ le_rfl) R hR

theorem lowerGainFour_subregion_le
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (j : Fin 4 → Fin (m+1)) (R : Set (Fin 4 → ℝ)) (hRm : MeasurableSet R)
    (hR : R ⊆ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
      primeAffineGateRegion lowerGainFourForms
        (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j))) :
    (∫ t in R,
      (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last 3)) *
        (suzukiContinuousLowerFactor
          ((lowerGainFourNew S m e rho j - ∑ i,t i)/t (Fin.last 3)) -
        suzukiContinuousLowerFactor
          ((lowerGainFourOld S m e rho j - ∑ i,t i)/t (Fin.last 3))) *
      ∏ i,1/t i) ≤ lowerGainFourCellIntegral S m e rho j := by
  let D := logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∩
      primeAffineGateRegion lowerGainFourForms
        (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j))
  let f := fun t : Fin 4 → ℝ =>
    (primeOwnCubeGatedProfile (lowerGainFourNew S m e rho j) t -
      primeOwnCubeGatedProfile (lowerGainFourOld S m e rho j) t) * ∏ i,1/t i
  have ha : (0:ℝ)<S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by exact_mod_cast S.epsilon_lt_start
  have hi : IntegrableOn f D := by
    have hn := integrableOn_primeOwnCubeGatedProfile_IcoCell ha hab
      (lowerGainFourNew S m e rho j) m j lowerGainFourForms
      (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j))
    have ho := integrableOn_primeOwnCubeGatedProfile_IcoCell ha hab
      (lowerGainFourOld S m e rho j) m j lowerGainFourForms
      (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j))
    have heq : f =
        (fun t => primeOwnCubeGatedProfile (lowerGainFourNew S m e rho j) t * ∏ i,1/t i) -
        (fun t => primeOwnCubeGatedProfile (lowerGainFourOld S m e rho j) t * ∏ i,1/t i) := by
      funext t
      simp only [f,Pi.sub_apply,sub_mul]
    rw [heq]
    exact hn.sub ho
  have hD : MeasurableSet D :=
    (measurableSet_logPrimeMeshCell _ _ _ _).inter (measurableSet_primeAffineGateRegion _ _)
  have hf : ∀ᵐ t ∂volume.restrict D, 0 ≤ f t := by
    filter_upwards [ae_restrict_mem hD] with t ht
    have hp := lowerGainCell_coord_pos S m 4 j t ht.1
    exact mul_nonneg (sub_nonneg.mpr (p1PrimeOwnCubeGatedProfile_mono t (hp _)
      (lowerGainFourOld_le_new S m e rho j)))
      (Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (hp i).le))
  have hmono := setIntegral_mono_set hi hf
    (show R ≤ᵐ[volume] D from Eventually.of_forall (fun _ ht => hR ht))
  change (∫ t in R,f t) ≤ lowerGainFourCellIntegral S m e rho j at hmono
  refine le_trans (le_of_eq ?_) hmono
  apply setIntegral_congr_fun hRm
  intro t ht
  have htD := hR ht
  have hu := lowerGainCell_coord_pos S m 4 j t htD.1 (Fin.last 3)
  have hg := (mem_lowerGainFourRegion _ _ t).mp htD.2
  have ho : primeTupleOwnCubeForm t < lowerGainFourOld S m e rho j := by
    change (∑ i : Fin 4,t i)+2*t (3:Fin 4) < lowerGainFourOld S m e rho j
    rw [Fin.sum_univ_four]
    linarith only [hg.2.2]
  have hn := ho.trans_le (lowerGainFourOld_le_new S m e rho j)
  dsimp only [f]
  simp only [primeOwnCubeGatedProfile,if_pos ho,if_pos hn,
    primeTupleMinusProfile_of_ownCube hu ho.le,primeTupleMinusProfile_of_ownCube hu hn.le]
  ring

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

