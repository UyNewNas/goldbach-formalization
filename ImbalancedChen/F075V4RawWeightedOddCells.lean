import ImbalancedChen.F075V4RawFiniteArithmeticBridge
import ImbalancedChen.P5OriginalLowerGainOddIntegral

/-!
F075.raw.rev1: pay the finite continuous source comparison on the literal
reciprocal-totient weighted prime boxes and on the original rank 3/5 cells.
The coarse mesh and its history are fixed first. A single source depth
and a single N threshold then work for all cells of that fixed mesh.
Source candidate only; finite arithmetic rank truncation is not asserted.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor
open P5OriginalStartsCommonBetaCount

/-- The original actual prime box and gate, with only the evaluated
continuous residual replaced by its finite source profile. -/
def f075FiniteOddGainCellSum (k d N : ℕ) (a b parent child : ℝ)
    (R : Set (Fin (k+1) → ℝ)) : ℝ :=
  ∑ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b),
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      (if actualPrimeTupleLog N p ∈ R then
        f075FiniteOddSourceProfile d parent (actualPrimeTupleLog N p) -
          f075FiniteOddSourceProfile d child (actualPrimeTupleLog N p)
        else 0)

/-- Absolute error is paid by the genuine total reciprocal-totient mass
of the enclosing prime box. This is a fixed-positive-cutoff estimate,
not an estimate uniform over shrinking coarse cutoffs. -/
theorem exists_f075_odd_cell_finite_source_threshold
    (k : ℕ) (a b parent child eta : ℝ) (ha : 0 < a) (hab : a < b)
    (heta : 0 < eta) (R : Set (Fin (k+1) → ℝ))
    (hp : ∀ t ∈ R, (∑ i,t i) + t (Fin.last k) < parent)
    (hc : ∀ t ∈ R, (∑ i,t i) + t (Fin.last k) < child) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ d N : ℕ, d0 ≤ d → N0 ≤ N → Even N →
        ∀ cap : ℕ, (N : ℝ)^b ≤ (cap : ℝ) →
        |(lowerGainPlusCellSum k N cap a b parent R -
          lowerGainPlusCellSum k N cap a b child R) -
          f075FiniteOddGainCellSum k d N a b parent child R| < eta := by
  classical
  let T := fun N => actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b)
  let w := fun p : Fin (k+1) → ℕ => ∏ i, 1 / ((p i : ℝ) - 1)
  let B : ℝ := ∏ _i : Fin (k+1), Real.log (b / a)
  let M : ℝ := |B| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hBM : B < M := by dsimp [M]; linarith [le_abs_self B]
  have hlim : Tendsto (fun N => actualPrimeBoxMass N
      (fun _ : Fin (k+1) => a) (fun _ => b)) atTop (𝓝 B) :=
    tendsto_actualPrimeBoxMass _ _ (fun _ => ha) (fun _ => hab)
  obtain ⟨Nm, hNm⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 M hBM)
  let delta := eta / (M + 1)
  have hd : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨d0, hd0, Na, hNa, hA⟩ :=
    exists_f075_actual_odd_gain_finite_source_threshold k a b parent child delta ha hd
  refine ⟨d0, hd0, max Nm Na, hNa.trans (le_max_right _ _), ?_⟩
  intro d N hdepth hN hEven cap hcap
  let F := fun p : Fin (k+1) → ℕ =>
    if actualPrimeTupleLog N p ∈ R then
      lowerGainPlusResidual N cap parent p - lowerGainPlusResidual N cap child p else 0
  let G := fun p : Fin (k+1) → ℕ =>
    if actualPrimeTupleLog N p ∈ R then
      f075FiniteOddSourceProfile d parent (actualPrimeTupleLog N p) -
        f075FiniteOddSourceProfile d child (actualPrimeTupleLog N p) else 0
  have hpoint (p : Fin (k+1) → ℕ) (hmem : p ∈ T N) : |F p - G p| ≤ delta := by
    by_cases hr : actualPrimeTupleLog N p ∈ R
    · simpa only [F, G, if_pos hr] using
        (hA d N hdepth ((le_max_right _ _).trans hN) hEven cap hcap p hmem
          (hp _ hr) (hc _ hr)).le
    · simp only [F, G, if_neg hr, sub_self, abs_zero]
      exact hd.le
  have hmass : (∑ p ∈ T N, w p) < M :=
    hNm N ((le_max_left _ _).trans hN)
  have hident :
      (lowerGainPlusCellSum k N cap a b parent R -
        lowerGainPlusCellSum k N cap a b child R) -
          f075FiniteOddGainCellSum k d N a b parent child R =
      ∑ p ∈ T N, w p * (F p - G p) := by
    unfold lowerGainPlusCellSum f075FiniteOddGainCellSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hr : actualPrimeTupleLog N p ∈ R <;>
      simp [F, G, w, hr] <;> ring
  rw [hident]
  calc
    _ ≤ ∑ p ∈ T N, |w p * (F p - G p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ T N, w p * delta := by
      apply Finset.sum_le_sum
      intro p hmem
      have hw : 0 ≤ w p := actualPrimeBoxWeight_nonneg hmem
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hpoint p hmem) hw
    _ = (∑ p ∈ T N, w p) * delta := (Finset.sum_mul _ _ _).symm
    _ < M * delta := mul_lt_mul_of_pos_right hmass hd
    _ < eta := by
      dsimp [delta]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < M + 1)).mpr
      nlinarith only [heta]


/-- Original rank-three cell, with its inherited root cap and literal
new cap. The approximation is on exactly the cell in the existing
finite arithmetic identity. -/
theorem exists_f075_three_cell_finite_source_threshold
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho eta : ℝ)
    (hrho : rho ≤ 1/2500) (heta : 0 < eta)
    (j : Fin 3 → Fin (m+1)) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ d N : ℕ, d0 ≤ d → N0 ≤ N → Even N →
        |lowerGainOddCellSum S m e rho 2 j N -
          f075FiniteOddGainCellSum 2 d N (S.epsilon : ℝ) (startCutoff S.start : ℝ)
            (baselineCap rho) (lowerGainThreeNew S m e rho j)
            (lowerGainThreeRegion S m e rho j)| < eta := by
  have ha : (0 : ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon : ℝ) < (startCutoff S.start : ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  obtain ⟨d0, hd0, N0, hN0, hbound⟩ :=
    exists_f075_odd_cell_finite_source_threshold 2 (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) (baselineCap rho) (lowerGainThreeNew S m e rho j)
      eta ha hab heta (lowerGainThreeRegion S m e rho j)
      (lowerGainThree_region_legal S m e rho j _ le_rfl)
      (lowerGainThree_region_legal S m e rho j _
        (lowerGainThreeOld_le_new S m e rho j))
  refine ⟨d0, hd0, N0, hN0, ?_⟩
  intro d N hd hN hEven
  have hN1 : 1 < N := by omega
  have hcap := lowerGain_commonCap_cover S N hN1
  rw [lowerGainThree_cell_sum_eq S m e rho j N hN1
    (lowerGain_start_margin S rho hrho) hcap]
  exact hbound d N hd hN hEven (commonCap N) hcap

/-- Original rank-five cell, retaining the third-stage history through
its actual fourth-stage parent cap and its fifth-stage child cap. -/
theorem exists_f075_five_cell_finite_source_threshold
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho eta : ℝ)
    (hrho : rho ≤ 1/2500) (heta : 0 < eta)
    (j : Fin 5 → Fin (m+1)) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ d N : ℕ, d0 ≤ d → N0 ≤ N → Even N →
        |lowerGainOddCellSum S m e rho 4 j N -
          f075FiniteOddGainCellSum 4 d N (S.epsilon : ℝ) (startCutoff S.start : ℝ)
            (lowerGainFiveOld S m e rho j) (lowerGainFiveNew S m e rho j)
            (lowerGainFiveRegion S m e rho j)| < eta := by
  have ha : (0 : ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon : ℝ) < (startCutoff S.start : ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  obtain ⟨d0, hd0, N0, hN0, hbound⟩ :=
    exists_f075_odd_cell_finite_source_threshold 4 (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) (lowerGainFiveOld S m e rho j)
      (lowerGainFiveNew S m e rho j) eta ha hab heta (lowerGainFiveRegion S m e rho j)
      (lowerGainFive_region_legal S m e rho j _ le_rfl)
      (lowerGainFive_region_legal S m e rho j _
        (lowerGainFiveOld_le_new S m e rho j))
  refine ⟨d0, hd0, N0, hN0, ?_⟩
  intro d N hd hN hEven
  have hN1 : 1 < N := by omega
  have hcap := lowerGain_commonCap_cover S N hN1
  rw [lowerGainFive_cell_sum_eq S m e rho j N hN1
    (lowerGain_start_margin S rho hrho) hcap]
  exact hbound d N hd hN hEven (commonCap N) hcap



/-- A fixed finite family admits one common depth and target threshold.
The reserve is split before either index is chosen. -/
private theorem f075_finite_cell_family_threshold {ι : Type*} [Fintype ι]
    (F G : ι → ℕ → ℕ → ℝ) (eta : ℝ) (heta : 0 < eta)
    (hcell : ∀ j : ι, ∀ z : ℝ, 0 < z →
      ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
        ∀ d N : ℕ, d0 ≤ d → N0 ≤ N → Even N →
          |F j d N - G j d N| < z) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ d N : ℕ, d0 ≤ d → N0 ≤ N → Even N →
        |(∑ j, F j d N) - (∑ j, G j d N)| < eta := by
  classical
  let z := eta / ((Fintype.card ι : ℝ) + 1)
  have hz : 0 < z := by dsimp [z]; positivity
  choose D hD T hT hb using fun j : ι => hcell j z hz
  let d0 := max 1 (Finset.univ.sup D)
  let N0 := max 2 (Finset.univ.sup T)
  refine ⟨d0, le_max_left _ _, N0, le_max_left _ _, ?_⟩
  intro d N hd hN hEven
  have hj (j : ι) : |F j d N - G j d N| ≤ z :=
    (hb j d N
      ((Finset.le_sup (f := D) (Finset.mem_univ j)).trans
        ((le_max_right _ _).trans hd))
      ((Finset.le_sup (f := T) (Finset.mem_univ j)).trans
        ((le_max_right _ _).trans hN)) hEven).le
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : ι, |F j d N - G j d N| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, z := Finset.sum_le_sum (fun j _ => hj j)
    _ = (Fintype.card ι : ℝ) * z := by simp [nsmul_eq_mul]
    _ < eta := by
      dsimp [z]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < (Fintype.card ι : ℝ) + 1)).mpr
      nlinarith only [heta]


/-- The complete actual normalized rank-3 gain on the fixed original
coarse mesh is compared with the sum of the same cells at a common
finite continuous source depth. -/
def f075FiniteThreeSourceSum (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (d N : ℕ) : ℝ :=
  ∑ j : Fin 3 → Fin (m+1),
    f075FiniteOddGainCellSum 2 d N (S.epsilon : ℝ) (startCutoff S.start : ℝ)
      (baselineCap rho) (lowerGainThreeNew S m e rho j) (lowerGainThreeRegion S m e rho j)

theorem exists_f075_three_stage_finite_source_threshold
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho eta : ℝ)
    (hrho : rho ≤ 1/2500) (heta : 0 < eta) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ d N : ℕ, d0 ≤ d → N0 ≤ N → Even N →
        |actualLowerStageGain S m e rho (startCutoff S.start : ℝ) 2 N *
            Real.log (N : ℝ) / singularSeries N -
          f075FiniteThreeSourceSum S m e rho d N| < eta := by
  obtain ⟨d0, hd0, N0, hN0, hb⟩ := f075_finite_cell_family_threshold
    (ι := Fin 3 → Fin (m+1))
    (fun j _ N => lowerGainOddCellSum S m e rho 2 j N)
    (fun j d N => f075FiniteOddGainCellSum 2 d N (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) (baselineCap rho) (lowerGainThreeNew S m e rho j)
      (lowerGainThreeRegion S m e rho j)) eta heta
    (fun j z hz => exists_f075_three_cell_finite_source_threshold S m e rho z hrho hz j)
  refine ⟨d0, hd0, N0, hN0, ?_⟩
  intro d N hd hN hEven
  rw [actualLowerStageGain_odd_normalized_eq_cells S m e rho N 2
    (by decide) (by decide)]
  exact hb d N hd hN hEven


/-- The complete actual normalized rank-5 gain on the fixed original
coarse mesh is compared with the sum of the same cells at a common
finite continuous source depth. -/
def f075FiniteFiveSourceSum (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (d N : ℕ) : ℝ :=
  ∑ j : Fin 5 → Fin (m+1),
    f075FiniteOddGainCellSum 4 d N (S.epsilon : ℝ) (startCutoff S.start : ℝ)
      (lowerGainFiveOld S m e rho j) (lowerGainFiveNew S m e rho j) (lowerGainFiveRegion S m e rho j)

theorem exists_f075_five_stage_finite_source_threshold
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho eta : ℝ)
    (hrho : rho ≤ 1/2500) (heta : 0 < eta) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ d N : ℕ, d0 ≤ d → N0 ≤ N → Even N →
        |actualLowerStageGain S m e rho (startCutoff S.start : ℝ) 4 N *
            Real.log (N : ℝ) / singularSeries N -
          f075FiniteFiveSourceSum S m e rho d N| < eta := by
  obtain ⟨d0, hd0, N0, hN0, hb⟩ := f075_finite_cell_family_threshold
    (ι := Fin 5 → Fin (m+1))
    (fun j _ N => lowerGainOddCellSum S m e rho 4 j N)
    (fun j d N => f075FiniteOddGainCellSum 4 d N (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) (lowerGainFiveOld S m e rho j) (lowerGainFiveNew S m e rho j)
      (lowerGainFiveRegion S m e rho j)) eta heta
    (fun j z hz => exists_f075_five_cell_finite_source_threshold S m e rho z hrho hz j)
  refine ⟨d0, hd0, N0, hN0, ?_⟩
  intro d N hd hN hEven
  rw [actualLowerStageGain_odd_normalized_eq_cells S m e rho N 4
    (by decide) (by decide)]
  exact hb d N hd hN hEven



/-- Keep the middle, even-rank arithmetic increment literal. Only the
two odd-stage normalized increments are evaluated at finite continuous
source depth. This object is not a new physical coefficient. -/
def f075FiniteMixedSixGain (Sa Sh : CompactStart) (m : ℕ)
    (e : ℚ) (rho : ℝ) (d N : ℕ) : ℝ :=
  3 * (f075FiniteThreeSourceSum Sa m e rho d N +
    actualLowerStageGain Sa m e rho (startCutoff Sa.start : ℝ) 3 N *
      Real.log (N : ℝ) / singularSeries N +
    f075FiniteFiveSourceSum Sa m e rho d N) +
  (f075FiniteThreeSourceSum Sh m e rho d N +
    actualLowerStageGain Sh m e rho (startCutoff Sh.start : ℝ) 3 N *
      Real.log (N : ℝ) / singularSeries N +
    f075FiniteFiveSourceSum Sh m e rho d N)

/-- The four odd increments share one source depth and one N threshold
on both original starts. The original fourth-rank terms cancel exactly
in this comparison; restoration and ordinary roots are not changed. -/
theorem exists_f075_grouped_mixed_six_finite_source_threshold
    (Sa Sh : CompactStart) (m : ℕ) (e : ℚ) (rho eta : ℝ)
    (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (hrho : rho ≤ 1/2500) (heta : 0 < eta) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ d N : ℕ, d0 ≤ d → N0 ≤ N → Even N →
        |(3 * (actualLowerStageGain Sa m e rho (417/5000) 2 N +
                actualLowerStageGain Sa m e rho (417/5000) 3 N +
                actualLowerStageGain Sa m e rho (417/5000) 4 N) +
              (actualLowerStageGain Sh m e rho (19/125) 2 N +
                actualLowerStageGain Sh m e rho (19/125) 3 N +
                actualLowerStageGain Sh m e rho (19/125) 4 N)) *
              Real.log (N : ℝ) / singularSeries N -
          f075FiniteMixedSixGain Sa Sh m e rho d N| < eta := by
  have hz : 0 < eta / 8 := by positivity
  obtain ⟨da3, hda3, Na3, hNa3, ha3⟩ :=
    exists_f075_three_stage_finite_source_threshold Sa m e rho (eta/8) hrho hz
  obtain ⟨da5, _, Na5, _, ha5⟩ :=
    exists_f075_five_stage_finite_source_threshold Sa m e rho (eta/8) hrho hz
  obtain ⟨dh3, _, Nh3, _, hh3⟩ :=
    exists_f075_three_stage_finite_source_threshold Sh m e rho (eta/8) hrho hz
  obtain ⟨dh5, _, Nh5, _, hh5⟩ :=
    exists_f075_five_stage_finite_source_threshold Sh m e rho (eta/8) hrho hz
  refine ⟨max (max da3 da5) (max dh3 dh5),
    hda3.trans ((le_max_left _ _).trans (le_max_left _ _)),
    max (max Na3 Na5) (max Nh3 Nh5),
    hNa3.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro d N hd hN hEven
  have da3' : da3 ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have da5' : da5 ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have dh3' : dh3 ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have dh5' : dh5 ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have Na3' : Na3 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have Na5' : Na5 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have Nh3' : Nh3 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have Nh5' : Nh5 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  obtain ⟨a3l, a3u⟩ := abs_lt.mp (ha3 d N da3' Na3' hEven)
  obtain ⟨a5l, a5u⟩ := abs_lt.mp (ha5 d N da5' Na5' hEven)
  obtain ⟨h3l, h3u⟩ := abs_lt.mp (hh3 d N dh3' Nh3' hEven)
  obtain ⟨h5l, h5u⟩ := abs_lt.mp (hh5 d N dh5' Nh5' hEven)
  unfold f075FiniteMixedSixGain
  simp only [hSa, hSh, startCutoff] at a3l a3u a5l a5u h3l h3u h5l h5u ⊢
  apply abs_lt.mpr
  constructor
  · simp only [div_eq_mul_inv] at a3l a5l h3l h5l ⊢
    linarith only [a3l, a5l, h3l, h5l]
  · simp only [div_eq_mul_inv] at a3u a5u h3u h5u ⊢
    linarith only [a3u, a5u, h3u, h5u]


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_odd_cell_finite_source_threshold
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_three_cell_finite_source_threshold
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_five_cell_finite_source_threshold

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_three_stage_finite_source_threshold
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_five_stage_finite_source_threshold

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_grouped_mixed_six_finite_source_threshold
