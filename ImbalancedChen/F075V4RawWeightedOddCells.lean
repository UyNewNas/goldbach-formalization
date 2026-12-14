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
      rw [mul_div_assoc]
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


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_odd_cell_finite_source_threshold
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_three_cell_finite_source_threshold
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_five_cell_finite_source_threshold
