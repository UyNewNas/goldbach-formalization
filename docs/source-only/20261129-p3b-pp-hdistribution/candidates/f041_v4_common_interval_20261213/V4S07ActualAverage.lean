import V4CommonIntegerInterval
import V4S07Scalar
import F041V4LevelThreshold
import ImbalancedChen.Part3ActualExceptionalAverageApplication
import Batteries.Tactic.OpenPrivate

/-! F041.S07 (V4): actual exceptional level energy on one classical level
window. The only analytic estimate is the registered full-window Theorem J
on the SAME exceptional labels and rows, at half the requested exponent.
Candidate: strict compiler and independent kernel replay pending. -/

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Classical Finset
open scoped BigOperators NNReal
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly (phaseAt)
open V4CommonIntegerInterval V4S07Scalar
open private mem_classicalSieveInterval from ImbalancedChen.Part3ActualRegularSieveApplication

/-- Apply DFT completion to the actual finite level energy, retaining one
phase over all labels. The standard frequency window is not shifted by
1/2; L is already the classical real parameter. -/
theorem v4_actual_exceptionalAverage_one_window
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CJ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hTau : ∀ z v, 0 ≤ tau (lambda z v) ∧ tau (lambda z v) ≤ 7/32)
    (hJfull : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^(δ/2))*N*(N+Q))
    (levels : Finset ℕ+) {P L Z Q : ℝ}
    (hP : 0 < P) (hL : 1/2 ≤ L) (hZ : 0 ≤ Z) (hQ : 1/2 ≤ Q)
    (hLP : P/2 ≤ L) (hLP' : L ≤ 3*P/2) (hZQ : Z ≤ 2*Q)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ ⌊4*L⌋₊+1) (ω : ℝ) :
    levelEnergy ((classicalSieveInterval L).filter (fun m => lo ≤ m ∧ m < hi))
      ω (threshold P Z)
      (fun v : ExceptionalOn E levels => tau (lambda v.1.val v.2))
      (fun v n => RE v.1.val false v.2 (n : ℤ)) (fun v => v.1.val.val) Q ≤
      (6 : ℝ)^(7/32 : ℝ) *
        ((2+4/δ)^2 * ((⌊4*L⌋₊+1 : ℕ) : ℝ)^(δ/2)) *
        ((CJ * (Q*L)^(δ/2))*L*(L+Q)) := by
  classical
  let S := classicalSieveInterval L
  let I := S.filter (fun m => lo ≤ m ∧ m < hi)
  let M : ℕ := ⌊4*L⌋₊+1
  have hLp : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLp.le
  have hQ0 : 0 ≤ Q := by linarith
  obtain ⟨hM, _, _, hperiod⟩ := period_bounds hL
  letI : NeZero M := ⟨by dsimp [M]; omega⟩
  let ex (v : ExceptionalOn E levels) := tau (lambda v.1.val v.2)
  let a (v : ExceptionalOn E levels) (n : ℕ) := RE v.1.val false v.2 (n : ℤ)
  let lev (v : ExceptionalOn E levels) := v.1.val.val
  let T := threshold P Z
  let U := threshold L Q
  let B := (CJ * (Q*L)^(δ/2))*L*(L+Q)
  let w (v : ExceptionalOn E levels) :=
    if (lev v : ℝ) ∈ Set.Ioc Q (2*Q) then U^ex v else 0
  have hT : 0 ≤ T := (threshold_pos hP).le
  have hU : 0 < U := threshold_pos hLp
  have hcomp : T ≤ 6*U := by
    have h := v4_exceptional_threshold_compare hP hLp hQ0 hZ hLP hLP' hZQ
    change T/6 ≤ U at h
    linarith
  have hw (v : ExceptionalOn E levels) : 0 ≤ w v := by
    dsimp only [w]
    split_ifs
    · exact Real.rpow_nonneg hU.le _
    · exact le_rfl
  have hS (m : ℕ) (hm : m ∈ S) : m < M :=
    hperiod m ((mem_classicalSieveInterval hL0 m).mp hm)
  have henergy (J : Finset ℕ) (ρ : ℝ) :
      (∑ v, w v * ‖∑ n ∈ J, phaseAt ρ n * a v n‖^2) =
        levelEnergy J ρ U ex a lev Q := by
    unfold levelEnergy
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : (lev v : ℝ) ∈ Set.Ioc Q (2*Q)
    · simp only [w, if_pos hv]
    · simp only [w, if_neg hv, zero_mul]
  have hfull (ρ : ℝ) :
      (∑ v, w v * ‖∑ n ∈ S, phaseAt ρ n * a v n‖^2) ≤ B := by
    rw [henergy]
    exact exceptionalAverage_of_full_classical lambda RE CJ (δ/2) hJfull
      levels S L Q ρ hL hQ (fun m => mem_classicalSieveInterval hL0 m)
  have hDFT := v4CommonInterval_weighted_energy_le_uniform_bound
    S lo hi M hM hlo hhi hS ω B w hw a hfull
  change (∑ v, w v * ‖∑ n ∈ I, phaseAt ω n * a v n‖^2) ≤ _ at hDFT
  rw [henergy] at hDFT
  have hweight : levelEnergy I ω T ex a lev Q ≤
      (6 : ℝ)^(7/32 : ℝ) * levelEnergy I ω U ex a lev Q := by
    unfold levelEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : (lev v : ℝ) ∈ Set.Ioc Q (2*Q)
    · simp only [if_pos hv]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (threshold_weight_compare hT hU hcomp (hTau v.1.val v.2).1
          (hTau v.1.val v.2).2) (sq_nonneg _)
    · simp only [if_neg hv, mul_zero, le_refl]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlog := log_sq_half_delta hM1 hδ
  change levelEnergy I ω T ex a lev Q ≤ _
  calc
    _ ≤ (6 : ℝ)^(7/32 : ℝ) * levelEnergy I ω U ex a lev Q := hweight
    _ ≤ (6 : ℝ)^(7/32 : ℝ) * ((2+Real.log M)^2*B) :=
      mul_le_mul_of_nonneg_left hDFT (by positivity)
    _ ≤ (6 : ℝ)^(7/32 : ℝ) * (((2+4/δ)^2*(M : ℝ)^(δ/2))*B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog hB) (by positivity)
    _ = _ := by dsimp only [M,B]; ring

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
