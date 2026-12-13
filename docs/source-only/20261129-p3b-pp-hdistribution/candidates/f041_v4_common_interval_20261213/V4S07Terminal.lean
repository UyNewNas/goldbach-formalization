import V4S07PhysicalLevelMerge
import F041V4CommonWindow
import Batteries.Tactic.OpenPrivate

/-! F041.S07 V4 terminal candidate. It returns the actual full exceptional
energy on one common integer interval, using the original external Theorem J
at half the exponent. No additional spectral estimate is assumed. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Classical Finset
open scoped BigOperators NNReal
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly (phaseAt)
open V4S07Scalar
open private mem_classicalSieveInterval from ImbalancedChen.Part3ActualRegularSieveApplication

/-- The exact fixed constant after the two level windows are merged. -/
def v4_s07_constant (CJ δ : ℝ) : ℝ :=
  (9/2)*CJ*(6:ℝ)^(7/32:ℝ)*(27:ℝ)^(δ/2)*(2+4/δ)^2

/-- The standard real-scale and physical half-open windows share this core.
The input interval is contiguous and identical at every spectral label. -/
theorem v4_s07_actual_common_interval
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CJ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hTau : ∀ z v, 0 ≤ tau (lambda z v) ∧ tau (lambda z v) ≤ 7/32)
    (hJfull : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^(δ/2))*N*(N+Q))
    (levels : Finset ℕ+) {P L Z : ℝ}
    (hP : 0 < P) (hL : 1/2 ≤ L) (hZ : 1/2 ≤ Z)
    (hLP : P/2 ≤ L) (hLP' : L ≤ 3*P/2)
    (hlev : ∀ z ∈ levels, Z ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ 2*Z)
    (lo hi : ℕ)
    (hI : ∀ n ∈ Finset.Ico lo hi, (n:ℝ) ∈ Set.Ioc L (2*L))
    (ω : ℝ) :
    (∑ v : ExceptionalOn E levels, (threshold P Z)^tau (lambda v.1.val v.2) *
      ‖∑ n ∈ Finset.Ico lo hi, phaseAt ω n * RE v.1.val false v.2 (n:ℤ)‖^2)
      ≤ v4_s07_constant CJ δ * (P*Z)^δ * P*(P+Z) := by
  classical
  have hL0 : 0 ≤ L := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  by_cases hne : (Finset.Ico lo hi).Nonempty
  · obtain ⟨m,hm⟩ := hne
    have hlohi : lo < hi := lt_of_le_of_lt (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
    let M : ℕ := ⌊4*L⌋₊+1
    obtain ⟨hM, _, hML, hperiod⟩ := period_bounds hL
    have hlast : hi-1 ∈ Finset.Ico lo hi := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hlastM : hi-1 < M := hperiod _ (hI _ hlast)
    have hhiM : hi ≤ M := by omega
    have hfilter : (classicalSieveInterval L).filter (fun n => lo ≤ n ∧ n < hi) =
        Finset.Ico lo hi := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · exact And.right
      · intro hn
        exact ⟨(mem_classicalSieveInterval hL0 n).mpr (hI n (Finset.mem_Ico.mpr hn)),hn⟩
    let ex (v : ExceptionalOn E levels) := tau (lambda v.1.val v.2)
    let a (v : ExceptionalOn E levels) (n : ℕ) := RE v.1.val false v.2 (n:ℤ)
    let lev (v : ExceptionalOn E levels) := v.1.val.val
    let C : ℝ := (6:ℝ)^(7/32:ℝ) * (2+4/δ)^2 * CJ
    let B : ℝ := C*((27:ℝ)^(δ/2)*(P*Z)^δ*((9/4:ℝ)*P*(P+Z)))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hwin (Q : ℝ) (hQ : 1/2 ≤ Q) (hQZ : Q ≤ Z) (hZQ : Z ≤ 2*Q) :
        levelEnergy (Finset.Ico lo hi) ω (threshold P Z) ex a lev Q ≤ B := by
      have hQ0 : 0 ≤ Q := by linarith
      have hsingle := v4_actual_exceptionalAverage_one_window lambda RE CJ hδ hTau hJfull
        levels hP hL hZ0 hQ hLP hLP' hZQ lo hi hlohi.le hhiM ω
      rw [hfilter] at hsingle
      have hscale := v4_s07_scale_budget hP hL0 hZ hQ0
        (show 0 ≤ (M:ℝ) by positivity) hLP' hQZ hML hδ.le
      calc
        _ ≤ _ := hsingle
        _ = C*((M:ℝ)^(δ/2)*(Q*L)^(δ/2)*(L*(L+Q))) := by dsimp [C,M]; ring
        _ ≤ B := mul_le_mul_of_nonneg_left hscale hC
    have hlev' (v : ExceptionalOn E levels) :
        Z ≤ (lev v:ℝ) ∧ (lev v:ℝ) ≤ 2*Z := hlev v.1.val v.1.property
    have hmerge := v4_s07_physical_level_merge lev hZ hlev'
      (Finset.Ico lo hi) ω (threshold P Z) ex a B hB hwin
    change _ ≤ _
    calc
      _ ≤ 2*B := hmerge
      _ = _ := by dsimp [B,C,v4_s07_constant]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
    unfold v4_s07_constant
    positivity

/-- Physical half-open window: standard completion is derived, not assumed.
In particular P=1/2 produces an empty physical window, not a zero scale. -/
theorem v4_s07_actual_physical_interval
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CJ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hTau : ∀ z v, 0 ≤ tau (lambda z v) ∧ tau (lambda z v) ≤ 7/32)
    (hJfull : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^(δ/2))*N*(N+Q))
    (levels : Finset ℕ+) {P Z : ℝ} (hP : 1/2 ≤ P) (hZ : 1/2 ≤ Z)
    (hlev : ∀ z ∈ levels, Z ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ 2*Z)
    (lo hi : ℕ)
    (hI : ∀ n ∈ Finset.Ico lo hi, P ≤ (n:ℝ) ∧ (n:ℝ) < 2*P)
    (ω : ℝ) :
    (∑ v : ExceptionalOn E levels, (threshold P Z)^tau (lambda v.1.val v.2) *
      ‖∑ n ∈ Finset.Ico lo hi, phaseAt ω n * RE v.1.val false v.2 (n:ℤ)‖^2)
      ≤ v4_s07_constant CJ δ * (P*Z)^δ * P*(P+Z) := by
  obtain ⟨hL,hLP,hLP',hmem⟩ := v4_physicalWindow_completion hP
  exact v4_s07_actual_common_interval lambda RE CJ hδ hTau hJfull levels
    (by linarith : 0 < P) hL hZ hLP hLP' hlev lo hi
    (fun n hn => hmem n (hI n hn).1 (hI n hn).2) ω

#print axioms v4_s07_actual_common_interval
#print axioms v4_s07_actual_physical_interval
end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
