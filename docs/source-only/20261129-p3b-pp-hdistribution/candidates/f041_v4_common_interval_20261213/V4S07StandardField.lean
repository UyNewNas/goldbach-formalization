import ImbalancedChen.Part3ActualExceptionalAverageApplication

/-! F041.S07: exact standard-window field adapter. This is deliberately
separate from the physical half-open window and its DFT completion. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Finset
open scoped BigOperators NNReal
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly (phaseAt)

/-- The standard real-scale window (N,2N] uses N itself, even at N=1/2.
Restrict the same full-level Theorem J by nonnegativity, using the existing
checked application. -/
theorem v4_s07_standard_field
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CJ : ℝ≥0) (δ : ℝ)
    (hJfull : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^δ)*N*(N+Q)) :
    ∀ (levels : Finset ℕ+) (J : Finset ℕ) (N Q ω : ℝ),
      1/2 ≤ N → 1/2 ≤ Q →
      (∀ m : ℕ, m ∈ J ↔ (m : ℝ) ∈ Set.Ioc N (2*N)) →
      levelEnergy J ω (threshold N Q)
        (fun v : ExceptionalOn E levels => tau (lambda v.1.val v.2))
        (fun v n => RE v.1.val false v.2 (n : ℤ)) (fun v => v.1.val.val) Q
          ≤ (CJ * (Q*N)^δ)*N*(N+Q) :=
  exceptionalAverage_of_full_classical lambda RE CJ δ hJfull

theorem v4_s07_standard_half_window (n : ℕ) :
    (n : ℝ) ∈ Set.Ioc (1/2:ℝ) (2*(1/2)) ↔ n = 1 := by
  constructor
  · intro h
    have h0 : 0 < (n:ℝ) := by linarith [h.1]
    have h1 : (n:ℝ) ≤ 1 := by linarith [h.2]
    have hn0 : 0 < n := by exact_mod_cast h0
    have hn1 : n ≤ 1 := by exact_mod_cast h1
    omega
  · rintro rfl
    norm_num [Set.mem_Ioc]

theorem v4_s07_physical_half_window_empty (n : ℕ) :
    ¬ ((1/2:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) < 2*(1/2)) := by
  rintro ⟨hlo,hhi⟩
  have h0 : 0 < (n:ℝ) := by linarith
  have h1 : (n:ℝ) < 1 := by linarith
  have hn0 : 0 < n := by exact_mod_cast h0
  have hn1 : n < 1 := by exact_mod_cast h1
  omega

#print axioms v4_s07_standard_field
#print axioms v4_s07_standard_half_window
#print axioms v4_s07_physical_half_window_empty
end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
