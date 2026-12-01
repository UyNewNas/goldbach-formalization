import Mathlib

/-! The actual three-factor half-open dyadic index bank in the 1106
coefficient appendix has at most a fixed constant times log(N)^3 boxes.
Pay the entire bank at once, with the extra three logarithm powers
requested at the local signed-error or collision estimate. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Uniform finite aggregation of the original three dyadic modulus
indices, including D=0 and all boundary indices. -/
theorem sum_three_dyadic_box_errors_le
    (N D A : ℕ) (hD : D≤N) (hl : 1≤Real.log (N:ℝ))
    (E : ℕ → ℕ → ℕ → ℂ)
    (hbox : ∀ i∈range (Nat.log2 D+1), ∀ j∈range (Nat.log2 D+1),
      ∀ k∈range (Nat.log2 D+1),
      ‖E i j k‖≤(N:ℝ)/(Real.log (N:ℝ))^(A+3)) :
    ‖∑ i∈range (Nat.log2 D+1),∑ j∈range (Nat.log2 D+1),
      ∑ k∈range (Nat.log2 D+1),E i j k‖ ≤
        (1+1/Real.log 2)^3*((N:ℝ)/(Real.log (N:ℝ))^A) := by
  let l := Real.log (N:ℝ)
  let c : ℝ := 1+1/Real.log 2
  let J := range (Nat.log2 D+1)
  have hl1 : 1≤l := hl
  have hl0 : 0<l := by linarith
  have hlog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hc : 0≤c := by dsimp [c]; positivity
  have hindex : (Nat.log2 D:ℝ)≤l/Real.log 2 := by
    by_cases hd0 : D=0
    · simp [hd0]
      positivity
    · have hp : (2:ℝ)^(Nat.log2 D)≤(N:ℝ) := by
        exact_mod_cast (Nat.log2_self_le hd0).trans hD
      have hh := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log2 D)) hp
      rw [Real.log_pow] at hh
      exact (le_div_iff₀ hlog2).mpr hh
  have hcount : (J.card:ℝ)≤c*l := by
    simp only [J,card_range,Nat.cast_add,Nat.cast_one]
    dsimp [c]
    calc
      _ ≤ l/Real.log 2 + 1 := by linarith only [hindex]
      _ ≤ l/Real.log 2 + l := by linarith only [hl1]
      _ = _ := by ring
  change ‖∑ i∈J,∑ j∈J,∑ k∈J,E i j k‖≤c^3*((N:ℝ)/l^A)
  calc
    _ ≤ ∑ i∈J,∑ j∈J,∑ k∈J,‖E i j k‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      exact norm_sum_le _ _
    _ ≤ ∑ i∈J,∑ j∈J,∑ k∈J,(N:ℝ)/l^(A+3) :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => sum_le_sum (fun k hk =>
        hbox i hi j hj k hk)))
    _ = (J.card:ℝ)^3*((N:ℝ)/l^(A+3)) := by
      simp only [sum_const,nsmul_eq_mul]
      ring
    _ ≤ (c*l)^3*((N:ℝ)/l^(A+3)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcount 3)
        (by positivity)
    _ = _ := by
      rw [pow_add,mul_pow]
      field_simp [hl0.ne']

end
end ImbalancedChen.Part3
