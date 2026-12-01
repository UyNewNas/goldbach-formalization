import ImbalancedChen.P3BM001ActualSmoothTailEstimate
import ImbalancedChen.P3BM001SmoothTailRankin

/-!
# The original global smooth-tail estimate

The primitive convolution and the weighted Rankin sum use the same
physical modulus and exact smooth-part cutoff.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology

/-- The original smooth-part tail in the signed M-001 decomposition
has arbitrary logarithmic saving on the original carriers. -/
theorem exists_actualSmoothTailSignedError_log_saving
    (B A : ℕ) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (kappa c0 : ℝ) (a : MediumAtom), a.scale = x → MediumAdmissible B sigma kappa c0 a →
        let z := x^(1 / (Real.log (Real.log x))^3)
        let y := x^(1 / Real.log (Real.log x))
        ‖smoothTailSignedError a z y‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,E,hActual⟩ := exists_actualSmoothTail_norm_le_rankin_sum B sigma hsigma
  obtain ⟨D,hD,hRankin⟩ := eventually_smoothTailRankin_log_saving 3 (E+A)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hActual,hRankin,eventually_ge_atTop (2:ℝ)] with x hTail hRankin hx
  intro kappa c0 a hax hAdm
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hx0 : 0 < x := by linarith
  let z := x^(1 / (Real.log (Real.log x))^3)
  let y := x^(1 / Real.log (Real.log x))
  have hR :
      (∑ ell ∈ (Ioc 0 (Nat.floor x)).filter (fun ell : ℕ => y < (smoothPart z ell : ℝ)),
        (ell.divisors.card : ℝ)^3/(ell:ℝ)) ≤ D/(Real.log x)^(E+A) := hRankin
  refine (hTail kappa c0 a hax hAdm).trans ?_
  calc
    _ ≤ C*x*(Real.log x)^E*(D/(Real.log x)^(E+A)) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp [hl.ne']

end
end ImbalancedChen.Part3.M001
