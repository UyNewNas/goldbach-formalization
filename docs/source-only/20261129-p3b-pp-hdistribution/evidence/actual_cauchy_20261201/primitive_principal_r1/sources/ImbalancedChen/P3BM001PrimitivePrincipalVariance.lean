import ImbalancedChen.P3BM001CauchyVariance
import ImbalancedChen.P3BM001ActualPrincipalVariance

/-!
# Principal variance with the original first-modulus coprimality gate

The actual Cauchy variance retains (q,residue)=1. The previously verified
principal bound allowed every q in the smooth carrier. Positivity of each
Gram block proves that filtering q can only reduce its principal variance.
Thus the same family-uniform constant and threshold apply without repeating
the BDH or geometric argument.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

private theorem varianceBlock_norm_mono_Q
    (S Q Q' D R : Finset ℕ) (alpha : ℕ → ℂ) (eta : ℕ → ℕ → ℂ)
    (psi : ℕ → ℝ) (hsub : Q ⊆ Q')
    (hQ : ∀ q ∈ Q', 0 < q) (hD : ∀ d ∈ D, 0 < d)
    (hR : ∀ r ∈ R, 0 < r) (hpsi : ∀ q ∈ Q', 0 ≤ psi q) :
    ‖varianceBlock S Q D R alpha eta psi‖ ≤
      ‖varianceBlock S Q' D R alpha eta psi‖ := by
  rw [varianceBlock_norm_eq_re _ _ _ _ _ _ _
    (fun q hq => hQ q (hsub hq)) hD hR (fun q hq => hpsi q (hsub hq)),
    varianceBlock_norm_eq_re _ _ _ _ _ _ _ hQ hD hR hpsi]
  unfold varianceBlock
  simp only [Complex.re_sum]
  apply sum_le_sum_of_subset_of_nonneg hsub
  intro q hq _
  have hp := varianceBlock_re_nonneg S {q} D R alpha eta psi
    (fun t ht => by simpa only [mem_singleton.mp ht] using hQ q hq)
    hD hR (fun t ht => by simpa only [mem_singleton.mp ht] using hpsi q hq)
  simpa only [varianceBlock, sum_singleton, Complex.re_sum] using hp

def actualPrimitiveDyadicPrincipalVariance (a : MediumAtom) (j k : ℕ)
    (psi : ℝ → ℝ) : ℂ :=
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  literalPrincipalVariance a (primitiveSmoothMajorantCarrier a)
    (dyadicCarrier j) (dyadicCarrier k)
    (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
    (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) psi

theorem actualPrimitiveDyadicPrincipalVariance_norm_le_full (a : MediumAtom)
    (j k : ℕ) (psi : ℝ → ℝ) (hQ1 : 1 ≤ a.Q1)
    (hpsi : ∀ t : ℝ, 0 ≤ psi t) :
    ‖actualPrimitiveDyadicPrincipalVariance a j k psi‖ ≤
      ‖actualDyadicPrincipalVariance a j k psi‖ := by
  unfold actualPrimitiveDyadicPrincipalVariance actualDyadicPrincipalVariance
    literalPrincipalVariance
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply varianceBlock_norm_mono_Q
  · exact filter_subset _ _
  · exact fun q hq => smoothMajorantCarrier_pos hQ1 hq
  · exact fun d hd => dyadicCarrier_pos hd
  · exact fun r hr => dyadicCarrier_pos hr
  · exact fun q _ => hpsi _

/-- The already accepted BDH/geometry bound applies to the exact q carrier
of the original deleted-product dispersion, with the same constants. -/
theorem uniformAuxiliarySW_actualPrimitiveDyadicPrincipalVariance
    {ι : Type*} (F : ι → MediumAtom) (B C0 : ℕ) (sigma kappa c0 : ℝ)
    (hsigma : 0 < sigma)
    (hAdm : ∀ i, MediumAdmissible B sigma kappa c0 (F i))
    (hSW : UniformAuxiliarySW F C0) (A : ℝ)
    (psi : ℝ → ℝ) (hpsi : ∀ t, 0 ≤ psi t ∧ psi t ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale → ∀ j k : ℕ,
        ‖actualPrimitiveDyadicPrincipalVariance (F i) j k psi‖ ≤
          C * (F i).V * (F i).U ^ 2 /
            (((F i).Q1 * (2 : ℝ)^j) * (Real.log (F i).scale)^A) := by
  obtain ⟨C, hC, x0, hx0, hbound⟩ := uniformAuxiliarySW_actualDyadicPrincipalVariance
    F B C0 sigma kappa c0 hsigma hAdm hSW A psi hpsi
  refine ⟨C, hC, x0, hx0, ?_⟩
  intro i hi j k
  exact (actualPrimitiveDyadicPrincipalVariance_norm_le_full (F i) j k psi
    (hAdm i).2.2.1 (fun t => (hpsi t).1)).trans (hbound i hi j k)

end

end ImbalancedChen.Part3.M001
