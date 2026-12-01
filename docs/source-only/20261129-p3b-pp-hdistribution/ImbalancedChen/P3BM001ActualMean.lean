import ImbalancedChen.P3BM001CauchyVariance
import ImbalancedChen.P3BM001GramRestoration

/-!
# The finite pair expansion of the original M-001 mean

The exact remainder in `ana:mean` is a weighted sum of scalar coprime
counting errors at `(q*d)*r*s`. Both ordered rough labels are retained,
including equal or noncoprime labels. The principal term uses the same
Gram kernel as the other dispersion terms.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- The original alpha masses with both reciprocal totients from the
Cauchy mean. The first label is linear and the second is conjugated. -/
def meanPairCoefficient (a : MediumAtom) (eta : ℕ → ℕ → ℂ)
    (q d r s : ℕ) : ℂ :=
  (eta d r * mass a.alphaCarrier a.alpha (q * d) r) /
      (Nat.totient (q * d * r) : ℂ) *
    star ((eta d s * mass a.alphaCarrier a.alpha (q * d) s) /
      (Nat.totient (q * d * s) : ℂ))

/-- The scalar finite coprime count, less its density main term on the
same carrier. The main mass parameter will be instantiated by `V * ∫ ψ`. -/
def meanCoprimeRemainder (M : Finset ℕ) (wM : ℕ → ℝ) (mainMass : ℝ)
    (N : ℕ) : ℝ :=
  (∑ m ∈ M, if m.Coprime N then wM m else 0) -
    mainMass * ((Nat.totient N : ℝ) / (N : ℝ))

private theorem mean_coprime_pair (m ell r s : ℕ) :
    m.Coprime (ell * r * s) ↔ m.Coprime (ell * r) ∧ m.Coprime (ell * s) := by
  simp only [Nat.coprime_mul_iff_right]
  tauto

private theorem mean_pair_eq (a : MediumAtom) (eta : ℕ → ℕ → ℂ) (q d r s m : ℕ) :
    (eta d r * dispersionC a (q * d) r m) *
        star (eta d s * dispersionC a (q * d) s m) =
      if m.Coprime (q * d * r * s) then meanPairCoefficient a eta q d r s else 0 := by
  have hpair := mean_coprime_pair m (q * d) r s
  by_cases hr : m.Coprime (q * d * r)
  · by_cases hs : m.Coprime (q * d * s)
    · have hm := hpair.mpr ⟨hr, hs⟩
      simp only [if_pos hm, dispersionC, if_pos hr, if_pos hs, one_mul,
        meanPairCoefficient, mass, mul_div_assoc]
    · have hm : ¬m.Coprime (q * d * r * s) := fun h => hs (hpair.mp h).2
      simp only [if_neg hm, dispersionC, if_neg hs, zero_mul, zero_div, mul_zero, star_zero]
  · have hm : ¬m.Coprime (q * d * r * s) := fun h => hr (hpair.mp h).1
    simp only [if_neg hm, dispersionC, if_neg hr, zero_mul, zero_div, mul_zero]

private theorem mean_norm_sq_row (a : MediumAtom) (R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (q d m : ℕ) :
    ((‖dispersionCRow a R eta q d m‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ R, ∑ s ∈ R,
        if m.Coprime (q * d * r * s) then meanPairCoefficient a eta q d r s else 0 := by
  unfold dispersionCRow
  rw [ImbalancedChen.Part3.complex_norm_sq_sum_eq_double_star]
  simp_rw [mean_pair_eq]

private theorem mean_sum_m (a : MediumAtom) (M R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (wM : ℕ → ℝ) (q d : ℕ) :
    ∑ m ∈ M, (wM m : ℂ) * ((‖dispersionCRow a R eta q d m‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ R, ∑ s ∈ R, meanPairCoefficient a eta q d r s *
        ((∑ m ∈ M, if m.Coprime (q * d * r * s) then wM m else 0 : ℝ) : ℂ) := by
  simp only [mean_norm_sq_row, mul_sum, Complex.ofReal_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro m _
  by_cases hm : m.Coprime (q * d * r * s)
  · simp only [if_pos hm]
    exact mul_comm _ _
  · simp only [if_neg hm, Complex.ofReal_zero, mul_zero]

private theorem mean_pair_main (a : MediumAtom) (eta : ℕ → ℕ → ℂ)
    (q d r s : ℕ) (w : ℝ) :
    (w : ℂ) * meanPairCoefficient a eta q d r s *
        (((Nat.totient (q * d * r * s) : ℝ) / ((q * d * r * s : ℕ) : ℝ)) : ℂ) =
      (w : ℂ) * eta d r * star (eta d s) * (gramCenter (q * d) r s : ℂ) *
        mass a.alphaCarrier a.alpha (q * d) r * star (mass a.alphaCarrier a.alpha (q * d) s) := by
  simp only [meanPairCoefficient, gramCenter, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Nat.cast_mul, star_div₀, star_mul, star_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem dispersionS1_sub_main_eq (a : MediumAtom) (Q D M R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (wQ wM : ℕ → ℝ) (mainMass : ℝ) :
    (dispersionS1 a Q D M R eta wQ wM : ℂ) -
        (mainMass : ℂ) * mainBlock a.alphaCarrier Q D R a.alpha eta wQ =
      ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R,
        (wQ q : ℂ) * meanPairCoefficient a eta q d r s *
          (meanCoprimeRemainder M wM mainMass (q * d * r * s) : ℂ) := by
  have hexpand :
      (dispersionS1 a Q D M R eta wQ wM : ℂ) =
        ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R,
          (wQ q : ℂ) * (meanPairCoefficient a eta q d r s *
            ((∑ m ∈ M, if m.Coprime (q * d * r * s) then wM m else 0 : ℝ) : ℂ)) := by
    simp only [dispersionS1, Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc,
      ← mul_sum, mean_sum_m]
  rw [hexpand]
  simp only [mainBlock, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  rw [← mean_pair_main]
  simp only [meanCoprimeRemainder, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, mul_sub]
  ring

/-- Exact finite pair expansion at the original smooth (m) carrier
and primitive (q) carrier, with every dyadic (d) and both rough
labels present. The common principal term is the existing `mainBlock`
on these same carriers and original coefficients. -/
theorem actualDyadicDispersionS1_sub_main_eq (a : MediumAtom) (j k : ℕ)
    (psi : ℝ → ℝ) (mainMass : ℝ) :
    (actualDyadicDispersionS1 a j k psi : ℂ) -
        (mainMass : ℂ) * mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
          (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a)
          (fun q => psi ((q : ℝ) / a.Q1)) =
      ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
        ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
          (psi ((q : ℝ) / a.Q1) : ℂ) *
            meanPairCoefficient a (actualDispersionLambda a) q d r s *
            (meanCoprimeRemainder (smoothMajorantCarrier a.V)
              (fun m => psi ((m : ℝ) / a.V)) mainMass (q * d * r * s) : ℂ) :=
  dispersionS1_sub_main_eq a _ _ _ _ _ _ _ mainMass

end
end ImbalancedChen.Part3.M001
