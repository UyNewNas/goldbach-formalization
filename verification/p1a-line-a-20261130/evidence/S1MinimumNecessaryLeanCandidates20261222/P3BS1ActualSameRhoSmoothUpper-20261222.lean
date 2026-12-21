import ImbalancedChen.P3BActualOuterIntegerShift
import ImbalancedChen.P3BSmoothOuterCoprime

/-!
The S1 positive smooth outer sieve on the actual physical coefficient.
The legacy odd-only attachment is not used as a representation of the
real-word rounded coefficient. The pointwise majorant and the support
of every active modulus are the two exact facts to supply about it.
No sharp-source distribution estimate is asserted here.
-/

namespace ImbalancedChen.P3BS1ActualSameRhoSmoothUpper

noncomputable section

open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BSmoothOuter
open ImbalancedChen.P4BLabelledPairDictionary

theorem RealB_cast_le_s1_actual_smooth_outer_density_add_PP
    {kappa width : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline (3 / 4 : ℝ) kappa - (19 / 96 : ℝ))
    (Q : Finset ℕ) (rho : ℕ → ℝ)
    (hmajor : ∀ n : ℕ,
      (if Nat.Coprime n
        (sieveProduct N (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ))))
        then (1 : ℝ) else 0) ≤ physicalDivisorSum Q rho n)
    (hSupport : ∀ d ∈ Q, rho d ≠ 0 →
      d ∣ sieveProduct N (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ)))) :
    (RealB (3 / 4 : ℝ) N : ℝ) ≤
      (∑ t ∈ labelledPrimeTuples 2 N,
        smoothPhysicalPairOuterRamp (3 / 4 : ℝ) N
          (manuscriptHalfProductCutoff kappa N) width t) * physicalDensitySum Q rho +
      primeProductSignedError 2 N N Q rho
        (smoothPhysicalPairOuterRamp (3 / 4 : ℝ) N
          (manuscriptHalfProductCutoff kappa N) width) +
      (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ)) : ℝ) +
      (manuscriptHalfProductCutoff kappa N + 1) := by
  classical
  let T := manuscriptHalfProductCutoff kappa N
  let z := Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ))
  let V := smoothPhysicalPairOuterRamp (3 / 4 : ℝ) N T width
  let M := ∑ t ∈ labelledPrimeTuples 2 N, V t
  change (RealB (3 / 4 : ℝ) N : ℝ) ≤
    M * physicalDensitySum Q rho + primeProductSignedError 2 N N Q rho V +
      (z : ℝ) + (T + 1)
  have hN0 : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hT : 0 < T := by
    dsimp only [T, manuscriptHalfProductCutoff]
    exact mul_pos (by norm_num : (0 : ℝ) < 2) (Real.rpow_pos_of_pos hN0 _)
  have hWV : ∀ t ∈ labelledPrimeTuples 2 N, W (3 / 4 : ℝ) N T t ≤ V t := by
    intro t ht
    exact actual_W_le_smoothPhysicalPairOuterRamp hN1 hT hwidth ht
  have hBase := P3BIntegerShift.RealB_cast_le_labelled_outer_density_plus_PP
    (b := (3 / 4 : ℝ)) (T := T) N z Q rho V
    (by norm_num) hT.le hWV hmajor
  have hZero : (∑ d ∈ Q, rho d *
      (((∑ t ∈ labelledPrimeTuples 2 N,
        if Nat.Coprime (labelledProduct t) d then V t else 0) - M) /
          (Nat.totient d : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    by_cases hRho : rho d = 0
    · simp [hRho]
    have hMass : (∑ t ∈ labelledPrimeTuples 2 N,
        if Nat.Coprime (labelledProduct t) d then V t else 0) = M := by
      unfold M
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hV : V t = 0
      · by_cases hCoprime : Nat.Coprime (labelledProduct t) d
        <;> simp [hV, hCoprime]
      have hCoprime : Nat.Coprime (labelledProduct t) d := by
        apply (coprime_sieveProduct_ceil_of_prime_divisor_rough N (labelledProduct t)
          ((N : ℝ) ^ (19 / 96 : ℝ)) ?_).of_dvd_right (hSupport d hd hRho)
        intro ell hEll hDvd
        exact smooth_outer_nonzero_prime_divisor_rough (by norm_num : 0 < (3 / 4 : ℝ))
          hN hwidth hgap ht hV hEll hDvd
      simp [hCoprime]
    simp only [hMass, sub_self, zero_div, mul_zero]
  change (RealB (3 / 4 : ℝ) N : ℝ) ≤
    M * physicalDensitySum Q rho +
      (∑ d ∈ Q, rho d *
        (((∑ t ∈ labelledPrimeTuples 2 N,
          if Nat.Coprime (labelledProduct t) d then V t else 0) - M) /
            (Nat.totient d : ℝ))) +
      primeProductSignedError 2 N N Q rho V + (z : ℝ) + (T + 1) at hBase
  simpa only [hZero, add_zero] using hBase

end

end ImbalancedChen.P3BS1ActualSameRhoSmoothUpper
