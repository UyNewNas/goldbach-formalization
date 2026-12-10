import ImbalancedChen.P5OriginalJointPresievedCentrePayment
import ImbalancedChen.P5DivisorMeanFiniteCore

/-! F086 S1: retain the actual common-beta presieved coefficient throughout
the original joint count and primitive singleton PP conversion. Zero rows
are removed exactly before applying the squarefree-support correction.
No equality with the old native sigma or distribution estimate is asserted. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedPrimitivePP

noncomputable section
open Classical Filter Topology
open scoped BigOperators
open OriginalCommonBetaActualParameters OriginalJointPresievedCompiler
open OriginalJointPresievedArithmeticSupport OriginalJointPresievedCentrePayment
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

theorem eventually_original_joint_upper_primitivePP (reserve : ℝ) (hr : 0 < reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta →
      ∀ nu epsilon : ℝ, 0 < nu → 0 < epsilon →
      epsilon < epsilonBudget n eta nu → ∀ E : ℕ × ℕ → Prop,
      let w := (N : ℝ) ^ (nu * epsilon ^ 2)
      let B := (N : ℝ) ^ (nu * epsilon)
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
          U11Adaptive.weight N t) +
        ((chenPrimePrefix N).card : ℝ) * jointDensity n N eta w B E +
        Part3.primeProductSignedError 1 N N (activeSupport n N eta w B E)
          (jointPresievedSigma n N eta w B E)
          (P5S1SingletonPP.singletonWeight N (fun _ => 1)) +
        reserve * singularNormalization N := by
  filter_upwards [eventually_original_joint_upper_centre_paid (reserve / 2) (half_pos hr),
    P5PrimeDivisorMean.eventually_log_square_cap_le_normalization (reserve / 2) (half_pos hr),
    eventually_gt_atTop (1 : ℕ)] with N hcount hpay hN
  intro n eta heta nu epsilon hnu he heBudget E
  let w := (N : ℝ) ^ (nu * epsilon ^ 2)
  let B := (N : ℝ) ^ (nu * epsilon)
  let S := activeSupport n N eta w B E
  let rho := jointPresievedSigma n N eta w B E
  have hprofile (q : ℕ) (hq : q ∈ S) :=
    actual_joint_arithmetic_support hN heta hnu he heBudget E (Finset.mem_filter.mp hq).2
  have hsub : S ⊆ Finset.Icc 1 N := by
    intro q hq
    have hp := hprofile q hq
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt hN
    have hpow : (N : ℝ) ^ (153 / 256 : ℝ) ≤ N := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (153 / 256 : ℝ) ≤ 1))
    exact Finset.mem_Icc.mpr ⟨hp.1, by exact_mod_cast hp.2.2.2.2.le.trans hpow⟩
  have hcor := P5PrimeDivisorMean.abs_correction_le_log_square N N S rho (fun _ => 1)
    hsub (fun q hq => (hprofile q hq).2.1)
    (fun q hq => (hprofile q hq).2.2.2.1) (fun _ _ => by norm_num)
  have hpaid := hcor.trans (hpay N le_rfl)
  have hcorEq : P5PrimeDivisorMean.correction N S rho (fun _ => 1) =
      ∑ q ∈ S, rho q * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ)) := by
    unfold P5PrimeDivisorMean.correction
    apply Finset.sum_congr rfl
    intro q _
    simp only [P5PrimeDivisorMean.modulusPrimeMass, chenPrimeDivisorCount,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmass (f : ℕ → ℝ) :
      (∑ q ∈ jointSupport n N eta w E, rho q * f q) = ∑ q ∈ S, rho q * f q := by
    unfold S activeSupport
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : rho q = 0 <;> simp [rho] at h ⊢ <;> simp [h]
  have hmain : trueLogarithmicIntegral N * jointDensity n N eta w B E +
      jointAP n N eta w B E =
      ((chenPrimePrefix N).card : ℝ) * jointDensity n N eta w B E +
      Part3.primeProductSignedError 1 N N S rho
        (P5S1SingletonPP.singletonWeight N (fun _ => 1)) -
      P5PrimeDivisorMean.correction N S rho (fun _ => 1) := by
    rw [P5S1SingletonPP.primeProductSignedError_singleton_unit_eq_AP, hcorEq]
    unfold jointDensity jointAP physicalDensitySum
    change trueLogarithmicIntegral N * (∑ q ∈ jointSupport n N eta w E, rho q / (q.totient : ℝ)) +
      (∑ q ∈ jointSupport n N eta w E, rho q * chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q) = _
    simp only [div_eq_mul_inv] at *
    rw [hmass (fun q => chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q)]
    have hd : (∑ q ∈ jointSupport n N eta w E, rho q * (q.totient : ℝ)⁻¹) =
        ∑ q ∈ S, rho q * (q.totient : ℝ)⁻¹ := hmass _
    rw [hd]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    unfold chenQuotientPrimeAPError
    ring
  have hu := hcount n eta heta nu epsilon hnu he heBudget E
  dsimp only at hu ⊢
  change _ ≤ _ + trueLogarithmicIntegral N * jointDensity n N eta w B E +
      jointAP n N eta w B E + reserve / 2 * singularNormalization N at hu
  have hc := (neg_le_abs (P5PrimeDivisorMean.correction N S rho (fun _ => 1))).trans hpaid
  change _ ≤ _ + ((chenPrimePrefix N).card : ℝ) * jointDensity n N eta w B E +
    Part3.primeProductSignedError 1 N N S rho
      (P5S1SingletonPP.singletonWeight N (fun _ => 1)) +
    reserve * singularNormalization N
  linarith only [hu, hmain, hc]

end
end ImbalancedChen.P5Z.OriginalJointPresievedPrimitivePP
