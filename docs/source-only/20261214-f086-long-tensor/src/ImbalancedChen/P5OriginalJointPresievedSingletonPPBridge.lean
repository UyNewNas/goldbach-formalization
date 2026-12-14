import ImbalancedChen.P5OriginalJointPresievedEffectiveThreeGroups
import ImbalancedChen.P5PrimeDivisorMeanCorrection

/-! F086 V4: the actual ALL16 common-beta coefficient against the
independent singleton prime test. Keep the exact primitive mean and
true-Li correction distinct. SOURCE ONLY / UNCOMPILED. No PP estimate
or atlas licence is supplied by these identities. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators
open OriginalJointPresievedCompiler OriginalJointPresievedCentrePayment
open OriginalJointPresievedArithmeticSupport OriginalCommonBetaActualParameters
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly All16ComputedMarkedTensorBudget
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

/-- The independent test is a SINGLE prime, not the modulus product
and not a prime word with the beta divisor appended as a fake prime. -/
def singletonPrimitiveTest (N q : ℕ) : ℝ :=
  finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q

def actualCommonBetaSingletonPP (n N : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ×ℕ→Prop) : ℝ :=
  Part3.primeProductSignedError 1 N N (activeSupport n N eta w B E)
    (jointPresievedSigma n N eta w B E) (P5S1SingletonPP.singletonWeight N (fun _=>1))

theorem singletonPrimitiveTest_eq_AP (N q : ℕ) :
    singletonPrimitiveTest N q =
      part3PrimeAPError N N q -
      (((chenPrimePrefix N).card:ℝ)-trueLogarithmicIntegral N)/(Nat.totient q:ℝ) +
      chenPrimeDivisorCount N q/(Nat.totient q:ℝ) := by
  have hAP : finiteCongruenceMass (chenPrimePrefix N) (fun _=>1) N q =
      chenPrimeAPCount N N q := by
    simp [finiteCongruenceMass,chenPrimeAPCount]
  unfold singletonPrimitiveTest
  rw [finitePrimitiveDiscrepancy,hAP,chenPrimePrefix_coprime_mass]
  unfold part3PrimeAPError
  ring

/-- Remove only zero coefficients; both signed primitive sums use the
same original common-beta coefficient, not the all-prime native sigma. -/
theorem actualCommonBetaSingletonPP_eq_full_test (n N : ℕ)
    (eta : ℚ) (w B : ℝ) (E : ℕ×ℕ→Prop) :
    actualCommonBetaSingletonPP n N eta w B E =
      ∑ q∈jointSupport n N eta w E,
        jointPresievedSigma n N eta w B E q * singletonPrimitiveTest N q := by
  unfold actualCommonBetaSingletonPP
  rw [P5S1SingletonPP.primeProductSignedError_singleton_eq]
  unfold activeSupport singletonPrimitiveTest
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hz : jointPresievedSigma n N eta w B E q=0 <;> simp [hz]

/-- Exact full PP is the original ALL16 bank on the independent
primitive singleton test plus its genuine arithmetic complement. -/
theorem adopted_singletonPP_eq_computed_bank_add_wall
    (R n N m : ℕ) (hN : 1<N) (eta : ℚ) (heta : 0<eta)
    (rho B : ℝ) (A : ∀ r, Key n m r→ℝ) :
    actualCommonBetaSingletonPP n N eta ((N:ℝ)^rho) B
      (FullMask.P1E0E1.deletionMask (N:ℝ)) =
      (∑ r∈Finset.range (R+1),
        ∑ k∈certifiedKeys n m r eta rho FullMask.P1E0E1.pairRegion,
          scalar n N m r eta 1 (A r k) k *
            tensor n N m r eta rho B (A r k) k (singletonPrimitiveTest N)) +
      ∑ q∈remainderSupport R n N m eta rho FullMask.P1E0E1.pairRegion,
        remainderRho R n N m eta rho B FullMask.P1E0E1.pairRegion q *
          singletonPrimitiveTest N q := by
  rw [actualCommonBetaSingletonPP_eq_full_test,
    ← U1011OriginalPairedRowPrimeTests.nativeMask_actual_adopted]
  exact actual_all16_computed_tensor_plus_remainder R n N m hN eta heta rho B
    FullMask.P1E0E1.pairRegion A (singletonPrimitiveTest N)

/-- Exact same-coefficient conversion from the F086 true-Li centre to
the PP primitive centre. The density is the actual common-beta density,
not nativeMean. No correction is absorbed implicitly. -/
theorem jointAP_eq_singletonPP_add_piLi_sub_divisors
    (n N : ℕ) (eta : ℚ) (w B : ℝ) (E : ℕ×ℕ→Prop) :
    jointAP n N eta w B E =
      actualCommonBetaSingletonPP n N eta w B E +
      (((chenPrimePrefix N).card:ℝ)-trueLogarithmicIntegral N) *
        jointDensity n N eta w B E -
      ∑ q∈jointSupport n N eta w E,
        jointPresievedSigma n N eta w B E q *
          (chenPrimeDivisorCount N q/(Nat.totient q:ℝ)) := by
  rw [jointAP_eq_uncut_test,actualCommonBetaSingletonPP_eq_full_test]
  unfold jointDensity physicalDensitySum
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [singletonPrimitiveTest_eq_AP]
  ring

/-- Uniform actual active modulus profile on a cap N. -/
theorem actual_common_beta_active_profile {n N : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hb : epsilon<epsilonBudget n eta nu) (E : ℕ×ℕ→Prop) :
    let S := activeSupport n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E
    S⊆Finset.Icc 1 N ∧
      (∀ q∈S, Squarefree q) ∧
      (∀ q∈S, |jointPresievedSigma n N eta ((N:ℝ)^(nu*epsilon^2))
        ((N:ℝ)^(nu*epsilon)) E q|≤1) := by
  have hp (q : ℕ) (hq : q∈activeSupport n N eta ((N:ℝ)^(nu*epsilon^2))
      ((N:ℝ)^(nu*epsilon)) E) :=
    actual_joint_arithmetic_support hN heta hnu he hb E (Finset.mem_filter.mp hq).2
  refine ⟨?_,fun q hq => (hp q hq).2.1,fun q hq => (hp q hq).2.2.2.1⟩
  intro q hq
  have hn : (1:ℝ)≤N := by exact_mod_cast hN.le
  have hpow : (N:ℝ)^(153/256:ℝ)≤N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (153/256:ℝ)≤1)
  exact Finset.mem_Icc.mpr ⟨(hp q hq).1,by exact_mod_cast
    (hp q hq).2.2.2.2.le.trans hpow⟩

/-- The existing squarefree divisor correction and reciprocal totient
budget apply to any genuinely active coefficient. The pi-Li difference
is visible, not replaced by a leading-term PNT equivalence. -/
theorem primitive_to_trueLi_error_bound
    (N : ℕ) (S : Finset ℕ) (f : ℕ→ℝ)
    (hN : 1<N) (hS : S⊆Finset.Icc 1 N)
    (hsq : ∀ q∈S, Squarefree q) (hf : ∀ q∈S, |f q|≤1) :
    |∑ q∈S, f q*(part3PrimeAPError N N q-singletonPrimitiveTest N q)| ≤
      4*(1+Real.log (N:ℝ))*|((chenPrimePrefix N).card:ℝ)-trueLogarithmicIntegral N| +
      4*(1+Real.log (N:ℝ))^2 := by
  let D : ℝ := ((chenPrimePrefix N).card:ℝ)-trueLogarithmicIntegral N
  have heq : (∑ q∈S, f q*(part3PrimeAPError N N q-singletonPrimitiveTest N q)) =
      D*(∑ q∈S, f q/(Nat.totient q:ℝ)) -
      P5PrimeDivisorMean.correction N S f (fun _=>1) := by
    unfold P5PrimeDivisorMean.correction P5PrimeDivisorMean.modulusPrimeMass
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [singletonPrimitiveTest_eq_AP]
    simp only [chenPrimeDivisorCount,Finset.sum_const,nsmul_eq_mul,mul_one]
    dsimp [D]
    ring
  have hmass : |∑ q∈S, f q/(Nat.totient q:ℝ)| ≤ 4*(1+Real.log (N:ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ q∈S, 1/(Nat.totient q:ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [abs_div,abs_of_nonneg (Nat.cast_nonneg _)]
        exact div_le_div_of_nonneg_right (hf q hq) (Nat.cast_nonneg _)
      _ ≤ _ := by
        simpa only [max_eq_right (show (1:ℝ)≤N by exact_mod_cast hN.le)] using
          sum_reciprocal_totient_subset_le_log S N hS
  have hc := P5PrimeDivisorMean.abs_correction_le_log_square N N S f
    (fun _=>1) hS hsq hf (fun _ _=>by norm_num)
  rw [max_eq_right (show (1:ℝ)≤N by exact_mod_cast hN.le)] at hc
  rw [heq]
  calc
    _ ≤ |D*(∑ q∈S, f q/(Nat.totient q:ℝ))| +
        |P5PrimeDivisorMean.correction N S f (fun _=>1)| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le (D*(∑ q∈S, f q/(Nat.totient q:ℝ))) 0
          (P5PrimeDivisorMean.correction N S f (fun _=>1)))
    _ ≤ |D|*(4*(1+Real.log (N:ℝ)))+4*(1+Real.log (N:ℝ))^2 := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hmass (abs_nonneg _)) hc
    _ = _ := by dsimp [D]; ring

/-- Actual global correction bound, no cell or rank-count multiplier.
This closes only the finite mean-transport budget. -/
theorem actual_jointAP_sub_singletonPP_bound
    (n N : ℕ) (eta : ℚ) (nu epsilon : ℝ)
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hb : epsilon<epsilonBudget n eta nu) (E : ℕ×ℕ→Prop) :
    |jointAP n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E -
      actualCommonBetaSingletonPP n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E| ≤
      4*(1+Real.log (N:ℝ))*|((chenPrimePrefix N).card:ℝ)-trueLogarithmicIntegral N| +
      4*(1+Real.log (N:ℝ))^2 := by
  rw [jointAP_eq_active,actualCommonBetaSingletonPP,
    P5S1SingletonPP.primeProductSignedError_singleton_eq,
    ←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  obtain ⟨hs,hsq,hf⟩ := actual_common_beta_active_profile hN heta hnu he hb E
  exact primitive_to_trueLi_error_bound N _ _ hN hs hsq hf

/-- The exact low-prime trim of the independent rank-one PP test.
Its low prefix stays explicit and uses the same actual rho. -/
theorem actual_singletonPP_trim_split (n N Y : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ×ℕ→Prop) (hY : Y≤N) :
    actualCommonBetaSingletonPP n N eta w B E =
      (∑ q∈activeSupport n N eta w B E,
        jointPresievedSigma n N eta w B E q *
          finitePrimitiveDiscrepancy (chenPrimePrefix Y) (fun _=>1) N q) +
      Part3.primeProductSignedError 1 N N (activeSupport n N eta w B E)
        (jointPresievedSigma n N eta w B E)
        (P5S1SingletonPP.singletonWeight N (fun p=>if Y<p then 1 else 0)) := by
  exact P5S1SingletonPP.primeProductSignedError_singleton_cutoff_split
    N Y N hY _ _

#print axioms singletonPrimitiveTest_eq_AP
#print axioms actualCommonBetaSingletonPP_eq_full_test
#print axioms adopted_singletonPP_eq_computed_bank_add_wall
#print axioms jointAP_eq_singletonPP_add_piLi_sub_divisors
#print axioms actual_common_beta_active_profile
#print axioms primitive_to_trueLi_error_bound
#print axioms actual_jointAP_sub_singletonPP_bound
#print axioms actual_singletonPP_trim_split
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
