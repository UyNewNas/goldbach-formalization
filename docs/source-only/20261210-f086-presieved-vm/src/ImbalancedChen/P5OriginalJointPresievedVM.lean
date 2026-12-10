import ImbalancedChen.P5OriginalJointPresievedPrimitivePP
import ImbalancedChen.P5U1011SingletonTrimAsymptotic
import ImbalancedChen.P5SingletonProperPowerPayment
import ImbalancedChen.P5SingletonProperPowerFibre

/-! F086 S1: bind the existing trim and proper-power payments to the
same active common-beta presieved coefficient. No signed analytic bound. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedVM
noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts U1011SingletonTrimAsymptotic
open SingletonProperPowerPayment SingletonProperPowerFibre
open OriginalCommonBetaActualParameters OriginalJointPresievedCompiler
open OriginalJointPresievedCentrePayment OriginalJointPresievedArithmeticSupport
open OriginalJointPresievedPrimitivePP

theorem eventually_original_joint_upper_trim_vonMangoldt
    (κ reserve : ℝ) (hk : 0 < κ) (hk1 : κ < 1) (hr : 0 < reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta →
      ∀ nu epsilon : ℝ, 0 < nu → 0 < epsilon →
      epsilon < epsilonBudget n eta nu → ∀ E : ℕ × ℕ → Prop,
      let w := (N : ℝ) ^ (nu * epsilon ^ 2)
      let B := (N : ℝ) ^ (nu * epsilon)
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
          U11Adaptive.weight N t) +
        ((chenPrimePrefix N).card : ℝ) * jointDensity n N eta w B E +
        (finiteProductSignedError (Finset.range (N+1)) (activeSupport n N eta w B E) N
          (fun q => (jointPresievedSigma n N eta w B E q : ℂ))
          (labelledVonMangoldtProductMass 1 N
            (fun p => primeTrim N κ (labelledProduct p : ℝ)))).re +
        reserve * singularNormalization N := by
  have hthird : 0 < reserve / 3 := by positivity
  filter_upwards [eventually_original_joint_upper_primitivePP (reserve/3) hthird,
    trim_residual_paid κ hk hk1 (reserve/3) hthird,
    eventually_proper_power_paid κ (reserve/3) hthird,
    eventually_gt_atTop (1 : ℕ)] with N hcount htrim hpower hN
  intro n eta heta nu epsilon hnu he heBudget E
  let w := (N : ℝ) ^ (nu * epsilon ^ 2)
  let B := (N : ℝ) ^ (nu * epsilon)
  let Q := activeSupport n N eta w B E
  let rho := jointPresievedSigma n N eta w B E
  let W : (Fin 1 → Fin (N+1)) → ℝ := fun p => primeTrim N κ (labelledProduct p : ℝ)
  have hprofile (q : ℕ) (hq : q ∈ Q) :=
    actual_joint_arithmetic_support hN heta hnu he heBudget E (Finset.mem_filter.mp hq).2
  have hQ : Q ⊆ Finset.Icc 1 N := by
    intro q hq
    have hd := hprofile q hq
    have hpow : (N : ℝ) ^ (153 / 256 : ℝ) ≤ N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ N by exact_mod_cast Nat.le_of_lt hN) (by norm_num : (153 / 256 : ℝ) ≤ 1)
    exact Finset.mem_Icc.mpr ⟨hd.1, by exact_mod_cast hd.2.2.2.2.le.trans hpow⟩
  have hunit : ∀ q ∈ Q, |rho q| ≤ 1 := fun q hq => (hprofile q hq).2.2.2.1
  have ht := (le_abs_self _).trans (htrim Q rho hQ hunit)
  have hp := hpower Q rho (fun q hq => ⟨(hprofile q hq).1,(hprofile q hq).2.2.2.2⟩) hunit
  have hresEq :
      finiteProductSignedError (Finset.range (N+1)) Q N
        (fun q => (rho q : ℂ)) (labelledProperPowerResidual 1 N W) =
      ((∑ q ∈ Q, rho q *
        ∑ b ∈ (Finset.range (N+1)).filter (fun b => IsPrimePow b ∧ ¬b.Prime),
        ((if Nat.ModEq q b N then
          primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))
          else 0) -
          (primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))) *
            ((if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ)))) : ℂ) := by
    unfold finiteProductSignedError
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_natCast, apply_ite Complex.ofReal,
      Complex.ofReal_zero, Complex.ofReal_one]
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    dsimp only [W]
    rw [properPowerResidual_one_eq N κ b hb]
    by_cases hp : IsPrimePow b ∧ ¬b.Prime
    · have hp' : properPrimePower b := hp
      simp [hp, hp', vonMangoldtOverLog, finiteProductKernel,
        Complex.ofReal_mul, Complex.ofReal_div] <;> split_ifs <;> ring
    · have hp' : ¬ properPrimePower b := hp
      simp [hp, hp']
  have hres : -(finiteProductSignedError (Finset.range (N+1)) Q N
      (fun q => (rho q : ℂ)) (labelledProperPowerResidual 1 N W)).re ≤
        (reserve/3) * singularNormalization N := by
    rw [hresEq, Complex.ofReal_re]
    exact (neg_le_abs _).trans hp
  have hB : ∀ t ∈ labelledPrimeTuples 1 N, W t ≠ 0 →
      labelledProduct t ∈ Finset.range (N+1) := by
    intro t _ _
    rw [P5S1SingletonPP.labelledProduct_singleton]
    exact Finset.mem_range.mpr (t 0).isLt
  have hsplit : primeProductSignedError 1 N N Q rho
      (P5S1SingletonPP.singletonWeight N (fun _ => 1)) =
      primeProductSignedError 1 N N Q rho W +
      primeProductSignedError 1 N N Q rho (fun p => 1 - primeTrim N κ (labelledProduct p : ℝ)) := by
    change primeProductSignedError 1 N N Q rho (fun _ => 1) = _
    unfold primeProductSignedError
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    dsimp [W]
    ring
  have hre := congrArg Complex.re
    (primeProductSignedError_eq_vonMangoldt_sub_properPower
      1 N N Q (Finset.range (N+1)) rho W hB)
  simp only [Complex.ofReal_re, Complex.sub_re] at hre
  have hc := hcount n eta heta nu epsilon hnu he heBudget E
  dsimp only at hc ⊢
  change _ ≤ _ + ((chenPrimePrefix N).card : ℝ) * jointDensity n N eta w B E +
    primeProductSignedError 1 N N Q rho (P5S1SingletonPP.singletonWeight N (fun _ => 1)) +
    (reserve/3) * singularNormalization N at hc
  rw [hsplit] at hc
  change _ ≤ _ + ((chenPrimePrefix N).card : ℝ) * jointDensity n N eta w B E +
    (finiteProductSignedError (Finset.range (N+1)) Q N (fun q => (rho q : ℂ))
      (labelledVonMangoldtProductMass 1 N W)).re + reserve * singularNormalization N
  linarith only [hc, ht, hre, hres]

end
end ImbalancedChen.P5Z.OriginalJointPresievedVM
