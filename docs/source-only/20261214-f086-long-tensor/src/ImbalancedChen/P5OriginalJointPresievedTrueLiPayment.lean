import ImbalancedChen.P5OriginalJointPresievedSingletonPPBridge
import ImbalancedChen.P5OriginalJointPresievedPiLi
import ImbalancedChen.P5zElevenErrorTransport

/-! F086: quantitative pi-Li payment by the existing unconditional
ordinary BV theorem at modulus ONE. No new PNT input.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter
open scoped BigOperators
open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

/-- Both correction terms are paid at the root normalization, with the
same threshold for all actual masks and no growing atom-count factor. -/
theorem eventually_actual_jointAP_sub_singletonPP_paid
    (n : ℕ) (eta : ℚ) (nu epsilon reserve : ℝ)
    (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hb : epsilon<epsilonBudget n eta nu) (hr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ×ℕ→Prop,
      |jointAP n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E -
        actualCommonBetaSingletonPP n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E| ≤
        reserve*singularNormalization N := by
  obtain ⟨C,hC,hpi⟩ := eventually_piLi_log_four
  filter_upwards [hpi,eventually_one_le_nat_log,eventually_gt_atTop (1:ℕ),
    p5z_eventually_logCube_le_singularNormalization (8*C) (reserve/2) (half_pos hr),
    P5PrimeDivisorMean.eventually_log_square_cap_le_normalization (reserve/2) (half_pos hr)]
    with N hp hL hN hpay hdiv
  intro E
  let L := Real.log (N:ℝ)
  let D := |((chenPrimePrefix N).card:ℝ)-trueLogarithmicIntegral N|
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have h1 : 4*(1+L)*D ≤ (8*C)*(N:ℝ)/L^3 := by
    calc
      _ ≤ (8*L)*D := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (8*L)*(C*(N:ℝ)/L^4) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by field_simp [hL0.ne'] <;> ring
  have h2 := hdiv N le_rfl
  have hn : (1:ℝ)≤N := by exact_mod_cast hN.le
  rw [max_eq_right hn] at h2
  refine (actual_jointAP_sub_singletonPP_bound n N eta nu epsilon hN heta hnu he hb E).trans ?_
  change 4*(1+L)*D+4*(1+L)^2≤_
  calc
    _ ≤ (reserve/2)*singularNormalization N+(reserve/2)*singularNormalization N :=
      add_le_add (h1.trans hpay) h2
    _ = _ := by ring

#print axioms eventually_actual_jointAP_sub_singletonPP_paid
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
