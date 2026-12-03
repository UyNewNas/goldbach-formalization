import ImbalancedChen.P5ZU1011OriginalFallbackMass
import ImbalancedChen.P5OriginalCoefficientArithmetic

/-! The first-stage actual joint count on the fixed ordinary and zero-tag cells. -/

namespace ImbalancedChen.P5Z.U1011OriginalFallback

noncomputable section

open Filter Topology
open scoped Classical
open OriginalJointPresievedNativeReduction OriginalJointPresievedCompiler
open OriginalCommonBetaActualParameters
open U1011SameRhoDensityErrorZero U1011SameRhoActualMaskDensityIntegral
open U1011OriginalPairedFixedMaskHarmonic (outerUnion)
open U1011OriginalPairedRowPrimeTests (nativeMask)
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)
open P5OriginalCoefficientArithmetic (K0 savedU1011)

private theorem eventually_trueLi_nativeMean_le_fixedJointIntegral
    (n : ℕ) (eta : ℚ) (heta : 0 < eta) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, Even N →
      trueLogarithmicIntegral N * nativeMean n N eta (fun _ => False) ≤
        (fixedJointIntegral (∅ : Finset Row) n eta + d) * singularNormalization N := by
  let F := atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}
  let I := fixedJointIntegral (∅ : Finset Row) n eta
  have hF : F ≤ atTop := inf_le_left
  have houter : outerUnion (∅ : Finset Row) = ∅ := by simp [outerUnion]
  have hmask (N : ℕ) : nativeMask (outerUnion (∅ : Finset Row)) N = fun _ => False := by
    funext p
    simp [houter, nativeMask]
  have hm : Tendsto (fun N : ℕ => nativeMean n N eta (fun _ => False) *
      Real.log (N : ℝ) / singularSeries N) F (𝓝 I) := by
    apply (tendsto_actual_same_sigma_density_integral (∅ : Finset Row) n eta heta).congr'
    filter_upwards [(eventually_gt_atTop (1 : ℕ)).filter_mono hF] with N hN
    simp only [hmask, normalizedPhysicalDensity, nativeMean_eq_physicalDensity hN heta]
  have hprod := hm.mul (tendsto_currentChen_trueLi_normalized.mono_left hF)
  rw [mul_one] at hprod
  have hb := hprod.eventually (eventually_lt_nhds (show I < I + d by linarith))
  change ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}, _ at hb
  rw [eventually_inf_principal] at hb
  filter_upwards [hb, eventually_ge_atTop (2 : ℕ)] with N hb hN
  intro heven
  have hN0 : 0 < N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN0
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hs := singularSeries_pos N
  have heq : (nativeMean n N eta (fun _ => False) * Real.log (N : ℝ) / singularSeries N) *
      (trueLogarithmicIntegral N * Real.log (N : ℝ) / (N : ℝ)) * singularNormalization N =
      trueLogarithmicIntegral N * nativeMean n N eta (fun _ => False) := by
    unfold singularNormalization
    field_simp [hs.ne', hNr.ne', hlog.ne']
  have hnorm : 0 ≤ singularNormalization N :=
    div_nonneg (mul_nonneg hs.le hNr.le) (sq_nonneg (Real.log (N : ℝ)))
  have hprodN := mul_le_mul_of_nonneg_right (hb ⟨hN0, heven⟩).le hnorm
  rwa [heq] at hprodN

set_option maxHeartbeats 800000 in
/-- At the original fixed cells the two actual counts consume their respective
physical signed sums. The beta is chosen before the ordinary PP input. -/
theorem exists_S1_joint_count_le_saved {e h precision : ℝ} {m : ℕ}
    (he : e ≤ 1 / 384) (hp : 0 < precision) (hreserve : precision ≤ 2 * e)
    (n : ℕ) (eta : ℚ) (heta : 0 < eta) (nu : ℝ) (hnu : 0 < nu)
    (hendpoint : fixedJointIntegral (∅ : Finset Row) n eta + harmonicIntegral n K0 ≤ savedU1011)
    (delta : ℝ) (hdelta : 0 < delta) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    (∀ᶠ N : ℕ in atTop, Even N → physicalDensitySum (Q N) (rho N) ≤
      K0 * (singularSeries N / Real.log (N : ℝ))) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      |signedAP n N (fun _ => False) (Q N) (rho N)| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 3) →
    ∃ b : ℝ, 0 < b ∧ b < epsilonBudget n eta nu ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
        |jointAP n N eta ((N : ℝ) ^ (nu * b ^ 2)) ((N : ℝ) ^ (nu * b)) (fun _ => False)| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ 3) →
      ∀ᶠ N : ℕ in atTop, Even N →
        currentChenUpsilon10 N + currentChenUpsilon11 N (fun _ => False) ≤
          (savedU1011 + delta) * singularNormalization N) := by
  intro policy Q rho hden hswitch
  let d := delta / 4
  have hd : 0 < d := by positivity
  obtain ⟨b, hb, hbBudget, N₀, _, hreduce⟩ := exists_original_joint_presieved_reduction n eta heta nu d hnu hd
  refine ⟨b, hb, hbBudget, ?_⟩
  rintro ⟨C, _, hpp⟩
  have hcount := eventually_unmasked_count_le_harmonicIntegral (h := h) (m := m)
    he hp hreserve n K0 d (by norm_num [K0]) hd hden hswitch
  have hord := eventually_trueLi_nativeMean_le_fixedJointIntegral n eta heta d hd
  have hpay := p5z_eventually_logCube_le_singularNormalization C d hd
  filter_upwards [hcount, hord, hpay, hpp, eventually_ge_atTop N₀] with N hc hm hp hpp hN
  intro hEven
  have hbound := hreduce N hN hEven (fun _ => False)
  dsimp only at hbound
  have hpp' := (le_abs_self _).trans ((hpp hEven).trans hp)
  have hnorm : 0 ≤ singularNormalization N :=
    div_nonneg (mul_nonneg (singularSeries_pos N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  have hc' := hc hEven
  have hm' := hm hEven
  let I := fixedJointIntegral (∅ : Finset Row) n eta
  let J := harmonicIntegral n K0
  let H := singularNormalization N
  calc
    _ ≤ _ := hbound
    _ ≤ ((J + d) * H + (I + d) * H) + d * H + d * H :=
      add_le_add_left (add_le_add (add_le_add hc' hm') hpp') _
    _ = (I + J + delta) * H := by dsimp only [d]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_left hendpoint delta) hnorm

end

end ImbalancedChen.P5Z.U1011OriginalFallback
