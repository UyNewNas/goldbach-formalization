import ImbalancedChen.P2EnhancedSingletonCommonBeta
import ImbalancedChen.P2EnhancedNegativeSingletonBase

/-!
Verified proof based on commit
65bcb6228a50dbde6fb1c08981881494535cf102.
One direct instantiation of the original three-window supplier with the
common-beta physical remainder. It does not discharge the AP estimate.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Wu2008DoubleSieve
open P2EnhancedSingletonNativeLower P2EnhancedSingletonBaseIntegral
open P2EnhancedNegativeSingletonBase P2EnhancedTwentyOneManuscript
open P2EnhancedTwentyOneSameQWeighted
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

/-- At either actual child cutoff in the admitted power range, the
ordinary lower logarithm and its signed common-beta remainder use the
same native level. The choice of beta is common to all these cutoffs. -/
theorem exists_singleton_common_beta_log_child_lower
    {eta δ epsilonMax : ℝ} (heta : 0 < eta) (hδ : 0 < δ) (hMax : 0 < epsilonMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < epsilonMax ∧ beta ^ 2 ≤ eta ∧
      ∃ T : ℕ, 4 ≤ T ∧ ∀ N d cap : ℕ, T ≤ N → Even N → 0 < d → d ≤ N →
      ∀ z R s : ℝ, (N : ℝ) ^ eta ≤ z → z ≤ (cap : ℝ) → 1 < R → R ≤ N →
      s = Real.log R / Real.log z → 2 ≤ s → s ≤ 4 →
      (Real.log (s - 1) - δ) * atomTheta N d R +
        singletonCommonBetaRemainder N d cap ((N : ℝ) ^ (beta ^ 2)) z R ((N : ℝ) ^ beta) ≤
        (sieveCount N d (d * N) z : ℝ) := by
  obtain ⟨beta, hb, hb8, hbMax, hbEta, Tβ, hTβ, hBeta⟩ :=
    exists_singleton_common_beta_child_lower eta (max eta 1) (2 * δ) epsilonMax
      heta (le_max_left _ _) (by positivity) hMax
  obtain ⟨Tρ, _, hDensity⟩ := native_density_firstInterval heta (show 0 < δ / 2 by positivity)
  let childError : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ := fun N d cap z R =>
    singletonCommonBetaRemainder N d cap ((N : ℝ) ^ (beta ^ 2)) z R ((N : ℝ) ^ beta)
  have hnative : ∀ N d cap : ℕ, max Tβ Tρ ≤ N → Even N → 0 < d → d ≤ N →
      ∀ z R s : ℝ, (N : ℝ) ^ eta ≤ z → z ≤ (cap : ℝ) → 1 < R → R ≤ N →
      s = Real.log R / Real.log z → 2 ≤ s → s ≤ 4 →
      (Real.log (s - 1) - δ) * atomTheta N d R + childError N d cap z R ≤
        (sieveCount N d (d * N) z : ℝ) := by
    intro N d cap hNT he hd hdN z R s hz hcap hR hRN hs hs2 hs4
    have hNβ : Tβ ≤ N := (le_max_left _ _).trans hNT
    have hNρ : Tρ ≤ N := (le_max_right _ _).trans hNT
    have hN4 := hTβ.trans hNβ
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hN0 := zero_lt_one.trans hN1
    have hlN := Real.log_pos hN1
    have hlR := Real.log_pos hR
    have hz1 := (Real.one_lt_rpow hN1 heta).trans_le hz
    have hlz := Real.log_pos hz1
    have hzR : z ≤ R := (Real.log_le_log_iff (by linarith) (by linarith)).mp (by
      have hh := (le_div_iff₀ hlz).mp (show 1 ≤ Real.log R / Real.log z by linarith [hs])
      simpa only [one_mul] using hh)
    let r := Real.log z / Real.log (N : ℝ)
    have hlogcut := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hz
    rw [Real.log_rpow hN0] at hlogcut
    have hrlo : eta ≤ r := (le_div_iff₀ hlN).mpr hlogcut
    have hrhi : r ≤ 1 := (div_le_one hlN).mpr (Real.log_le_log (zero_lt_one.trans hz1) (hzR.trans hRN))
    have hr : r ∈ Set.Icc eta (max eta 1) := ⟨hrlo, hrhi.trans (le_max_right _ _)⟩
    have hzPow : (N : ℝ) ^ r = z := by
      dsimp only [r]
      rw [Real.rpow_def_of_pos hN0, mul_div_cancel₀ _ hlN.ne', Real.exp_log (zero_lt_one.trans hz1)]
    have hcount : logarithmicIntegral N / (Nat.totient d : ℝ) *
        (actualSmallRosserMinusDensity (d * N) cap z R -
          (2 * δ) * singularSeries (d * N) / Real.log (N : ℝ)) + childError N d cap z R ≤
        (sieveCount N d (d * N) z : ℝ) := by
      simpa only [childError, hzPow] using
        (hBeta N hNβ he d cap hd r hr R (by rw [hzPow]; exact hcap) hR
          (by rw [hzPow]; exact hzR))
    have hden := hDensity N d cap hNρ he hd hdN z R s hz hcap hR hRN hs hs2 hs4
    have hM : 0 < d * N := Nat.mul_pos hd (by omega)
    have hC := wuSingularSeries_pos _ hM
    have hCs : singularSeries (d * N) = wuSingularSeries (d * N) := by
      rw [currentChen_singularSeries_eq_liuSingularSeries, wuSingularSeries_eq_liu _ hM]
    have hpay : 2 * δ * (wuSingularSeries (d * N) / Real.log (N : ℝ)) ≤
        2 * δ * (wuSingularSeries (d * N) / Real.log R) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC.le hlR
        (Real.log_le_log (zero_lt_one.trans hR) hRN)) (by positivity)
    have hmain : (Real.log (s - 1) - δ) * (4 * wuSingularSeries (d * N) / Real.log R) ≤
        actualSmallRosserMinusDensity (d * N) cap z R -
          (2 * δ) * singularSeries (d * N) / Real.log (N : ℝ) := by
      calc
        _ = (Real.log (s - 1) - δ / 2) * (4 * wuSingularSeries (d * N) / Real.log R) -
            2 * δ * (wuSingularSeries (d * N) / Real.log R) := by ring
        _ ≤ actualSmallRosserMinusDensity (d * N) cap z R -
            2 * δ * (wuSingularSeries (d * N) / Real.log (N : ℝ)) := sub_le_sub hden hpay
        _ = _ := by rw [hCs]; ring
    have hli : 0 ≤ logarithmicIntegral N :=
      (by positivity : (0 : ℝ) ≤ (N : ℝ) / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN4)
    have hfactor : 0 ≤ logarithmicIntegral N / (Nat.totient d : ℝ) :=
      div_nonneg hli (Nat.cast_nonneg _)
    apply le_trans (add_le_add ?_ le_rfl) hcount
    have h := mul_le_mul_of_nonneg_left hmain hfactor
    convert h using 1 ; unfold atomTheta ; ring
  exact ⟨beta, hb, hb8, hbMax, hbEta, max Tβ Tρ, hTβ.trans (le_max_left _ _), hnative⟩

/-- Specialize the existing window aggregation to one common small-prime
level. The actual AP remainder is retained, without assuming its estimate. -/
theorem exists_three_negative_singletons_common_beta {ι : Type*}
    {eta epsilon epsilonMax : ℝ} (heta : 0 < eta) (heps : 0 < epsilon)
    (hMax : 0 < epsilonMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < epsilonMax ∧ beta ^ 2 ≤ eta ∧
      ∃ T : ℕ, 4 ≤ T ∧ ∀ N cap : ℕ, T ≤ N → Even N →
      ∀ (Q s0 : ℝ) (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ),
      Q ≤ (N : ℝ) → s0 ≤ 5 →
      (∀ i, 2 ≤ t i ∧ t i ≤ s0 ∧ 2 ≤ s0 * (1 - 1 / t i)) →
      (∀ j ∈ E, 0 < B j ∧ 0 ≤ weight j ∧ 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0 ∧ cutoff Q (B j) s0 ≤ cap) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      ((∑ i : Fin 3, singletonBase s0 (t i)) - epsilon) *
        (4 * logarithmicIntegral N * ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
          ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) +
        (∑ j ∈ E, weight j * ∑ i : Fin 3,
          ∑ p ∈ primeWindow (B j * N) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)),
            singletonCommonBetaRemainder N (B j * p) cap ((N : ℝ) ^ (beta ^ 2))
              (cutoff Q (B j) s0) (Q / ((B j * p : ℕ) : ℝ)) ((N : ℝ) ^ beta)) ≤
      ∑ j ∈ E, weight j * ∑ i : Fin 3,
        manuscriptSingle N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)) := by
  let δ := min 1 (epsilon / 36)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδeps : δ ≤ (epsilon / 3) / 12 := calc
    δ ≤ epsilon / 36 := min_le_right _ _
    _ = (epsilon / 3) / 12 := by ring
  obtain ⟨beta, hb, hb8, hbMax, hbEta, Tchild, _, hnative⟩ :=
    exists_singleton_common_beta_log_child_lower heta hδ hMax
  let childError : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ := fun N d cap z R =>
    singletonCommonBetaRemainder N d cap ((N : ℝ) ^ (beta ^ 2)) z R ((N : ℝ) ^ beta)
  obtain ⟨T, hT, hwindow⟩ := negative_singleton_base_of_child_lower
    (eta := eta) (epsilon := epsilon / 3) heta (by positivity) hδ hδ1 hδeps
    Tchild childError hnative
  refine ⟨beta, hb, hb8, hbMax, hbEta, ?_⟩
  exact three_negative_singletons_of_window_lower (ι := ι) (eta := eta) (epsilon := epsilon)
    T hT (fun N d cap Q s0 t =>
      ∑ p ∈ primeWindow (d * N) (cutoff Q d s0) (cutoff Q d t),
        childError N (d * p) cap (cutoff Q d s0) (Q / ((d * p : ℕ) : ℝ))) hwindow

end
end ImbalancedChen.P2EnhancedSingletonSignedAP

#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.exists_three_negative_singletons_common_beta
