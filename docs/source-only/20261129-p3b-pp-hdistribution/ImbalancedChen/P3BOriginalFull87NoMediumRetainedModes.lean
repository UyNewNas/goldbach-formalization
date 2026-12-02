import ImbalancedChen.P1Full87ActualTaggedCoefficient
import ImbalancedChen.P1OriginalFourthArchiveWireSource
import ImbalancedChen.P3BActualNoMediumRetainedModes

/-!
# Actual original Full87 no-medium retained modes

The two-long branch uses the same original fourth data, target cap,
tagged coefficient, weights and primitive coprime mean. The level
(599/1000) fits below (3/5); the Brun short-factor and variation
budgets use the existing fixed-width, actual block-pair proof.
-/

namespace ImbalancedChen.P3BOriginalFull87NoMediumRetainedModes

noncomputable section

open Filter Finset Part3
open scoped Topology
open P1OriginalFourthArchiveWireSource
open P1HistoricalFifthCommonSourceData (sourceData)
open P4AOriginalFull87HistoryCore (width)
open P3BActualNoMediumRetainedModes
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion P3BActualSmoothCarrierWidening
open P3BActualSmoothNoMediumGeometry
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBMediumBranchPartition

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

theorem eventually_original_full87_occupied_noMedium_retainedMode_logAccuracy
    (K A : ℕ) {b kappa rampWidth alpha a zeta : ℝ}
    (hb : 0 < b) (hWidth : 0 < rampWidth) (hZeta : 0 < zeta)
    (hShort : 18 * zeta < a) (hGapExponent : a < alpha)
    (hGap : 2 * rampWidth ≤ P4BOuterRampRoughness.baseline b kappa - alpha)
    (hPower : 30 * zeta < 1 / 20)
    (r n : ℕ) (e : ℚ) (he : 0 ≤ e) (q0 : ℕ) (chi omega : ℝ) (m : ℕ)
    (nu beta : ℝ) (hNu : 0 < nu) (hBeta : 0 < beta) (hBetaCap : nu * beta < 1 / 1000) :
    let d := sourceData originalRows4 originalAdmission4 e q0 chi omega
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
      ∀ᶠ N : ℕ in atTop,
        let w := (N : ℝ) ^ (nu * beta ^ 2)
        let z := (N : ℝ) ^ (19 / 96 : ℝ)
        let L := (N : ℝ) ^ (nu * beta)
        let Q := P4AUpperTaggedBetaAttachment.support N N w z
        let rho := P1Full87ActualTaggedCoefficient.rho (width r) n d m N N w z tau L
        ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block),
          pair ∈ blockPairBank N order →
          (∃ t : Fin 2 → Fin (N + 1), blockPairWeight K b kappa rampWidth N j order pair t ≠ 0) →
          firstMedium (originalLower (completeChartScale j) zeta)
            (originalUpper (completeChartScale j) zeta) (pair.1 ++ pair.2) = none →
          ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
            ‖finiteProductSignedError (widenedCarrier rampWidth N) Q N (fun q => (rho q : ℂ))
                (modeBlockMass K N j order pair xi)‖ ≤ (N : ℝ) / Real.log (N : ℝ)^A := by
  classical
  intro d
  have heData : 0 ≤ d.e := by
    change (0 : ℚ) ≤ e
    exact he
  obtain ⟨tau0, hTau0, hSupport⟩ :=
    P1Full87ActualTaggedSupport.data_physical_range (width r) n d heData m
      (nu * beta^2) (nu * beta) (mul_pos hNu (sq_pos_of_pos hBeta)) hBetaCap
  refine ⟨tau0, hTau0, ?_⟩
  intro tau hTau hTauLe
  filter_upwards [eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
    K A hb hWidth hZeta hShort hGapExponent hGap hPower, eventually_ge_atTop (2 : ℕ)]
    with N hLong hN
  intro w z L Q rho j order pair hBank hOcc hBranch xi hXi
  let rhoC (q : ℕ) : ℂ := rho q
  let active := Q.filter (fun q => rhoC q ≠ 0)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hGrow : (N : ℝ)^(599/1000 : ℝ) ≤ (N : ℝ)^(3/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hActive : active ⊆ Ioc 0 (Nat.floor ((N : ℝ)^(3/5 : ℝ))) := by
    intro q hq
    obtain ⟨hqQ, hnz⟩ := mem_filter.mp hq
    have hrho : rho q ≠ 0 := fun hz => hnz (by simp only [rhoC, hz, Complex.ofReal_zero])
    have hs := P4AUpperTaggedBetaAttachment.support_squarefree N N w z hqQ
    have hCap := (hSupport tau hTau hTauLe).2 N N hN z
      (P1Full87ActualCompilerReads.tag (width r) n d m N) q hrho
    exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero, Nat.le_floor (hCap.le.trans hGrow)⟩
  have hCoprime (q : ℕ) (hq : q ∈ active) : N.Coprime q :=
    (P4AUpperTaggedBetaAttachment.support_coprime_target N N w z (mem_filter.mp hq).1).symm
  have hCoeff (q : ℕ) (_ : q ∈ active) : ‖rhoC q‖ ≤ 1 := by
    change ‖(rho q : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact P4AUpperTaggedBetaAttachment.rho_abs_le_one _ _ _ _ _ _ _ _ _
  have hZero : finiteProductSignedError (widenedCarrier rampWidth N) Q N rhoC
      (modeBlockMass K N j order pair xi) =
      finiteProductSignedError (widenedCarrier rampWidth N) active N rhoC
        (modeBlockMass K N j order pair xi) := by
    unfold finiteProductSignedError
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hnot
    have hz : rhoC q = 0 := not_ne_iff.mp (fun hnz => hnot (mem_filter.mpr ⟨hq, hnz⟩))
    rw [hz, zero_mul]
  change ‖finiteProductSignedError (widenedCarrier rampWidth N) Q N rhoC
      (modeBlockMass K N j order pair xi)‖ ≤ _
  rw [hZero]
  exact hLong active rhoC hActive hCoprime hCoeff j order pair hBank hOcc hBranch xi hXi

end
end ImbalancedChen.P3BOriginalFull87NoMediumRetainedModes
