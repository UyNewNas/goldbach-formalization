import ImbalancedChen.P5ZU1011OriginalCountIntegral
import ImbalancedChen.P5ZU1011OriginalSameQSeed
import ImbalancedChen.Part5OriginalU34H430ClampKnot
import MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965Section13HatSource

open ImbalancedChen ImbalancedChen.P5Z
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open U1011SameRhoFixedCellPolyhedralIntegral (cellValue)
open Set Part5UpperTables Part5OriginalUpsilon5CausalDictionary
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles
open U1011SameRhoNativePrimeBoxDensity
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenStaticCellWinner
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U11Integral (tags guarded)

set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

private theorem H248_two_exact : H248 2 = (37051106177624312459104 : ℝ) / 2 ^ 80 := by
  rw [H248, upperFloor_two_eq_knot50]
  have h49 : H248Numerators (49 : Fin 200) = (37051106177624312459104 : ℤ) := by decide +kernel
  have h50 : H248Numerators (50 : Fin 200) = (37051106177624312459104 : ℤ) := by decide +kernel
  simp [floorKnotValue, floorValue, h49, h50]

private theorem gap (p : Policy) (B : Box) (eta : ℚ)
    (hz : 0 < (cutoffExponent p B eta : ℝ))
    (hR : 0 < (physicalResidual p B eta : ℝ))
    (hq : (physicalResidual p B eta : ℝ) / (cutoffExponent p B eta : ℝ) ∈ Ico (2 : ℝ) (101 / 50)) :
    4 * ((37051106177624312459104 : ℝ) / 2 ^ 80) / (physicalResidual p B eta : ℝ) ≤
      ordinaryLimit p B eta - nativeCost p B eta := by
  have hsource := jr1965Section13HatSourceContract
  have hcoeff : ordinaryLimit p B eta = 4 / (physicalResidual p B eta : ℝ) := by
    unfold ordinaryLimit
    rw [suzukiContinuousUpperFactorFirstIntervalIdentity_of_sourceContract jr1965Section13HatLayers hsource _
      (by linarith only [hq.1]) (by linarith only [hq.2]),
      suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract hsource,
      Real.exp_neg]
    field_simp [hz.ne', hR.ne', Real.exp_ne_zero]
    ring
  rw [hcoeff, nativeCost, ← H248_two_exact]
  have htab := BufferedOrdinaryClamp.H248_two_le_right hq
  apply (div_le_iff₀ hR).2
  have hE : (4 / (physicalResidual p B eta : ℝ) -
      4 * (1 - H248 ((physicalResidual p B eta : ℝ) / (cutoffExponent p B eta : ℝ))) /
        (physicalResidual p B eta : ℝ)) * (physicalResidual p B eta : ℝ) =
      4 * H248 ((physicalResidual p B eta : ℝ) / (cutoffExponent p B eta : ℝ)) := by
    field_simp [hR.ne']
    ring
  rw [hE]
  linarith only [htab]

private def j : Grid 1023 := ![315, 212, 113, 49]
private def auditBox : Box := gridBox 1023 j
private def eta : ℚ := 1 / 100000
private def p : Policy := ⟨11, by decide +kernel⟩

private theorem ratio_check (p : Policy) (hc : wholeBoxEligibleTest p auditBox = true) :
    (2 : ℚ) ≤ physicalResidual p auditBox eta / cutoffExponent p auditBox eta ∧
      physicalResidual p auditBox eta / cutoffExponent p auditBox eta < 101 / 50 := by
  have hp := rational_parameters p auditBox eta (gridBox_valid _ _) (gridBox_lower_positive _ _ 3) hc (by decide +kernel)
  have hR := hp.2.2.2.2.2.1
  have hρ := hp.2.2.2.2.1
  have hρ' : rho p auditBox eta ≤ 1 / 100000 / 64 :=
    NearCapRationalParameters.delta_le_eta _ _ _
  have hξ : xi p auditBox eta ≤ 1 / 100000 / 64 :=
    (NearCapRationalParameters.xi_le_delta _ _ _ _).trans hρ'
  have hcorner := corner_mem_region auditBox (gridBox_valid _ _)
  have hcap : (capLower p auditBox : ℝ) ≤ 153 / 256 := by
    refine (cap_bounds p auditBox hcorner).1.trans ?_
    unfold cap
    split_ifs with h15
    · by_cases hs : selectedMass p (corner auditBox) ≤ (25 / 128 : ℝ)
      · exact (min_le_left _ _).trans (by linarith only [hs])
      · exact (min_le_right _ _).trans (by linarith only [le_of_not_ge hs])
    · have hv := gridBox_lower_positive 1023 j 2
      have hv' : 0 ≤ corner auditBox 2 := (Rat.cast_pos.mpr hv).le
      linarith only [hv']
  have hcapQ : capLower p auditBox ≤ 153 / 256 := (Rat.cast_le (K := ℝ)).mp (by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hcap)
  have hconst : (153 / 256 : ℚ) - Tplus auditBox < 2 * (auditBox.lo 3 - 1 / 100000 / 64) := by
    decide +kernel
  have hlt : physicalResidual p auditBox eta < 2 * (auditBox.lo 3 - xi p auditBox eta) := by
    unfold physicalResidual
    linarith only [hp.2.1, hp.2.2.1, hcapQ, hconst, hξ]
  have hw : 0 < auditBox.lo 3 - xi p auditBox eta := by linarith only [hlt, hR]
  have h2ρ : (0 : ℚ) < 2 + rho p auditBox eta := by linarith only [hρ]
  have hz : cutoffExponent p auditBox eta = physicalResidual p auditBox eta / (2 + rho p auditBox eta) := by
    unfold cutoffExponent
    apply min_eq_right
    apply (div_le_iff₀ h2ρ).mpr
    nlinarith only [hlt, mul_nonneg hw.le hρ.le]
  rw [hz]
  have hq : physicalResidual p auditBox eta / (physicalResidual p auditBox eta / (2 + rho p auditBox eta)) =
      2 + rho p auditBox eta := by field_simp [hR.ne', h2ρ.ne']
  rw [hq]
  constructor <;> linarith only [hρ, hρ']

private theorem ordinary_chosen : chosenTag auditBox ≠ 0 := by
  have hcert : wholeBoxEligibleTest p auditBox = true := by decide +kernel
  have hmem : p.val.succ ∈ tags bank := by decide +kernel
  have hchoice := staticKernel_corner_le_candidate auditBox p.val.succ hmem
  intro hz
  rw [staticKernel_eq_fallback auditBox hz] at hchoice
  have hallowed : certified auditBox p.val (corner auditBox) := by
    simpa only [certified, dif_pos p.isLt] using hcert
  have hcan : candidateKernel auditBox p.val.succ (corner auditBox) = ordinary auditBox p.val (corner auditBox) := by
    simp [candidateKernel, guarded, hallowed]
  rw [hcan, ordinary_corner] at hchoice
  have hden : (4 / 27 : ℝ) ≤ typedResidual p (corner auditBox) := by
    norm_num [typedResidual, cap, selectedMass, Selected, sourceId, p, corner, auditBox, gridBox,
      lower, upper, j, qLogPrimeMeshLo, qLogPrimeMeshPoint, U11SelectedLargest.prefixSum, Fin.sum_univ_four,
      show ((j 2).val) = 113 by rfl, show ((j 3).val) = 49 by rfl,
      show Nat.testBit 12 0 = false by decide, show Nat.testBit 12 1 = false by decide,
      show Nat.testBit 12 2 = true by decide, show Nat.testBit 12 3 = true by decide,
      show (( ![315, 212, 113, 49] : Grid 1023) 2).val = 113 by rfl,
      show (( ![315, 212, 113, 49] : Grid 1023) 3).val = 49 by rfl]
  have hnon := (U11H248.H248_bounds (max 2 (typedResidual p (corner auditBox) / corner auditBox 3))).1
  have hupper : 4 * (1 - H248 (max 2 (typedResidual p (corner auditBox) / corner auditBox 3))) /
      max (417 / 5000 : ℝ) (typedResidual p (corner auditBox)) ≤ 27 := by
    have hh := hden.trans (le_max_right (417 / 5000 : ℝ) (typedResidual p (corner auditBox)))
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hh)).2
    linarith only [hh, hnon]
  have harg : (1 : ℝ) ≤ max 2 (U1011OriginalSwitchedOscillation.argument (corner auditBox)) :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hB2 : 0 < corner auditBox 2 ∧ corner auditBox 2 ≤ 101 / 1000 := by
    norm_num [corner, auditBox, gridBox, lower, upper, j, qLogPrimeMeshLo, qLogPrimeMeshPoint,
      show (( ![315, 212, 113, 49] : Grid 1023) 2).val = 113 by rfl]
  have hswitch : 27 < U1011OriginalSwitchedOscillation.extendedSwitched (corner auditBox) := by
    unfold U1011OriginalSwitchedOscillation.extendedSwitched
    apply (lt_div_iff₀ hB2.1).2
    have hω := LiLiuPrereqBuchstab.one_half_le_buchstab harg
    have hK : (6 : ℝ) ≤ currentK := by norm_num [currentK]
    nlinarith only [hω, hK, hB2.2, mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hω)]
  exact (not_lt_of_ge (hchoice.trans hupper)) hswitch

private theorem auditBox_in_domain10 : auditBox.region ⊆ U1011OriginalSixteenU10Geometry.domain10 := by
  intro v hv
  have h3 : (417 / 5000 : ℝ) ≤ (auditBox.lo 3 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : (417 / 5000 : ℚ) ≤ auditBox.lo 3)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have h32 : (auditBox.hi 3 : ℝ) < (auditBox.lo 2 : ℝ) :=
    (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel)
  have h21 : (auditBox.hi 2 : ℝ) < (auditBox.lo 1 : ℝ) :=
    (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel)
  have h10 : (auditBox.hi 1 : ℝ) < (auditBox.lo 0 : ℝ) :=
    (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel)
  have h0 : (auditBox.hi 0 : ℝ) < 19 / 125 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : auditBox.hi 0 < (19 / 125 : ℚ))
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  exact ⟨h3.trans (hv.1 3), ((hv.2 3).trans_lt h32).trans_le (hv.1 2),
    ((hv.2 2).trans_lt h21).trans_le (hv.1 1), ((hv.2 1).trans_lt h10).trans_le (hv.1 0),
    (hv.2 0).trans_lt h0⟩

/-- Verification of a consumed ordinary cell, using the literal compiler tag. -/
theorem f086_actual_cell_requires_positive_defect :
    let p := boxPolicy auditBox
    let R := (physicalResidual p auditBox eta : ℝ)
    cell 1023 j ⊆ U1011OriginalSixteenU10Geometry.domain10 ∧
      0 < cellValue 1023 eta j - nativeCost p auditBox eta ∧
      4 * ((37051106177624312459104 : ℝ) / 2 ^ 80) / R ≤ cellValue 1023 eta j - nativeCost p auditBox eta := by
  intro p R
  have hc := (boxPolicy_certificate auditBox ordinary_chosen).2
  have hR : 0 < R := by
    have h := (rational_parameters p auditBox eta (gridBox_valid _ _) (gridBox_lower_positive _ _ 3) hc (by decide +kernel)).2.2.2.2.2.1
    change (0 : ℝ) < (physicalResidual p auditBox eta : ℝ)
    exact_mod_cast h
  have hz := (actual_cell_density_parameters p auditBox eta (gridBox_valid _ _) (gridBox_lower_positive _ _ 3) hc (by decide +kernel)).1
  have hqr := ratio_check p hc
  have hq : (physicalResidual p auditBox eta : ℝ) / (cutoffExponent p auditBox eta : ℝ) ∈ Ico (2 : ℝ) (101 / 50) := by
    constructor
    · exact_mod_cast hqr.1
    · have h := (Rat.cast_lt (K := ℝ)).mpr hqr.2
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have hv : cellValue 1023 eta j = ordinaryLimit p auditBox eta := if_neg ordinary_chosen
  rw [hv]
  have h := gap p auditBox eta hz hR hq
  exact ⟨(cell_subset_closed_box 1023 j).trans auditBox_in_domain10,
    lt_of_lt_of_le (div_pos (by norm_num) hR) h, h⟩

#print axioms f086_actual_cell_requires_positive_defect
#print axioms U1011OriginalSixteenJointNearCapCompiler.compiled_short_seed_cutoff

/-- The same consumed U10 cell satisfies the common-Q short-seed guard. -/
theorem f086_actual_cell_sameQ_guard :
    let p := boxPolicy auditBox
    (nu p auditBox eta : ℝ) - 20 * (delta p auditBox eta : ℝ) -
      (∑ i : Fin 4, (auditBox.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p auditBox eta : ℝ) := by
  intro p
  have hc := (boxPolicy_certificate auditBox ordinary_chosen).2
  have hp := rational_parameters p auditBox eta (gridBox_valid _ _) (gridBox_lower_positive _ _ 3) hc (by decide +kernel)
  have hG : Tplus auditBox + auditBox.lo 3 ≤ G p auditBox := by
    have hg := fullUpper_le_G p auditBox 3
    rw [lastUpper_eq_Tplus] at hg
    have hlo : auditBox.lo 3 ≤ auditBox.hi 3 := gridBox_valid 1023 j 3
    exact (add_le_add_right hlo _).trans hg
  have hR := NearCapRationalParameters.residual_lower (G p auditBox) (capLower p auditBox) eta
    (Tplus auditBox) (auditBox.lo 3) hG
  change auditBox.lo 3 + 44 * delta p auditBox eta ≤ physicalResidual p auditBox eta at hR
  have hfloor : (9 / 100 : ℚ) ≤ auditBox.lo 3 := by decide +kernel
  have hq := (div_lt_iff₀ hp.2.2.2.2.2.2).mp (ratio_check p hc).2
  have hZR : (physicalResidual p auditBox eta : ℝ) < 101 / 50 * (cutoffExponent p auditBox eta : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul] using (Rat.cast_lt (K := ℝ)).mpr hq
  have hZ : (1 / 25 : ℝ) ≤ (cutoffExponent p auditBox eta : ℝ) := by
    have h : (9 / 100 : ℚ) ≤ physicalResidual p auditBox eta := by linarith only [hfloor, hR, hp.2.2.1]
    have h' : (9 / 100 : ℝ) ≤ (physicalResidual p auditBox eta : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h
    linarith only [h', hZR]
  have hwidth : (Tplus auditBox : ℝ) - ∑ i : Fin 4, (auditBox.lo i : ℝ) ≤ 1 / 1000 := by
    have hh : Tplus auditBox - ∑ i : Fin 4, auditBox.lo i ≤ (1 / 1000 : ℚ) := by decide +kernel
    simpa only [Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hh
  simp only [physicalResidual, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat] at hZR
  linarith only [hwidth, hZ, hZR]

#print axioms f086_actual_cell_sameQ_guard
#print axioms U1011OriginalSameQSeed.eventually_cell_short_seed
#print axioms U1011OriginalSameQSeed.eventually_cell_gammaOne
#print axioms U1011OriginalSameQSeed.exists_cell_gammaOne_long
#print axioms U1011OriginalSameQSeed.cell_gammaOne_native_scope
#check @U1011OriginalSameQSeed.exists_cell_gammaOne_long
#print axioms P2EnhancedNegativeSingletonBase.negative_singleton_native_window_lower
#print axioms U1011OriginalSameQSeed.exists_cell_gammaTwoFour_long
#print axioms U1011OriginalSameQSeed.cell_gammaTwoFour_native_scope
#print axioms U1011OriginalSameQSeed.exists_cell_short_seed_with_first_four
#check @U1011OriginalSameQSeed.exists_cell_short_seed_with_first_four
