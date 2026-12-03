import ImbalancedChen.P3BAll16ActualPairedMedium
import ImbalancedChen.P3BAll16ComputedWSmoothPP

/-! F043, `coef:prime-product-insertion` and `eq:current-PP`. Return the
paired HB modes to the original smooth prime discrepancy on one certified
cell, with a logarithmic order chosen before the mesh and the cell. -/

namespace ImbalancedChen.P5Z.ActualComputedWLocalScale

open Classical Finset Filter MeasureTheory ImbalancedChen.Part3
open scoped BigOperators Topology
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P3BActualMediumSlot
open ImbalancedChen.P3BActualMediumRoleProfile
open ImbalancedChen.P3BActualNormalizedOccurrences
open ImbalancedChen.P3BActualSmoothBlockOrders ImbalancedChen.P3BActualSmoothFourierInsertion
open ImbalancedChen.P3BActualSmoothCarrierWidening ImbalancedChen.P3BActualSmoothNoMediumGeometry
open ImbalancedChen.P3BActualSmoothNoMediumReserves ImbalancedChen.P3BActualFourierLowModeReduction
open ImbalancedChen.Part3.M001.F041Drappeau20261203
open ImbalancedChen.Part3.MarkedWholeBoxTensor ImbalancedChen.Part3.ProperPowerChartSum
open P4B
open ActualRoughHeathBrownWords HBRightClosedDyadicRoles ActualHBDyadicOccurrenceFamily
open ActualHBDyadicProductWindow ActualHBMediumBranchPartition
open All16MarkedCommonFineSource All16ComputedWholeWordAssignment
open U1011OriginalFifteenMediumNumericGates
open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters
open OriginalJointPresievedArithmeticSupport U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenNearCapBoxProfiles
open ImbalancedChen.P3BActualSmoothProjectedCharts
open ImbalancedChen.P3BActualSmoothChartPartition
open ImbalancedChen.P3BActualSmoothReciprocalLogJets ImbalancedChen.P3BActualNoMediumRetainedModes
open U1011OriginalSixteenPolicyBank.BoxCertificates
open private blockPairMass_eq_zero_of_unoccupied from ImbalancedChen.P3BActualRetainedModeChartBudget
open private orderScalar_norm_le from ImbalancedChen.P3BActualBlockFibreDivisorMass

noncomputable section

open ImbalancedChen.P3BActualFourierEnvelopeAsymptotic
open ImbalancedChen.P3BActualSmoothProjectedBudget
open private signedError_filter_active from ImbalancedChen.P3BAll16ComputedWFourier

/-- A uniform signed low-mode estimate on the enlarged complete-product
carrier pays each original occupied block at the required logarithmic order. -/
private theorem eventually_paired_block_of_retained_modes
    (P K : ℕ) (b kappa width : ℝ) (hwidth : 0 < width)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) {D : ℝ} (hD : 0 ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (j : Fin 2 → ℕ), (∀ i, 2 ≤ Real.log ((2 : ℝ)^j i)) →
      ∀ (order : Fin 2 → Fin 3) (pair : List Block × List Block)
        (Q : Finset ℕ) (rho : ℕ → ℂ),
        Q ⊆ Ioc 0 (Nat.floor ((N : ℝ)^θ)) → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
        (∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N rho
            (modeBlockMass K N j order pair xi)‖ ≤ D * (N : ℝ) / Real.log (N : ℝ)^P) →
        ‖finiteProductSignedError (physicalCarrier width N) Q N rho
          (blockPairMass K b kappa width N j order pair)‖ ≤ E * (N : ℝ) / Real.log (N : ℝ)^P := by
  let c := 4096 * Real.exp width
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc1 : 1 ≤ c := by
    have he := Real.one_le_exp_iff.mpr hwidth.le
    dsimp only [c]
    linarith
  obtain ⟨M, hM, hBudget⟩ := eventually_signedModeError_le_linear_log_power
    (C := c + 1) (by positivity) hθ hθ1
  obtain ⟨C₁, C₂, hC₁, hC₂, hFourier⟩ :=
    exists_signedBlock_fourier_truncation_bound (P + 145) K b kappa width hwidth
  refine ⟨C₁ * D + C₂ * M, by positivity, ?_⟩
  filter_upwards [hBudget, eventually_ge_atTop (2 : ℕ)] with N hAtN hN
  intro j hj order pair Q rho hQ hRho hLow
  let Y := Nat.ceil (c * (N : ℝ))
  let H := 1 + Real.log (N : ℝ)
  let V := Real.log (N : ℝ)
  have hVp : 0 < V := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hH : 1 ≤ H := le_add_of_nonneg_right hVp.le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hY : N ≤ Y := by
    have hprod : (N : ℝ) ≤ c * (N : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hc1
    exact_mod_cast hprod.trans (Nat.le_ceil (c * (N : ℝ)))
  have hYCap : (Y : ℝ) ≤ (c + 1) * (N : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hc.le (Nat.cast_nonneg N))
    change (Y : ℝ) < c * (N : ℝ) + 1 at hceil
    linarith
  have hB : widenedCarrier width N ⊆ Icc 1 Y := by
    have hYEq : 4096 * (Real.exp width * (N : ℝ)) = c * (N : ℝ) := by
      dsimp only [c]
      rw [mul_assoc]
    simp only [widenedCarrier, hYEq, Y]
    exact Subset.rfl
  have hAll (xi : EuclideanSpace ℝ (Fin 2)) :
      ‖finiteProductSignedError (widenedCarrier width N) Q N rho
        (modeBlockMass K N j order pair xi)‖ ≤ M * (N : ℝ) * H^145 :=
    hAtN K Y j order pair _ Q rho xi hY hYCap hB hQ hRho
  have hHV : V ≤ H := by dsimp only [H, V]; linarith
  have hPow : V^P ≤ H^P := pow_le_pow_left₀ hVp.le hHV P
  have hDiv : (N : ℝ) / H^P ≤ (N : ℝ) / V^P :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hVp _) hPow
  rw [blockPairSignedError_eq_widened K b kappa width N hN hwidth j order pair Q rho]
  calc
    _ ≤ C₁ * (D * (N : ℝ) / V^P) + (C₂ / H^(P + 145)) * (M * (N : ℝ) * H^145) :=
      hFourier N hN j hj order pair _ Q rho H _ _ hH (by positivity) (by positivity) hLow hAll
    _ = C₁ * (D * (N : ℝ) / V^P) + C₂ * M * ((N : ℝ) / H^P) := by
      have hPowSplit : H^(P + 145) = H^P * H^145 := by rw [← pow_add]
      have hHp : 0 < H := zero_lt_one.trans_le hH
      rw [hPowSplit]
      field_simp
    _ ≤ C₁ * (D * (N : ℝ) / V^P) + C₂ * M * ((N : ℝ) / V^P) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hDiv (mul_nonneg hC₂ hM.le)) _
    _ = _ := by ring


/-- A uniform block-pair estimate pays the twelve extra logarithms from
the fixed occurrence bank. It delivers the bound needed per chart order. -/
private theorem projected_order_of_paired_blocks
    (P K : ℕ) (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (B Q : Finset ℕ) (rho : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hlog : 1 ≤ Real.log (N : ℝ))
    (hBlocks : ∀ pair ∈ blockPairBank N order,
      ‖finiteProductSignedError B Q N rho (blockPairMass K b kappa width N j order pair)‖ ≤
        C * (N : ℝ) / Real.log (N : ℝ) ^ (P + 12)) :
    ‖finiteProductSignedError B Q N rho
        (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
          (projectedChartWeight K b kappa width N j) order)‖ ≤
      ((1 / Real.log 2 + 2)^12 * C) * (N : ℝ) / Real.log (N : ℝ) ^ P := by
  rw [projectedChartSignedError_eq_sum_fixedBlocks]
  let L := Real.log (N : ℝ)
  let D : ℝ := (1 / Real.log 2 + 2)^12
  let E := C * (N : ℝ) / L ^ (P + 12)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hE : 0 ≤ E := div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hL.le _)
  calc
    _ ≤ ∑ pair ∈ blockPairBank N order,
        ‖finiteProductSignedError B Q N rho (blockPairMass K b kappa width N j order pair)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _pair ∈ blockPairBank N order, E := Finset.sum_le_sum hBlocks
    _ = ((blockPairBank N order).card : ℝ) * E := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D * L ^ (12 : ℕ)) * E :=
      mul_le_mul_of_nonneg_right (blockPairBank_card_le_log hlog order) hE
    _ = _ := by
      change (D * L ^ (12 : ℕ)) * E = (D * C) * (N : ℝ) / L ^ P
      dsimp only [E]
      rw [pow_add]
      field_simp [hL.ne']


/-- The original Fourier block on the same certified physical moduli has the signed
logarithmic bound at any prescribed logarithmic order. The actual
F040 row and its coordinate caps are derived from occupation. -/
private theorem eventually_paired_medium_fourier
    (P n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {b trim width kap alpha a : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta / 200)
    (htrim : 0 < trim + width) (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * zeta n eta < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) (((sigma n eta / 280) / 8) / (44 * (kap + 120))))) :
    ∃ E : ℝ, 0 ≤ E ∧ ∃ m0 : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ (j : Fin 2 → ℕ), (∀ i, 2 ≤ Real.log ((2 : ℝ) ^ j i)) →
      ∀ (order : Fin 2 → Fin 3) (pair : List Block × List Block) (witness : Fin 2 → Fin (N + 1)),
      pair ∈ blockPairBank N order → blockPairWeight K b trim width N j order pair witness ≠ 0 →
      (∃ pos, firstMedium (originalLower (completeChartScale j) (zeta n eta))
        (originalUpper (completeChartScale j) (zeta n eta)) (pair.1 ++ pair.2) = some pos) →
      ∀ {m r : ℕ}, m0 ≤ m → r ≤ R → ∀ {M : Set (ℝ × ℝ)} (key : Key n m r),
      WholeCell eta (nu * eps ^ 2) M key.1 key.2.1 key.2.2 →
      let ω := nu * eps ^ 2
      let βLevel := nu * eps
      let Q := wholeCellModuli N eta ω key.1 key.2.1 key.2.2
      let ρ := jointPresievedSigma n N eta ((N : ℝ) ^ ω) ((N : ℝ) ^ βLevel) (nativeMask M N)
      ‖finiteProductSignedError (physicalCarrier width N) Q N (fun q => (ρ q : ℂ))
        (blockPairMass K b trim width N j order pair)‖ ≤ E * N / Real.log N ^ P := by
  obtain ⟨D, hD, Nv, m0, hmode⟩ := exists_whole_cell_paired_medium_mode_log_saving
    n R K hK eta heta hnu heps he (b := b) hwidth hkap hsmall htrim hreserve
    J₀ hJ t khol RM RH lambda RE hClassical ((P + 2 : ℕ) : ℝ) (by positivity)
  obtain ⟨E, hE, hFourier⟩ := eventually_paired_block_of_retained_modes P K b trim width hwidth
    (θ := 153 / 256) (D := 36 * D) (by norm_num) (by norm_num) (by positivity)
  have hz := (analytic_choice_bounds n eta heta).1
  have hgap' : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  refine ⟨E, hE, m0, ?_⟩
  filter_upwards [hFourier, eventually_ge_atTop Nv, eventually_ge_atTop (2 : ℕ),
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 1,
    eventually_occupied_medium_mode_error_eq_atom_sum K hb hwidth hz hshort hgapExponent hgap,
    eventually_owned_group_products_le_target K hb hwidth ha hgapA,
    eventually_actual_medium_owner_local_window K hK (b := b) hwidth hkap hz hgap'] with
      N hF hNv hN hlog hRows hCaps hWin
  intro j hj order pair witness hbank hocc hpos m r hm hr M key hcell ω βLevel Q ρ
  let S := Q.filter (fun q => ρ q ≠ 0)
  have hdata (q : ℕ) (hq : q ∈ S) :=
    actual_joint_arithmetic_support (by omega : 1 < N) heta hnu heps he (nativeMask M N)
      (mem_filter.mp hq).2
  have hS : S ⊆ Ioc 0 ⌊(N : ℝ) ^ (153 / 256 : ℝ)⌋₊ :=
    fun q hq => mem_Ioc.mpr ⟨(hdata q hq).1, Nat.le_floor (hdata q hq).2.2.2.2.le⟩
  have hρ (q : ℕ) (hq : q ∈ S) : ‖(ρ q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hdata q hq).2.2.2.1
  have hlogp : 0 < Real.log N := zero_lt_one.trans_le hlog
  rw [← signedError_filter_active]
  apply hF j hj order pair S (fun q => (ρ q : ℂ)) hS hρ
  intro xi hxi
  rw [signedError_filter_active]
  obtain ⟨pos, hpos⟩ := hpos
  let seed : MediumAtom :=
    ⟨1, 1, 1, 1, 1, N, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  obtain ⟨s, hsn, hsj, hso, hsp, hsxi, _, _, _, _⟩ :=
    hRows j order pair witness hbank hocc pos hpos xi hxi seed
  have hsN : 2 ≤ s.N := hsn.symm ▸ hN
  rw [← hsn] at hWin hCaps
  have hMed := (firstMedium_some s.first).choose_spec.1
  have hLocal := hWin s.j s.order s.pair s.witness s.occupied s.i s.owner s.ps
    s.owns s.owner_owns hMed s.xi s.retained
  dsimp only at hLocal
  rw [s.dyadic] at hLocal
  have hBound := hmode s (hsn.symm ▸ hNv) hLocal.1
    (hCaps s.j s.order s.pair s.witness s.occupied) hm hr key hcell
  have hslog : 1 ≤ Real.log s.N := by rw [hsn]; exact hlog
  have hScalar := modeScalar_norm_le_log_sq s hsN hslog
  dsimp only at hBound
  rw [hsn, hsj, hso, hsp, hsxi, Real.rpow_natCast] at hBound
  rw [hsn] at hScalar
  calc
    _ ≤ ‖s.modeScalar‖ * (D * (N : ℝ) / Real.log N ^ (P + 2)) := hBound
    _ ≤ (36 * Real.log N ^ 2) * (D * (N : ℝ) / Real.log N ^ (P + 2)) :=
      mul_le_mul_of_nonneg_right hScalar (by positivity)
    _ = _ := by rw [pow_add]; field_simp



set_option maxHeartbeats 1000000 in
/-- One projected original paired-prime chart order on a certified
marked cell. The Medium and no-Medium blocks use the same physical modulus image,
signed coefficient and primitive mean, with all twelve bank logarithms
paid before the final chart estimate. -/
private theorem eventually_paired_projected_order
    (P n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {b trim width kap alpha a : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta / 200)
    (htrim : 0 < trim + width) (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * zeta n eta < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) (((sigma n eta / 280) / 8) / (44 * (kap + 120))))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m0 : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3), ∀ {m r : ℕ},
      m0 ≤ m → r ≤ R → ∀ {M : Set (ℝ × ℝ)} (key : Key n m r),
      WholeCell eta (nu * eps ^ 2) M key.1 key.2.1 key.2.2 →
      let ω := nu * eps ^ 2
      let βLevel := nu * eps
      let Q := wholeCellModuli N eta ω key.1 key.2.1 key.2.2
      let ρ := jointPresievedSigma n N eta ((N : ℝ) ^ ω) ((N : ℝ) ^ βLevel) (nativeMask M N)
      ‖finiteProductSignedError (physicalCarrier width N) Q N (fun q => (ρ q : ℂ))
        (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
          (projectedChartWeight K b trim width N j) order)‖ ≤ C * N / Real.log N ^ P := by
  by_cases hOwner : ∃ c, c ∈ U1011OriginalSixteenCommonSmallParameters.selectedCells n
  swap
  · refine ⟨0, le_rfl, 0, Eventually.of_forall ?_⟩
    intro N j order m r hm hr M key hcell
    exact (hOwner ⟨key.1,
      (U1011OriginalSixteenCommonSmallParameters.mem_selectedCells key.1).mpr hcell.tag⟩).elim
  obtain ⟨c, hc⟩ := hOwner
  have hpower : 30 * zeta n eta < 1 / 20 := by
    let δ := U1011OriginalSixteenNearCapCommonSmallParameters.cellDelta n eta c
    have hδ : δ ≤ 3/4096 := NearCapRationalParameters.delta_le_cap _ _ _
    have hκ := U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_cell eta c hc
    have hδ' : (δ : ℝ) ≤ 3 / 4096 := by
      have h := (Rat.cast_le (K := ℝ)).2 hδ
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h
    have hκ' : (U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax n eta : ℝ)
        ≤ (δ : ℝ) / 64 := by exact_mod_cast hκ
    dsimp only [zeta]
    linarith only [hδ', hκ']
  have hz := (analytic_choice_bounds n eta heta).1
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  obtain ⟨E, hE, m0, hMedium⟩ := eventually_paired_medium_fourier
    (P + 12) n R K hK eta heta hnu heps he hb hwidth hkap hsmall htrim hreserve
    hshort hgapExponent hgap J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨G, hG, hFromModes⟩ := eventually_paired_block_of_retained_modes (P + 12) K b trim width hwidth
    (θ := 3 / 5) (D := 1) (by norm_num) (by norm_num) (by norm_num)
  have hNoMedium := eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
    K (P + 12) hb hwidth hz hshort hgapExponent hgap hpower
  refine ⟨(1 / Real.log 2 + 2) ^ 12 * (E + G), by positivity, m0, ?_⟩
  filter_upwards [hMedium, hFromModes, hNoMedium,
    eventually_active_chart_logScale_ge_two hb ha hwidth hgapA,
    eventually_one_le_nat_log, eventually_ge_atTop (2 : ℕ)]
    with N hMed hF hLong hPlateau hlog hN
  intro j order m r hm hr M key hcell ω βLevel Q ρ
  apply projected_order_of_paired_blocks P _ _ _ _ _ _ _ _ _ _
    (add_nonneg hE hG) hlog
  intro pair hbank
  by_cases hOcc : ∃ witness, blockPairWeight K b trim width N j order pair witness ≠ 0
  · obtain ⟨witness, hw⟩ := hOcc
    have hChart : chartWeight b trim width N j witness ≠ 0 := by
      intro hz
      apply hw
      simp only [blockPairWeight, hz, Complex.ofReal_zero, zero_mul]
    have hj := (hPlateau j witness hChart).2
    cases hf : firstMedium (originalLower (completeChartScale j) (zeta n eta))
      (originalUpper (completeChartScale j) (zeta n eta)) (pair.1 ++ pair.2) with
    | some pos =>
        exact (hMed j hj order pair witness hbank hw ⟨pos, hf⟩ hm hr key hcell).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG) (Nat.cast_nonneg _)) (by positivity))
    | none =>
        let S := Q.filter fun q => ρ q ≠ 0
        have hdata (q : ℕ) (hq : q ∈ S) :=
          actual_joint_arithmetic_support (by omega : 1 < N) heta hnu heps he
            (nativeMask M N) (mem_filter.mp hq).2
        have hS : S ⊆ Ioc 0 ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊ := by
          intro q hq
          have hcap : (N : ℝ) ^ (153 / 256 : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
          exact mem_Ioc.mpr ⟨(hdata q hq).1, Nat.le_floor ((hdata q hq).2.2.2.2.le.trans hcap)⟩
        have hρ (q : ℕ) (hq : q ∈ S) : ‖(ρ q : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (hdata q hq).2.2.2.1
        have hLocal := hF j hj order pair S (fun q => (ρ q : ℂ)) hS hρ (by
          intro xi hxi
          simpa only [one_mul] using hLong S (fun q => (ρ q : ℂ)) hS
            (fun q hq => (hdata q hq).2.2.1.symm) hρ j order pair hbank ⟨witness, hw⟩ hf xi hxi)
        rw [signedError_filter_active] at hLocal
        exact hLocal.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE) (Nat.cast_nonneg _)) (by positivity))
  · rw [blockPairMass_eq_zero_of_unoccupied K b trim width N j order pair hOcc]
    simp only [finiteProductSignedError, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, norm_zero]
    positivity



private theorem eventually_paired_smooth_of_projected_orders
    (P kStar : ℕ) {b kappa width a K theta C : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    (hK : 0 < K) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1) (hC : 0 ≤ C)
    :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℝ),
      (∀ q ∈ Q, rho q ≠ 0 → 0 < q ∧ (q : ℝ) ≤ K * (N : ℝ) ^ theta) →
      (∀ q ∈ Q, rho q ≠ 0 → |rho q| ≤ 1) →
      (let X : ℝ := Real.exp width * (N : ℝ)
       let B := Finset.Icc 1 (Nat.ceil X)
       ∀ j ∈ originalChartBank 2 X, ∀ order : Fin 2 → Fin 3,
         ‖finiteProductSignedError B Q N (fun q => (rho q : ℂ))
             (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
               (projectedChartWeight kStar b kappa width N j) order)‖ ≤
           C * (N : ℝ) / Real.log (N : ℝ) ^ (P + 2)) →
      |primeProductSignedError 2 N N Q rho
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width)| ≤
          C' * (N : ℝ) / Real.log (N : ℝ) ^ P := by
  let M : ℝ := (2 / Real.log 2 + 2) ^ (2 : ℕ)
  have hM : 0 < M := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [M]
    positivity
  have hC' : 0 < 9 * C + 1 := by linarith
  refine ⟨M * (9 * C + 1), mul_pos hM hC', ?_⟩
  have hIdentity := eventually_primeProductSignedError_eq_projected_heathBrown_charts_for_moduli
    kStar hb ha hwidth hgap
  have hProper := eventually_projectedChart_properPower_logAccuracy_for_moduli kStar
    hb ha hwidth hgap hK htheta0 htheta1 (((P + 2 : ℕ) : ℝ)) 1 zero_lt_one
  have hScale : ∀ᶠ N : ℕ in atTop, Real.exp width + 1 ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp width + 1))
  filter_upwards [hIdentity, hProper, hScale, eventually_one_le_nat_log,
    eventually_ge_atTop (1 : ℕ)] with N hIdentityN hProperN hScaleN hLogN hN
  intro Q rho hActive hRho hCellsN
  let X : ℝ := Real.exp width * (N : ℝ)
  let B := Finset.Icc 1 (Nat.ceil X)
  let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width
  let J := originalChartBank 2 X
  let L := Real.log (N : ℝ)
  let cell (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) : ℂ :=
    finiteProductSignedError B Q N (fun q => (rho q : ℂ))
      (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
        (projectedChartWeight kStar b kappa width N j) order)
  let residual (j : Fin 2 → ℕ) :=
    finiteProductSignedError B Q N (fun q => (rho q : ℂ))
      (labelledProperPowerResidual 2 N (projectedChartWeight kStar b kappa width N j))
  have hLogPos : 0 < L := zero_lt_one.trans_le hLogN
  have hOrdersCard : Fintype.card (Fin 2 → Fin 3) = 9 := by norm_num [Fintype.card_fun]
  have hChart (j : Fin 2 → ℕ) (hj : j ∈ J) :
      ‖(∑ order : Fin 2 → Fin 3, cell j order) - residual j‖ ≤
        (9 * C + 1) * (N : ℝ) / L ^ (P + 2) := by
    have hOrders : ‖∑ order : Fin 2 → Fin 3, cell j order‖ ≤
        9 * (C * (N : ℝ) / L ^ (P + 2)) := by
      calc
        _ ≤ ∑ order : Fin 2 → Fin 3, ‖cell j order‖ := norm_sum_le _ _
        _ ≤ ∑ _order : Fin 2 → Fin 3, C * (N : ℝ) / L ^ (P + 2) :=
          Finset.sum_le_sum fun order _ => hCellsN j hj order
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, hOrdersCard, nsmul_eq_mul, Nat.cast_ofNat]
    have hRest : ‖residual j‖ ≤ (N : ℝ) / L ^ (P + 2) := by
      simpa only [L, one_mul, Real.rpow_natCast] using hProperN Q rho hActive hRho j
    calc
      _ ≤ ‖∑ order : Fin 2 → Fin 3, cell j order‖ + ‖residual j‖ := norm_sub_le _ _
      _ ≤ 9 * (C * (N : ℝ) / L ^ (P + 2)) + (N : ℝ) / L ^ (P + 2) :=
        add_le_add hOrders hRest
      _ = _ := by ring
  have hCard : (J.card : ℝ) ≤ M * L ^ (2 : ℕ) :=
    originalChartBank_card_le_log 2 (Real.exp_pos width) hN hScaleN hLogN
  have hEq := hIdentityN Q rho
  change (primeProductSignedError 2 N N Q rho V : ℂ) =
    (∑ j ∈ J, ∑ order : Fin 2 → Fin 3, cell j order) - ∑ j ∈ J, residual j at hEq
  change |primeProductSignedError 2 N N Q rho V| ≤ M * (9 * C + 1) * (N : ℝ) / L ^ P
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hEq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ J, ‖(∑ order : Fin 2 → Fin 3, cell j order) - residual j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, (9 * C + 1) * (N : ℝ) / L ^ (P + 2) := Finset.sum_le_sum hChart
    _ = (J.card : ℝ) * ((9 * C + 1) * (N : ℝ) / L ^ (P + 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M * L ^ (2 : ℕ)) * ((9 * C + 1) * (N : ℝ) / L ^ (P + 2)) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [pow_add]; field_simp [hLogPos.ne']



/-- Sum the nine projected Heath–Brown orders and subtract the actual
proper powers over the original dyadic bank. The same marked moduli and
signed coefficient occur in the physical prime count and the coprime mean. -/
theorem eventually_whole_cell_paired_smooth_signedPP
    (P n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {b trim width kap alpha a : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta / 200)
    (htrim : 0 < trim + width) (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * zeta n eta < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) (((sigma n eta / 280) / 8) / (44 * (kap + 120))))) :
    ∃ C : ℝ, 0 < C ∧ ∃ m0 : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {m r : ℕ},
      m0 ≤ m → r ≤ R → ∀ {M : Set (ℝ × ℝ)} (key : Key n m r),
      WholeCell eta (nu * eps ^ 2) M key.1 key.2.1 key.2.2 →
      let ω := nu * eps ^ 2
      let βLevel := nu * eps
      let Q := wholeCellModuli N eta ω key.1 key.2.1 key.2.2
      let ρ := jointPresievedSigma n N eta ((N : ℝ) ^ ω) ((N : ℝ) ^ βLevel) (nativeMask M N)
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
          C * N / Real.log N ^ P := by
  have hz := (analytic_choice_bounds n eta heta).1
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  obtain ⟨C, hC, m0, hOrders⟩ := eventually_paired_projected_order
    (P + 2) n R K hK eta heta hnu heps he hb hwidth hkap hsmall htrim hreserve
    hshort hgapExponent hgap J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨C', hC', hReturn⟩ :=
    eventually_paired_smooth_of_projected_orders
      P K hb ha hwidth hgapA (K := 1) (theta := 153 / 256)
      zero_lt_one (by norm_num) (by norm_num) hC
  refine ⟨C', hC', m0, ?_⟩
  filter_upwards [hReturn, hOrders, eventually_gt_atTop (1 : ℕ)] with N hReturnN hOrdersN hN
  intro m r hm hr M key hcell ω βLevel Q ρ
  have hq (q : ℕ) (hActive : ρ q ≠ 0) :=
    actual_joint_arithmetic_support hN heta hnu heps he (nativeMask M N) hActive
  exact hReturnN Q ρ
    (fun q _ hActive => ⟨(hq q hActive).1, by simpa only [one_mul] using (hq q hActive).2.2.2.2.le⟩)
    (fun q _ hActive => (hq q hActive).2.2.2.1)
    (fun j _ order => hOrdersN j order hm hr key hcell)


end
end ImbalancedChen.P5Z.ActualComputedWLocalScale
