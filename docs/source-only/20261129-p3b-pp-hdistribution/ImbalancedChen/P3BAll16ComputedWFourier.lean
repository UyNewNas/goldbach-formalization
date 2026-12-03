import ImbalancedChen.P3BAll16ComputedWModeSum
import ImbalancedChen.P3BActualFourierLowModeReduction
import ImbalancedChen.P3BActualBlockFibreDivisorMass
import ImbalancedChen.P5OriginalJointPresievedArithmeticSupport
import ImbalancedChen.P3BActualNoMediumRetainedModes
import ImbalancedChen.P3BActualRetainedModeChartBudget
import Batteries.Tactic.OpenPrivate

/-! Fourier return for a certified W cell and an occupied paired HB
block in the original Medium window of `coef:prime-product-insertion`. -/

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

private theorem lower_le_of_mem_bank {N : ℕ} (hN : 2 ≤ N) {b : Block}
    (hb : b ∈ bank N) : lower b ≤ N := by
  cases b with
  | unit => simpa only [lower] using (show 1 ≤ N by omega)
  | dyadic k =>
      have hk : k ≤ Nat.log2 (N - 1) := by
        rcases mem_insert.mp hb with h | h
        · cases h
        · obtain ⟨j, hj, hjk⟩ := mem_image.mp h
          have hn := mem_range.mp hj
          rw [← Block.dyadic.inj hjk]
          omega
      change 2 ^ k ≤ N
      exact (Nat.pow_le_pow_right (by decide) hk).trans
        ((Nat.log2_self_le (show N - 1 ≠ 0 by omega)).trans (Nat.sub_le _ _))

private theorem occurrenceScalarProduct_le_log
    {N : ℕ} (hN : 2 ≤ N) (hlog : 1 ≤ Real.log N)
    (rs : List Role) (bs : List Block) (hb : ∀ d ∈ bs, d ∈ bank N) :
    occurrenceScalarProduct rs bs ≤
      (2 * Real.log N) ^ rs.count .logarithm := by
  have hbase : 1 ≤ 2 * Real.log N := by linarith
  have hone (d : Block) (hd : d ∈ bank N) (r : Role) :
      occurrenceScalar r d ≤ (2 * Real.log N) ^ ([r] : List Role).count .logarithm := by
    cases d with
    | unit =>
        cases r <;> simp [occurrenceScalar, hbase]
    | dyadic k =>
        cases r with
        | mobius => simp [occurrenceScalar, roleScalar]
        | one => simp [occurrenceScalar, roleScalar]
        | logarithm =>
            have hlow : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast lower_le_of_mem_bank hN hd
            have hp : (0 : ℝ) < 2 * ((2 ^ k : ℕ) : ℝ) := by positivity
            have hlog₂ : Real.log 2 ≤ 1 := by
              linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            simp only [occurrenceScalar, roleScalar, List.count_cons_self, List.count_nil, zero_add, pow_one]
            calc
              _ ≤ Real.log (2 * (N : ℝ)) :=
                Real.log_le_log hp (mul_le_mul_of_nonneg_left hlow (by norm_num))
              _ ≤ _ := by
                rw [Real.log_mul (by norm_num) (by exact_mod_cast (show N ≠ 0 by omega))]
                linarith
  induction rs generalizing bs with
  | nil => simp [occurrenceScalarProduct]
  | cons r rs ih =>
      cases bs with
      | nil =>
          simp only [occurrenceScalarProduct, List.zipWith_nil_right, List.prod_nil]
          exact one_le_pow₀ hbase
      | cons d ds =>
          have hd := hone d (hb d (List.mem_cons_self)) r
          have ht := ih ds (fun d hd => hb d (List.mem_cons_of_mem _ hd))
          simp only [occurrenceScalarProduct, List.zipWith_cons_cons, List.prod_cons]
          change occurrenceScalar r d * occurrenceScalarProduct rs ds ≤ _
          rw [← List.singleton_append, List.count_append, pow_add]
          exact mul_le_mul hd ht (occurrenceScalarProduct_pos _ _).le (by positivity)

/-- The original restoring scalar pays at most one logarithm per HB row.
The two order constants have absolute value at most three. -/
theorem modeScalar_norm_le_log_sq {K : ℕ} {b trim width v : ℝ}
    (s : Row K b trim width v) (hN : 2 ≤ s.N) (hlog : 1 ≤ Real.log s.N) :
    ‖s.modeScalar‖ ≤ 36 * (Real.log s.N) ^ 2 := by
  have hphase : ‖centerPhase s.j s.xi‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  obtain ⟨_, h₀⟩ := blockWords_spec s.N _ _ (mem_product.mp s.bank).1
  obtain ⟨_, h₁⟩ := blockWords_spec s.N _ _ (mem_product.mp s.bank).2
  have hprod (j : ℕ) (bs : List Block) (hb : ∀ d ∈ bs, d ∈ bank s.N) :
      ‖(occurrenceScalarProduct (roles j) bs : ℂ)‖ ≤ 2 * Real.log s.N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (occurrenceScalarProduct_pos _ _)]
    simpa [roles, List.count_append, List.count_replicate] using
      occurrenceScalarProduct_le_log hN hlog (roles j) bs hb
  rw [Row.modeScalar]
  simp only [norm_mul, hphase, one_mul]
  calc
    _ ≤ (3 * 3) * ((2 * Real.log s.N) * (2 * Real.log s.N)) :=
      mul_le_mul
        (mul_le_mul (orderScalar_norm_le _) (orderScalar_norm_le _) (norm_nonneg _) (by norm_num))
        (mul_le_mul (hprod _ _ h₀) (hprod _ _ h₁) (norm_nonneg _) (by positivity))
        (by positivity) (by norm_num)
    _ = _ := by ring

private theorem signedError_filter_active (T Q : Finset ℕ) (N : ℕ) (ρ : ℕ → ℝ)
    (mass : ℕ → ℂ) :
    finiteProductSignedError T (Q.filter fun q => ρ q ≠ 0) N (fun q => (ρ q : ℂ)) mass =
      finiteProductSignedError T Q N (fun q => (ρ q : ℂ)) mass := by
  classical
  unfold finiteProductSignedError
  apply sum_subset (filter_subset _ _)
  intro q hq hnot
  have hz : ρ q = 0 := by
    by_contra hn
    exact hnot (mem_filter.mpr ⟨hq, hn⟩)
  simp only [hz, Complex.ofReal_zero, zero_mul]

/-- The original Fourier block on the same W-cell moduli has the signed
logarithmic bound at the manuscript's Fourier-return order. The actual
F040 row and its coordinate caps are derived from occupation. -/
theorem eventually_whole_cell_medium_fourier_logAccuracy
    (n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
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
      nu * eps ^ 2 ≤ cellZeta n eta key.1 →
      U1011OriginalSixteenStaticNativeCompiler.boxPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n key.1) = wPolicy →
      nu * eps ≤ (delta wPolicy (U1011OriginalFifteenNativeGridCells.gridBox n key.1) eta : ℝ) / 4 →
      let ω := nu * eps ^ 2
      let βLevel := nu * eps
      let Q := wholeCellModuli N eta ω key.1 key.2.1 key.2.2
      let ρ := jointPresievedSigma n N eta ((N : ℝ) ^ ω) ((N : ℝ) ^ βLevel) (nativeMask M N)
      ‖finiteProductSignedError (physicalCarrier width N) Q N (fun q => (ρ q : ℂ))
        (blockPairMass K b trim width N j order pair)‖ ≤ E * N / Real.log N ^ 17 := by
  obtain ⟨D, hD, Nv, m0, hmode⟩ := exists_whole_cell_medium_mode_log_saving
    n R K hK eta heta hnu heps he (b := b) hwidth hkap hsmall htrim hreserve
    J₀ hJ t khol RM RH lambda RE hClassical 19 (by norm_num)
  obtain ⟨E, hE, hFourier⟩ := eventually_signedBlock_of_retained_modes K b trim width hwidth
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
  intro j hj order pair witness hbank hocc hpos m r hm hr M key hcell hω hW hβ ω βLevel Q ρ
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
    (hCaps s.j s.order s.pair s.witness s.occupied) hm hr key hcell hω hW hβ
  have hslog : 1 ≤ Real.log s.N := by rw [hsn]; exact hlog
  have hScalar := modeScalar_norm_le_log_sq s hsN hslog
  dsimp only at hBound
  rw [hsn, hsj, hso, hsp, hsxi, Real.rpow_ofNat] at hBound
  rw [hsn] at hScalar
  calc
    _ ≤ ‖s.modeScalar‖ * (D * (N : ℝ) / Real.log N ^ 19) := hBound
    _ ≤ (36 * Real.log N ^ 2) * (D * (N : ℝ) / Real.log N ^ 19) :=
      mul_le_mul_of_nonneg_right hScalar (by positivity)
    _ = _ := by field_simp

private theorem W_owner_zeta_cap (n : ℕ) (eta : ℚ) (heta : 0 < eta)
    (c : CoarseGrid n)
    (htag : U1011OriginalSixteenStaticCellWinner.chosenTag
      (U1011OriginalFifteenNativeGridCells.gridBox n c) ≠ 0)
    (hW : U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c) = wPolicy) :
    30 * zeta n eta < 1 / 20 := by
  let B := U1011OriginalFifteenNativeGridCells.gridBox n c
  have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n c
  have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n c 3
  have hcert := (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate B htag).2
  rw [hW] at hcert
  let hi : ImbalancedChen.P5Z.U11Integral.LogFour := fun i => (B.hi i : ℝ)
  have hhi : hi ∈ B.region := ⟨fun i => (Rat.cast_le (K := ℝ)).2 (hv i), fun _ => le_rfl⟩
  have hδ := (whole_box_nearcap_margins wPolicy B eta hv hw hcert heta hi hhi).2.1
  have hc := U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_cell eta c
    ((U1011OriginalSixteenCommonSmallParameters.mem_selectedCells c).mpr htag)
  simp only [U1011OriginalSixteenNearCapCommonSmallParameters.cellDelta, hW] at hc
  have hk : (U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax n eta : ℝ) ≤
      (delta wPolicy B eta : ℝ) / 64 := by
    simpa using (Rat.cast_le (K := ℝ)).2 hc
  dsimp only [zeta]
  linarith only [hδ, hk]

set_option maxHeartbeats 1000000 in
/-- One projected original paired-prime chart order on a certified W
cell. The Medium and no-Medium blocks use the same physical modulus image,
signed coefficient and primitive mean, with all twelve bank logarithms
paid before the final chart estimate. -/
theorem eventually_whole_cell_W_projected_order_logFifth
    (n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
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
      nu * eps ^ 2 ≤ cellZeta n eta key.1 →
      U1011OriginalSixteenStaticNativeCompiler.boxPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n key.1) = wPolicy →
      nu * eps ≤ (delta wPolicy (U1011OriginalFifteenNativeGridCells.gridBox n key.1) eta : ℝ) / 4 →
      let ω := nu * eps ^ 2
      let βLevel := nu * eps
      let Q := wholeCellModuli N eta ω key.1 key.2.1 key.2.2
      let ρ := jointPresievedSigma n N eta ((N : ℝ) ^ ω) ((N : ℝ) ^ βLevel) (nativeMask M N)
      ‖finiteProductSignedError (physicalCarrier width N) Q N (fun q => (ρ q : ℂ))
        (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
          (projectedChartWeight K b trim width N j) order)‖ ≤ C * N / Real.log N ^ 5 := by
  by_cases hOwner : ∃ c : CoarseGrid n,
      U1011OriginalSixteenStaticCellWinner.chosenTag
        (U1011OriginalFifteenNativeGridCells.gridBox n c) ≠ 0 ∧
      U1011OriginalSixteenStaticNativeCompiler.boxPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n c) = wPolicy
  swap
  · refine ⟨0, le_rfl, 0, Eventually.of_forall ?_⟩
    intro N j order m r hm hr M key hcell hω hW hβ
    exact (hOwner ⟨key.1, hcell.tag, hW⟩).elim
  obtain ⟨c, htag, hWc⟩ := hOwner
  have hpower := W_owner_zeta_cap n eta heta c htag hWc
  have hz := (analytic_choice_bounds n eta heta).1
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  obtain ⟨E, hE, m0, hMedium⟩ := eventually_whole_cell_medium_fourier_logAccuracy
    n R K hK eta heta hnu heps he hb hwidth hkap hsmall htrim hreserve
    hshort hgapExponent hgap J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨G, hG, hFromModes⟩ := eventually_signedBlock_of_retained_modes K b trim width hwidth
    (θ := 3 / 5) (D := 1) (by norm_num) (by norm_num) (by norm_num)
  have hNoMedium := eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
    K 17 hb hwidth hz hshort hgapExponent hgap hpower
  refine ⟨(1 / Real.log 2 + 2) ^ 12 * (E + G), by positivity, m0, ?_⟩
  filter_upwards [hMedium, hFromModes, hNoMedium,
    eventually_active_chart_logScale_ge_two hb ha hwidth hgapA,
    eventually_one_le_nat_log, eventually_ge_atTop (2 : ℕ)]
    with N hMed hF hLong hPlateau hlog hN
  intro j order m r hm hr M key hcell hω hW hβ ω βLevel Q ρ
  apply projectedChartSignedError_le_logFifth_of_blocks _ _ _ _ _ _ _ _ _ _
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
        exact (hMed j hj order pair witness hbank hw ⟨pos, hf⟩ hm hr key hcell hω hW hβ).trans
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


end
end ImbalancedChen.P5Z.ActualComputedWLocalScale
