import ImbalancedChen.P3BActualCompactWordAssembly
import ImbalancedChen.P3BActualCompactPaidModuli

/-! The frozen compact upper signed PP coefficient. Its physical carrier
is split by the unique original rough factor before any discrepancy is estimated. -/
namespace ImbalancedChen.P5Z.ActualCompactSmoothPP

noncomputable section
open Classical Filter Finset
open scoped BigOperators Topology
open Part3 P4B P3BActualAttachedCoarseCap
open P3BActualMediumFamily P3BActualSmoothFourierInsertion P3BActualSmoothNoMediumGeometry
open P3BActualSmoothCarrierWidening P3BActualSmoothBlockOrders P3BActualMediumSlot
open P3BActualNoMediumRetainedModes HBRightClosedDyadicRoles
open ActualCompactWordAssembly ActualCompactRankTwo ActualComputedWLocalScale
open ActualHBMediumBranchPartition
open ImbalancedChen.Part3.M001.F041Drappeau20261203 MeasureTheory
open private roughSupportTwo from ImbalancedChen.P3BActualCompactRankTwo
open private signedError_filter_active from ImbalancedChen.P3BAll16ComputedWFourier
open private blockPairMass_eq_zero_of_unoccupied from ImbalancedChen.P3BActualRetainedModeChartBudget
open private eventually_paired_block_of_retained_modes projected_order_of_paired_blocks
  eventually_paired_smooth_of_projected_orders from ImbalancedChen.P3BAll16ActualPairedSmoothPP
open P3BActualSmoothChartPartition P3BActualSmoothProjectedCharts P3BActualSmoothReciprocalLogJets

private theorem highRankModuli_subset (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) :
    highRankModuli e h epsilon m N cap ⊆
      attachedUpperModuli 1 thirdPrefixRho epsilon
        (fun T => actualExtendedThirdCompactUpperPolicy e h m T false) cap N := by
  simpa only [attachedUpperModuli, actualSmallRoughModuli, one_mul, highRankModuli]
    using smallRoughModuli_subset_of_rough_subset
      (actualSmallRosserSupport N (cap N) ((N : ℝ)^(epsilon^2))) (filter_subset _ _)

private theorem highRank_disjoint_rankTwo (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) :
    Disjoint (highRankModuli e h epsilon m N cap) (rankTwoModuli e h epsilon m N cap) := by
  let w := (N : ℝ)^epsilon^2
  let z := (N : ℝ)^thirdPrefixRho
  let retain := actualExtendedThirdCompactUpperPolicy e h m N false
  let S := actualSmallRosserSupport N (cap N) w
  let R := fixedRoughSupport retain N (cap N) w z
  apply disjoint_left.mpr
  intro q hq hr
  change q ∈ smallRoughModuli S (R.filter fun d => 3 ≤ d.primeFactorsList.length) at hq
  change q ∈ smallRoughModuli S (R.filter fun d => d.primeFactorsList.length = 2) at hr
  obtain ⟨⟨a,b⟩,hab,hq⟩ := mem_image.mp hq
  obtain ⟨⟨c,d⟩,hcd,hr⟩ := mem_image.mp hr
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  obtain ⟨hb,hr₁⟩ := mem_filter.mp hb
  obtain ⟨hd,hr₂⟩ := mem_filter.mp hd
  have hS (a : ℕ) (ha : a ∈ S) := actualSmallRosserSupport_smallPrimeSupportedAt N (cap N) w ha
  have hR (a : ℕ) (ha : a ∈ R) := fixedRoughSupport_roughPrimeSupportedAt retain N (cap N) w z ha
  have heq : (a,b) = (c,d) := smallRough_factorization_unique (hS a ha) (hR b hb)
    (hS c hc) (hR d hd) (hq.trans hr.symm)
  have hbd := congrArg Prod.snd heq
  change b = d at hbd
  rw [hbd,hr₂] at hr₁
  omega

private def lowOnly (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  activeModuli e h epsilon m N cap \
    (highRankModuli e h epsilon m N cap ∪ rankTwoModuli e h epsilon m N cap)

private theorem lowOnly_subset_short {e h epsilon : ℝ} {m N : ℕ} (cap : ℕ → ℕ)
    (hN : 2 ≤ N) (he : e ≤ 1/384) (hε : epsilon ≤ e) :
    lowOnly e h epsilon m N cap ⊆ compactShortModuli e h epsilon m N cap := by
  intro q hq
  obtain ⟨hA,hnot⟩ := mem_sdiff.mp hq
  by_contra hshort
  have hrest : q ∈ activeModuli e h epsilon m N cap \ shortOrRankTwoModuli e h epsilon m N cap :=
    mem_sdiff.mpr ⟨hA, fun hm => (mem_union.mp hm).elim hshort
      (fun hr => hnot (mem_union_right _ (mem_inter.mp hr).1))⟩
  obtain ⟨_,a,ha,b,hb,hab,_,_,hr⟩ := compact_unpaid_modulus_factors cap hN he hε hrest
  exact hnot (mem_union_left _ (mem_image.mpr
    ⟨(a,b),mem_product.mpr ⟨ha,mem_filter.mpr ⟨hb,hr⟩⟩,hab.symm⟩))

private theorem compact_active_error_split (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ)
    (B : Finset ℕ) (mass : ℕ → ℂ) :
    let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
      (fun M => actualExtendedThirdCompactUpperPolicy e h m M false) cap N
    let E := fun Q => finiteProductSignedError B Q N (fun q => (ρ q : ℂ)) mass
    E (activeModuli e h epsilon m N cap) =
      E (highRankModuli e h epsilon m N cap) +
        E (rankTwoModuli e h epsilon m N cap) + E (lowOnly e h epsilon m N cap) := by
  intro ρ E
  let A := activeModuli e h epsilon m N cap
  let H := highRankModuli e h epsilon m N cap
  let T := rankTwoModuli e h epsilon m N cap
  let P := H.filter fun q => ρ q ≠ 0
  let Q := T.filter fun q => ρ q ≠ 0
  let L := lowOnly e h epsilon m N cap
  have hP : P ⊆ A := fun q hq => mem_filter.mpr
    ⟨highRankModuli_subset e h epsilon m N cap (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have hQ : Q ⊆ A := fun q hq => mem_filter.mpr
    ⟨rankTwoModuli_subset e h epsilon m N cap (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have hL : L ⊆ A := sdiff_subset
  have hCov : (P ∪ Q) ∪ L = A := by
    refine Subset.antisymm (union_subset (union_subset hP hQ) hL) ?_
    intro q hq
    by_cases hr : q ∈ H ∪ T
    · apply mem_union_left
      rcases mem_union.mp hr with hp | ht
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,(mem_filter.mp hq).2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht,(mem_filter.mp hq).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hq,hr⟩)
  have hd₁ : Disjoint P Q :=
    (highRank_disjoint_rankTwo e h epsilon m N cap).mono (filter_subset _ _) (filter_subset _ _)
  have hd₂ : Disjoint (P ∪ Q) L := by
    apply disjoint_left.mpr
    intro q hq hl
    exact (mem_sdiff.mp hl).2 (mem_union.mp hq |>.elim
      (fun hp => mem_union_left _ (mem_filter.mp hp).1)
      (fun ht => mem_union_right _ (mem_filter.mp ht).1))
  change E A = E H + E T + E L
  calc
    _ = E ((P ∪ Q) ∪ L) := congrArg E hCov.symm
    _ = E P + E Q + E L := by
      unfold E finiteProductSignedError
      rw [sum_union hd₂,sum_union hd₁]
    _ = _ := by rw [show E P = E H from signedError_filter_active _ _ _ _ _,
      show E Q = E T from signedError_filter_active _ _ _ _ _]
set_option maxHeartbeats 1600000 in
private theorem eventually_compact_occupied_retained_modes
    (P K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    {e h epsilon : ℝ} (he₀ : 0 < e) (he : e ≤ 1/384)
    (hε : 0 < epsilon) (hepsilon : epsilon ≤ e/128) (hv' : v ≤ e/128)
    {m : ℕ} (hm : actualExtendedThirdDyadicStep m ≤ e/32)
    (halign : h + actualExtendedThirdDyadicStep m ≤ epsilon^2)
    (cap : ℕ → ℕ) (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := activeModuli e h epsilon m N cap
      let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h m M false) cap N
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block),
        pair ∈ blockPairBank N order →
        (∃ t : Fin 2 → Fin (N + 1), blockPairWeight K b trim width N j order pair t ≠ 0) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (ρ q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D * N / Real.log N ^ P := by
  have hvmax : v ≤ 1/1000 := by linarith
  have hεe : epsilon ≤ e := by linarith
  have hscaleGap : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  let Q₀ (N : ℕ) := if 2 ≤ N then lowOnly e h epsilon m N cap else ∅
  have hQ₀ (N : ℕ) : Q₀ N ⊆ compactShortModuli e h epsilon m N cap := by
    by_cases hN : 2 ≤ N
    · simpa only [Q₀,if_pos hN] using lowOnly_subset_short cap hN he hεe
    · simp [Q₀,hN]
  obtain ⟨D₀,hD₀,hLow⟩ := eventually_compact_short_subset_occupied_retained_modes P K hK hv hvmax
    hb hwidth hkap hsmall hreserve hshort hgapExponent hgap he₀.le he hεe
    m cap Q₀ hQ₀ J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨D₂,hD₂,hTwo⟩ := eventually_compact_rankTwo_occupied_retained_modes P K hK hv hvmax
    hb hwidth hkap hsmall hreserve hshort hgapExponent hgap he₀.le he hε hεe
    m cap J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨D₃,hD₃,hHigh⟩ := eventually_signed_compact_high_rank_owner_saving K hK
    (b := b) hwidth hkap hsmall hscaleGap he₀ he hm hε hepsilon halign hv hv' cap
    J₀ hJ t khol RM RH lambda RE hClassical (P+2)
  refine ⟨36*13*D₃+D₂+D₀+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log,hLow,hTwo,hHigh,
    eventually_occupied_medium_mode_error_eq_atom_sum K hb hwidth hv hshort hgapExponent hgap,
    eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support K P hb hwidth hv
      hshort hgapExponent hgap (by linarith)] with N hN hlog hLow hTwo hHigh hRows hLong
  intro Q ρ j order pair hbank hocc xi hxi
  have hC : 1 ≤ 36*13*D₃+D₂+D₀+1 := by linarith
  have hE : 0 ≤ (N : ℝ)/Real.log N ^ P := by positivity
  cases hbranch : firstMedium (originalLower (completeChartScale j) v)
      (originalUpper (completeChartScale j) v) (pair.1 ++ pair.2) with
  | none =>
    have hArt q (hq : q ∈ Q) := activeModuli_geometry e h epsilon m N cap hN he₀.le he hεe hq
    have hQ : Q ⊆ Ioc 0 ⌊(N : ℝ)^(3/5 : ℝ)⌋₊ := by
      intro q hq
      exact mem_Ioc.mpr ⟨(hArt q hq).1, Nat.le_floor ((hArt q hq).2.2.2.2.trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
          (by norm_num [thirdPrefixTheta])))⟩
    have hRet := hLong Q (fun q => (ρ q : ℂ)) hQ
      (fun q hq => (hArt q hq).2.2.1.symm) (fun q hq => (hArt q hq).2.2.2.1)
      j order pair hbank hocc hbranch xi hxi
    apply hRet.trans
    simpa only [one_mul, ← mul_div_assoc] using mul_le_mul_of_nonneg_right hC hE
  | some pos =>
    obtain ⟨witness,hw⟩ := hocc
    let seed : MediumAtom :=
      ⟨1,1,1,1,1,N,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
    obtain ⟨s,hsn,hsj,hso,hsp,hsxi,_,_,hcard,heq⟩ :=
      hRows j order pair witness hbank hw pos hbranch xi hxi seed
    let E (T : Finset ℕ) :=
      finiteProductSignedError (widenedCarrier width N) T N (fun q => (ρ q : ℂ))
        (modeBlockMass K N j order pair xi)
    let T := highRankModuli e h epsilon m N cap
    let U := rankTwoModuli e h epsilon m N cap
    let L := lowOnly e h epsilon m N cap
    have hsum : ‖∑ owner ∈ s.ownerBank, ∑ q ∈ T, (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q‖ ≤
        13 * (D₃ * N / Real.log N ^ (P+2)) := by
      have h := (norm_sum_le _ _).trans (sum_le_sum fun owner ho => hHigh s hsn owner ho)
      calc
        _ ≤ (s.ownerBank.card : ℝ) * (D₃ * N / Real.log N ^ (P+2)) := by simpa using h
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hsc := modeScalar_norm_le_log_sq s (hsn.symm ▸ hN) (hsn.symm ▸ hlog)
    rw [hsn] at hsc
    have ht : ‖E T‖ ≤ 36*13*D₃*N / Real.log N ^ P := by
      change ‖finiteProductSignedError _ T _ _ _‖ ≤ _
      rw [heq T (fun q => (ρ q : ℂ)),norm_mul]
      calc
        _ ≤ (36 * Real.log N ^ 2) * (13 * (D₃ * N / Real.log N ^ (P+2))) :=
          mul_le_mul hsc hsum (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_add]; field_simp
    have hl : ‖E L‖ ≤ D₀*N / Real.log N ^ P := by
      simpa only [Q₀,if_pos hN] using hLow j order pair hbank ⟨witness,hw⟩ xi hxi
    have hu : ‖E U‖ ≤ D₂*N / Real.log N ^ P := hTwo j order pair hbank ⟨witness,hw⟩ xi hxi
    have hsplit : E Q = E T + E U + E L :=
      compact_active_error_split e h epsilon m N cap _ _
    change ‖E Q‖ ≤ _
    rw [hsplit]
    calc
      _ ≤ (‖E T‖ + ‖E U‖) + ‖E L‖ := (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 36*13*D₃*N / Real.log N ^ P + D₂*N / Real.log N ^ P + D₀*N / Real.log N ^ P :=
        add_le_add (add_le_add ht hu) hl
      _ = (36*13*D₃+D₂+D₀) * N / Real.log N ^ P := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Frozen `eq:current-PP` for the complete original compact upper
coefficient and the actual smooth paired physical source. -/
theorem eventually_signed_compact_upper_smoothPP
    (K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    {e h epsilon : ℝ} (he₀ : 0 < e) (he : e ≤ 1/384)
    (hε : 0 < epsilon) (hepsilon : epsilon ≤ e/128) (hv' : v ≤ e/128)
    {m : ℕ} (hm : actualExtendedThirdDyadicStep m ≤ e/32)
    (halign : h + actualExtendedThirdDyadicStep m ≤ epsilon^2)
    (cap : ℕ → ℕ) (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∀ A : ℝ, 0 < A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := attachedUpperModuli 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h m M false) cap N
      let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h m M false) cap N
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
        D * N / Real.log N ^ A := by
  intro A _hA
  let P := ⌈A⌉₊
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  obtain ⟨D, hD, hModes⟩ := eventually_compact_occupied_retained_modes (P + 14) K hK
    hv hb hwidth hkap hsmall hreserve hshort hgapExponent hgap he₀ he hε hepsilon hv' hm
    halign cap J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨E, hE, hFourier⟩ := eventually_paired_block_of_retained_modes
    (P + 14) K b trim width hwidth (θ := 3 / 5) (by norm_num) (by norm_num) hD.le
  have hC : 0 ≤ (1 / Real.log 2 + 2) ^ 12 * E := by positivity
  obtain ⟨C, hCpos, hReturn⟩ := eventually_paired_smooth_of_projected_orders P K
    hb ha hwidth hgapA (K := 1) (theta := 3 / 5) zero_lt_one (by norm_num) (by norm_num) hC
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hReturn, hModes, hFourier, eventually_one_le_nat_log, eventually_ge_atTop (2 : ℕ),
    eventually_active_chart_logScale_ge_two hb ha hwidth hgapA] with
    N hReturnN hModeN hFourierN hlog hN hPlateau
  intro Q ρ
  let S := activeModuli e h epsilon m N cap
  have hAct : S = Q.filter (fun q => ρ q ≠ 0) := rfl
  have hArt (q : ℕ) (hq : q ∈ S) :=
    activeModuli_geometry e h epsilon m N cap hN he₀.le he (by linarith : epsilon ≤ e) hq
  have hCap (q : ℕ) (hq : q ∈ S) : (q : ℝ) ≤ (N : ℝ)^(3/5 : ℝ) :=
    (hArt q hq).2.2.2.2.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [thirdPrefixTheta]))
  have hQ : S ⊆ Ioc 0 ⌊(N : ℝ)^(3/5 : ℝ)⌋₊ :=
    fun q hq => mem_Ioc.mpr ⟨(hArt q hq).1, Nat.le_floor (hCap q hq)⟩
  calc
    _ ≤ C * (N : ℝ) / Real.log N ^ P := by
      apply hReturnN Q ρ
      · intro q hq hne
        have hqS : q ∈ S := mem_filter.mpr ⟨hq,hne⟩
        exact ⟨(hArt q hqS).1, by simpa only [one_mul] using hCap q hqS⟩
      · intro q hq hne
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          (hArt q (mem_filter.mpr ⟨hq,hne⟩)).2.2.2.1
      · dsimp only
        intro j _ order
        apply projected_order_of_paired_blocks (P + 2) K b trim width N j order _ Q (fun q => (ρ q : ℂ)) hE hlog
        intro pair hpair
        by_cases hOcc : ∃ p, blockPairWeight K b trim width N j order pair p ≠ 0
        · obtain ⟨p, hp⟩ := hOcc
          have hchart : chartWeight b trim width N j p ≠ 0 := by
            intro hz
            apply hp
            simp only [blockPairWeight, hz, Complex.ofReal_zero, zero_mul]
          have hh := hFourierN j (hPlateau j p hchart).2 order pair S (fun q => (ρ q : ℂ)) hQ
            (fun q hq => (hArt q hq).2.2.2.1) (hModeN j order pair hpair ⟨p,hp⟩)
          rw [hAct, signedError_filter_active] at hh
          exact hh
        · rw [blockPairMass_eq_zero_of_unoccupied K b trim width N j order pair hOcc]
          simp only [finiteProductSignedError, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, norm_zero]
          positivity
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog (Nat.le_ceil A)


end
end ImbalancedChen.P5Z.ActualCompactSmoothPP
