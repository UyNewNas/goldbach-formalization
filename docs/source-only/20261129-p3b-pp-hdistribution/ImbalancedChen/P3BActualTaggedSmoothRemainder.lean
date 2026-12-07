import ImbalancedChen.P3BActualTaggedRegularSum
import ImbalancedChen.P3BAll16ActualPairedSmoothPP
import ImbalancedChen.P3BActualBrunEligibleRetainedModes
import ImbalancedChen.P3BActualOneBrunRetainedModes

/-! The remaining contribution to the frozen signed PP after paying all
available parts of the same tagged coefficient. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Filter MeasureTheory Part3 P4B
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualMediumSlot P3BActualSmoothBlockOrders
open P3BActualSmoothFourierInsertion P3BActualSmoothCarrierWidening
open P3BActualSmoothNoMediumGeometry P3BActualNoMediumRetainedModes
open P3BActualBrunEligibleRetainedModes P3BActualOneBrunRetainedModes
open P3BActualFourierEnvelopeAsymptotic P3BActualSmoothProjectedBudget
open P3BActualSmoothProjectedCharts P3BActualSmoothChartPartition
open P3BActualSmoothReciprocalLogJets
open P3BActualTaggedRankTwo P3BActualTaggedUnitSlots P3BActualTaggedHighRank
open P3BActualTaggedGroupTensor P3BActualTaggedRegularMedium P3BActualTaggedRegularSum
open P5Z.ActualCompactWeightedSlots P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBMediumBranchPartition P5Z.ActualComputedWLocalScale
open P3BActualAttachedCoarseCap
open Part3.M001.F041Drappeau20261203 Part3.ProperPowerChartSum
open private blockPairMass_eq_zero_of_unoccupied from ImbalancedChen.P3BActualRetainedModeChartBudget
open private signedError_filter_active from ImbalancedChen.P3BAll16ComputedWFourier
open private projected_order_of_paired_blocks from ImbalancedChen.P3BAll16ActualPairedSmoothPP

/-- The original unpaid F040 terms after the physical carrier, unit slots
and legal whole boxes have been taken into account. -/
def modeRemainder {K : ℕ} {b trim width ζ : ℝ} (s : Row K b trim width ζ)
    (cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  s.modeScalar * ∑ owner ∈ s.ownerBank,
    let d := s.ownerAtom owner
    ∑ key ∈ highCells keep tag s.N cap w z tau \
        physicalEligibleCells s.N cap w z tau L ζ d keep tag,
      regularCellError s.N cap w z tau L ζ tag key d

private theorem nonpaid_owner_split {N cap : ℕ} (hN : 2 ≤ N)
    {w ζ tau ell : ℝ} (hell : ell ≤ 1/1000)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) (d : MediumAtom) :
    let z := (N:ℝ)^(19/96:ℝ)
    let L := (N:ℝ)^ell
    let Q := P4AUpperTaggedBetaAttachment.support N cap w z \ paidModuli N cap w z
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    let E := physicalEligibleCells N cap w z tau L ζ d keep tag
    (∑ q ∈ Q, (ρ q : ℂ) * d.discrepancy q) =
      (∑ q ∈ unitSlotModuli N cap w z ζ d, (ρ q : ℂ) * d.discrepancy q) +
      (∑ key ∈ E, regularCellError N cap w z tau L ζ tag key d) +
      (∑ key ∈ highCells keep tag N cap w z tau \ E,
        regularCellError N cap w z tau L ζ tag key d) := by
  intro z L Q ρ E
  let S := highCells keep tag N cap w z tau
  let F (q : ℕ) := (ρ q : ℂ) * d.discrepancy q
  have hcut : (∑ q ∈ Q, F q) = (∑ q ∈ unitSlotModuli N cap w z ζ d, F q) +
      ∑ q ∈ Q with ∀ j, ¬unitSlotLegal N ζ d j q, F q := by
    simpa only [unitSlotModuli, Q, not_exists] using
      (sum_filter_add_sum_filter_not Q (fun q => ∃ j, unitSlotLegal N ζ d j q) F).symm
  have hCells : (∑ q ∈ Q with ∀ j, ¬unitSlotLegal N ζ d j q, F q) =
      ∑ key ∈ S, regularCellError N cap w z tau L ζ tag key d := by
    rw [sum_filter]
    simpa only [F, regularCellError, signedSmall, word, List.length_map, mul_ite, mul_zero, ite_and]
      using sum_nonpaid_tagged_eq_cells hN hell keep tag
        (fun q => if ∀ j, ¬unitSlotLegal N ζ d j q then d.discrepancy q else 0)
  have hsplit := sum_sdiff (f := fun key => regularCellError N cap w z tau L ζ tag key d)
    (show E ⊆ S from filter_subset _ _)
  rw [hcut, hCells, ← hsplit]
  let U := ∑ q ∈ unitSlotModuli N cap w z ζ d, F q
  let B := ∑ key ∈ E, regularCellError N cap w z tau L ζ tag key d
  let R := ∑ key ∈ S \ E, regularCellError N cap w z tau L ζ tag key d
  change U + (R+B) = U+B+R
  exact (congrArg (U + ·) (add_comm R B)).trans (add_assoc U B R).symm

set_option maxHeartbeats 2000000 in
private theorem eventually_tagged_modes_le_remainder
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a ω ell : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hreserve : trim + width < κ / (4*(1+κ)))
    (hshort : 18*ζ < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (hpower : 30*ζ < 1/20) (hω : 0 < ω) (hEll : 0 ≤ ell) (hell : ell ≤ 1/1000)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (htag : ∀ N : ℕ, 2 ≤ N →
      preservesFirst N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho) (keep N) (tag N))
    {e : ℝ} {m : ℕ} (he : 0 ≤ e)
    (hfirst : ∀ N : ℕ, 2 ≤ N →
      ∀ p ∈ roughPrimeUniverse N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho),
      keep N [p] = true ↔ historicalFirstTests e m N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N:ℝ)^ω
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^ell
      let Q := P4AUpperTaggedBetaAttachment.support N (cap N) w z
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) w z tau L
      (∀ q ∈ Q, ρ q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ s : Row K b trim width ζ, s.N = N →
        ¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
        ‖modeRemainder s (cap N) w z tau L (keep N) (tag N)‖ ≤ R) →
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block),
        pair ∈ blockPairBank N order →
        (∃ p, blockPairWeight K b trim width N j order pair p ≠ 0) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N:ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (ρ q:ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D*N/Real.log N^P + R := by
  have hMove : 1/(1+κ) < 1-trim-width := by
    have hm := (lt_div_iff₀ (by positivity : 0 < 4*(1+κ))).mp hreserve
    exact (div_lt_iff₀ (by positivity : 0 < 1+κ)).mpr (by nlinarith only [hm,hκ])
  obtain ⟨D₁,hD₁,hPaid⟩ := eventually_tagged_paid_occupied_medium_modes P K hK
    hb hwidth hζ hζmax hκ hκmax hreserve hshort hgapExponent hgap hω (by linarith : ell ≤ 1/384)
    cap tau keep tag htag he hfirst J hJ t khol RM RH lambda RE inputs
  obtain ⟨D₂,hD₂,hUnit⟩ := eventually_tagged_unitSlot_occupied_medium_modes K hK
    (b := b) hwidth hζ hζmax hκ hκmax hMove hω hell cap tau keep tag J hJ t khol RM RH lambda RE inputs P
  obtain ⟨D₃,hD₃,hCells⟩ := eventually_physical_eligible_cells_occupied_medium_modes K hK
    (b := b) hwidth hζ hζmax hκ hκmax hMove hω hEll cap ht keep tag J hJ t khol RM RH lambda RE inputs P
  refine ⟨D₁+D₂+D₃+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log,
    eventually_occupied_medium_mode_error_eq_atom_sum K hb hwidth hζ hshort hgapExponent hgap,
    eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
      K P hb hwidth hζ hshort hgapExponent hgap hpower,
    eventually_occupied_wideBrunEligible_retainedMode_logAccuracy_of_modulus_support
      K P hb hwidth hζ hshort hgapExponent hgap,
    eventually_occupied_oneBrunEligible_retainedMode_logAccuracy_of_modulus_support
      K P hb hwidth hζ hshort hgapExponent hgap, hPaid,hUnit,hCells]
    with N hN hLog hRows hLong hBrun hOneBrun hPaid hUnit hCells
  intro w z L Q ρ hCap R hR hRest j order pair hBank hOcc xi hXi
  let err (S : Finset ℕ) :=
    finiteProductSignedError (widenedCarrier width N) S N (fun q => (ρ q:ℂ))
      (modeBlockMass K N j order pair xi)
  have hScale : 0 ≤ (N:ℝ) / Real.log N^P := by positivity
  change ‖err Q‖ ≤ _
  by_cases hEligible : wideBrunEligible N order pair ∨ oneBrunEligible N order pair
  · let S := Q.filter fun q => ρ q ≠ 0
    have hS : S ⊆ Ioc 0 ⌊(N:ℝ)^(3/5:ℝ)⌋₊ := by
      intro q hq
      obtain ⟨hq,hn⟩ := mem_filter.mp hq
      exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero
        (P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ hq).ne_zero,
        Nat.le_floor (hCap q hq hn)⟩
    have hcop (q : ℕ) (hq : q ∈ S) : N.Coprime q :=
      (P4AUpperTaggedBetaAttachment.support_coprime_target _ _ _ _
        (mem_filter.mp hq).1).symm
    have hCoeff (q : ℕ) (_hq : q ∈ S) : ‖(ρ q:ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        P4AUpperTaggedBetaAttachment.rho_abs_le_one (keep N) (tag N) N (cap N) w z tau L q
    have hBound : ‖err S‖ ≤ (N:ℝ)/Real.log N^P := by
      rcases hEligible with hTwo | hOne
      · exact hBrun S (fun q => (ρ q:ℂ)) hS hcop hCoeff j order pair hBank hOcc hTwo xi hXi
      · exact hOneBrun S (fun q => (ρ q:ℂ)) hS hcop hCoeff j order pair hBank hOcc hOne xi hXi
    rw [show err Q = err S by
      dsimp only [err,S]
      exact (signedError_filter_active _ _ _ _ _).symm]
    exact hBound.trans (by
      change (N:ℝ)/Real.log N^P ≤ _
      rw [mul_div_assoc]
      nlinarith only [hR, mul_nonneg hD₁.le hScale, mul_nonneg hD₂.le hScale,
        mul_nonneg hD₃.le hScale])
  cases hb' : firstMedium (originalLower (completeChartScale j) ζ)
      (originalUpper (completeChartScale j) ζ) (pair.1 ++ pair.2) with
  | none =>
    let S := Q.filter fun q => ρ q ≠ 0
    have hS : S ⊆ Ioc 0 ⌊(N:ℝ)^(3/5:ℝ)⌋₊ := by
      intro q hq
      obtain ⟨hq,hn⟩ := mem_filter.mp hq
      exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero
        (P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ hq).ne_zero,
        Nat.le_floor (hCap q hq hn)⟩
    have hBound := hLong S (fun q => (ρ q:ℂ)) hS
      (fun q hq => (P4AUpperTaggedBetaAttachment.support_coprime_target _ _ _ _
        (mem_filter.mp hq).1).symm)
      (fun q _ => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          P4AUpperTaggedBetaAttachment.rho_abs_le_one (keep N) (tag N) N (cap N) w z tau L q)
      j order pair hBank hOcc hb' xi hXi
    rw [show err Q = err S by
      dsimp only [err,S]
      exact (signedError_filter_active _ _ _ _ _).symm]
    exact hBound.trans (by
      change (N:ℝ)/Real.log N^P ≤ _
      rw [mul_div_assoc]
      nlinarith only [hR, mul_nonneg hD₁.le hScale, mul_nonneg hD₂.le hScale,
        mul_nonneg hD₃.le hScale])
  | some pos =>
    obtain ⟨p,hp⟩ := hOcc
    let seed : MediumAtom :=
      ⟨1,1,1,1,1,N,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
    obtain ⟨s,hs,_,hOrder,hPair,_,_,_,_,heq⟩ := hRows j order pair p hBank hp pos hb' xi hXi seed
    let T := paidModuli N (cap N) w z
    have hT : T ⊆ Q := by
      intro q hq
      rcases mem_union.mp hq with h | h
      · obtain ⟨⟨a,d⟩, had, hp⟩ := mem_image.mp h
        obtain ⟨ha,hd⟩ := mem_product.mp had
        exact mem_image.mpr ⟨(a,d),mem_product.mpr ⟨ha,(mem_filter.mp hd).1⟩,hp⟩
      · exact (mem_filter.mp (mem_sdiff.mp h).1).1
    have hSplit : err Q = err T + err (Q \ T) := by
      unfold err finiteProductSignedError
      exact (sum_sdiff hT).symm.trans (add_comm _ _)
    have hPaid' : ‖err T‖ ≤ D₁*N/Real.log N^P :=
      hPaid j order pair p hBank hp pos hb' xi hXi
    let A (owner : Block) := ∑ q ∈ unitSlotModuli N (cap N) w z ζ (s.ownerAtom owner),
      (ρ q:ℂ) * (s.ownerAtom owner).discrepancy q
    let B (owner : Block) := ∑ key ∈ physicalEligibleCells N (cap N) w z tau L ζ
      (s.ownerAtom owner) (keep N) (tag N),
      regularCellError N (cap N) w z tau L ζ (tag N) key (s.ownerAtom owner)
    let C (owner : Block) := ∑ key ∈ highCells (keep N) (tag N) N (cap N) w z tau \
      physicalEligibleCells N (cap N) w z tau L ζ (s.ownerAtom owner) (keep N) (tag N),
      regularCellError N (cap N) w z tau L ζ (tag N) key (s.ownerAtom owner)
    have hOwner (owner : Block) :
        (∑ q ∈ Q \ T, (ρ q:ℂ) * (s.ownerAtom owner).discrepancy q) =
          A owner+B owner+C owner :=
      nonpaid_owner_split (ζ := ζ) hN hell (keep N) (tag N) (s.ownerAtom owner)
    have hUnpaid : err (Q \ T) = (s.modeScalar * ∑ owner ∈ s.ownerBank, A owner) +
        (s.modeScalar * ∑ owner ∈ s.ownerBank, B owner) +
        (s.modeScalar * ∑ owner ∈ s.ownerBank, C owner) := by
      rw [show err (Q \ T) = _ from heq (Q \ T) (fun q => (ρ q:ℂ))]
      rw [sum_congr rfl (fun owner _ => hOwner owner)]
      simp only [sum_add_distrib,mul_add]
    have hUnit' : ‖s.modeScalar * ∑ owner ∈ s.ownerBank, A owner‖ ≤ D₂*N/Real.log N^P :=
      hUnit s hs
    have hCells' : ‖s.modeScalar * ∑ owner ∈ s.ownerBank, B owner‖ ≤ D₃*N/Real.log N^P :=
      hCells s hs
    have hRest' : ‖s.modeScalar * ∑ owner ∈ s.ownerBank, C owner‖ ≤ R := by
      have hne : ¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) := by rwa [hOrder,hPair]
      have h := hRest s hs hne
      simpa only [modeRemainder,hs,C] using h
    rw [hSplit,hUnpaid]
    calc
      _ ≤ ‖err T‖ + (‖s.modeScalar * ∑ owner ∈ s.ownerBank, A owner‖ +
          ‖s.modeScalar * ∑ owner ∈ s.ownerBank, B owner‖ +
          ‖s.modeScalar * ∑ owner ∈ s.ownerBank, C owner‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))
      _ ≤ D₁*N/Real.log N^P + (D₂*N/Real.log N^P + D₃*N/Real.log N^P + R) :=
        add_le_add hPaid' (add_le_add (add_le_add hUnit' hCells') hRest')
      _ ≤ _ := by
        simp only [mul_div_assoc]
        nlinarith only [hScale]

set_option maxHeartbeats 2600000 in
/-- The original smooth signed discrepancy is bounded by the accepted
logarithmic savings plus the uniform size of the actual F040 remainder,
with the twelve block-pair and two chart logarithms made explicit. -/
theorem eventually_tagged_smooth_error_le_one_or_wide_two_brun_remainder
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a ω ell : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hreserve : trim + width < κ / (4*(1+κ)))
    (hshort : 18*ζ < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (hω : 0 < ω) (hEll : 0 ≤ ell) (hell : ell ≤ 1/1000)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (htag : ∀ N : ℕ, 2 ≤ N →
      preservesFirst N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho) (keep N) (tag N))
    {e : ℝ} {m : ℕ} (he : 0 ≤ e)
    (hfirst : ∀ N : ℕ, 2 ≤ N →
      ∀ p ∈ roughPrimeUniverse N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho),
      keep N [p] = true ↔ historicalFirstTests e m N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) :
    ∃ D C : ℝ, 0 < D ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N:ℝ)^ω
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^ell
      let Q := P4AUpperTaggedBetaAttachment.support N (cap N) w z
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) w z tau L
      (∀ q ∈ Q, ρ q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ s : Row K b trim width ζ, s.N = N →
        ¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
        ‖modeRemainder s (cap N) w z tau L (keep N) (tag N)‖ ≤ R) →
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
          D * (N:ℝ) / Real.log N^P + C * Real.log N^14 * R := by
  have ha : 0 < a := by linarith
  have hgapA : 2*width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  have hpower : 30*ζ < 1/20 := by linarith
  let degree := P+14
  let c := 4096 * Real.exp width
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : 1 ≤ c := by
    have he := Real.one_le_exp_iff.mpr hwidth.le
    dsimp only [c]
    linarith
  obtain ⟨D₀,hD₀,hModes⟩ := eventually_tagged_modes_le_remainder degree K hK
    hb hwidth hζ hζmax hκ hκmax hreserve hshort hgapExponent hgap hpower hω hEll hell
    cap ht keep tag htag he hfirst J hJ t khol RM RH lambda RE inputs
  obtain ⟨M,hM,hAll⟩ := eventually_signedModeError_le_linear_log_power
    (C := c+1) (by positivity) (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num : (3/5:ℝ) < 1)
  obtain ⟨F₁,F₂,hF₁,hF₂,hFourier⟩ :=
    exists_signedBlock_fourier_truncation_bound (degree+145) K b trim width hwidth
  let Bcost : ℝ := (1/Real.log 2+2)^12
  let Jcost : ℝ := (2/Real.log 2+2)^2
  have hBlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBcost : 0 < Bcost := by dsimp [Bcost]; positivity
  have hJcost : 0 < Jcost := by dsimp [Jcost]; positivity
  refine ⟨Jcost*(9*Bcost*(F₁*D₀+F₂*M)+1), Jcost*9*Bcost*F₁, by positivity, by positivity, ?_⟩
  filter_upwards [hModes,hAll, eventually_one_le_nat_log, eventually_ge_atTop (2 : ℕ),
    eventually_active_chart_logScale_ge_two hb ha hwidth hgapA,
    eventually_primeProductSignedError_eq_projected_heathBrown_charts_for_moduli
      K hb ha hwidth hgapA,
    eventually_projectedChart_properPower_logAccuracy_for_moduli K hb ha hwidth hgapA
      (K := 1) (theta := 3/5) zero_lt_one (by norm_num) (by norm_num)
      (((P+2 : ℕ):ℝ)) 1 zero_lt_one,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp width+1))]
    with N hModes hAll hLog hN hPlateau hIdentity hProper hScale
  intro w z L Q ρ hCap R hR hRem
  let ρC (q : ℕ) : ℂ := ρ q
  let S := Q.filter fun q => ρ q ≠ 0
  have hActive (q : ℕ) (hq : q ∈ Q) (hn : ρ q ≠ 0) :
      0 < q ∧ (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ) :=
    ⟨Nat.pos_of_ne_zero (P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ hq).ne_zero,
      hCap q hq hn⟩
  have hρ (q : ℕ) : |ρ q| ≤ 1 :=
    P4AUpperTaggedBetaAttachment.rho_abs_le_one (keep N) (tag N) N (cap N) w z tau L q
  have hS : S ⊆ Ioc 0 ⌊(N:ℝ)^(3/5:ℝ)⌋₊ := by
    intro q hq
    obtain ⟨hq,hn⟩ := mem_filter.mp hq
    obtain ⟨hp,hb⟩ := hActive q hq hn
    exact mem_Ioc.mpr ⟨hp, Nat.le_floor hb⟩
  have hρS (q : ℕ) (_ : q ∈ S) : ‖ρC q‖ ≤ 1 := by
    simpa only [ρC,Complex.norm_real,Real.norm_eq_abs] using hρ q
  let V := Real.log (N:ℝ)
  let H := 1+V
  have hV : 0 < V := zero_lt_one.trans_le hLog
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Y := Nat.ceil (c*(N:ℝ))
  have hY : N ≤ Y := by
    have hp : (N:ℝ) ≤ c*(N:ℝ) := le_mul_of_one_le_left hNpos.le hc1
    exact_mod_cast hp.trans (Nat.le_ceil (c*(N:ℝ)))
  have hYCap : (Y:ℝ) ≤ (c+1)*(N:ℝ) := by
    have hp := Nat.ceil_lt_add_one (mul_nonneg hc.le hNpos.le)
    change (Y:ℝ) < c*(N:ℝ)+1 at hp
    nlinarith
  have hCarrier : widenedCarrier width N ⊆ Icc 1 Y := by
    simpa only [widenedCarrier, Y, c, mul_assoc] using (Subset.rfl :
      (Icc 1 Y : Finset ℕ) ⊆ Icc 1 Y)
  let X := Real.exp width * (N:ℝ)
  let B := physicalCarrier width N
  let JN := originalChartBank 2 X
  let Cblock := F₁*D₀+F₂*M+F₁*R*V^degree/N
  have hCblock : 0 ≤ Cblock := by dsimp [Cblock]; positivity
  have hBlock (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (hBank : pair ∈ blockPairBank N order) :
      ‖finiteProductSignedError B Q N ρC (blockPairMass K b trim width N j order pair)‖ ≤
        Cblock * N / V^degree := by
    by_cases hOcc : ∃ p, blockPairWeight K b trim width N j order pair p ≠ 0
    · obtain ⟨p,hp⟩ := hOcc
      have hChart : chartWeight b trim width N j p ≠ 0 := by
        intro hz
        apply hp
        simp only [blockPairWeight,hz,Complex.ofReal_zero,zero_mul]
      rw [← signedError_filter_active B Q N ρ]
      change ‖finiteProductSignedError (physicalCarrier width N) S N ρC
        (blockPairMass K b trim width N j order pair)‖ ≤ _
      rw [blockPairSignedError_eq_widened K b trim width N hN hwidth j order pair S ρC]
      have hLow : ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ H →
          ‖finiteProductSignedError (widenedCarrier width N) S N ρC
            (modeBlockMass K N j order pair xi)‖ ≤ D₀*N/V^degree+R := by
        intro xi hXi
        rw [signedError_filter_active (widenedCarrier width N) Q N ρ]
        exact hModes hCap R hR hRem j order pair hBank ⟨p,hp⟩ xi hXi
      have hHigh (xi : EuclideanSpace ℝ (Fin 2)) :
          ‖finiteProductSignedError (widenedCarrier width N) S N ρC
            (modeBlockMass K N j order pair xi)‖ ≤ M*(N:ℝ)*H^145 :=
        hAll K Y j order pair _ S ρC xi hY hYCap hCarrier hS hρS
      have hF := hFourier N hN j (hPlateau j p hChart).2 order pair (widenedCarrier width N) S ρC
        H (D₀*N/V^degree+R) (M*(N:ℝ)*H^145) hH (by positivity) (by positivity) hLow hHigh
      have hDiv : (N:ℝ)/H^degree ≤ (N:ℝ)/V^degree :=
        div_le_div_of_nonneg_left hNpos.le (pow_pos hV _)
          (pow_le_pow_left₀ hV.le (by dsimp [H]; linarith) _)
      calc
        _ ≤ F₁*(D₀*N/V^degree+R) + F₂/H^(degree+145)*(M*(N:ℝ)*H^145) := hF
        _ = F₁*(D₀*N/V^degree+R) + F₂*M*((N:ℝ)/H^degree) := by
          rw [pow_add H degree 145]
          field_simp [hV.ne',hHp.ne']
        _ ≤ F₁*(D₀*N/V^degree+R) + F₂*M*((N:ℝ)/V^degree) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hDiv (mul_nonneg hF₂ hM.le))
        _ = _ := by
          dsimp only [Cblock]
          field_simp [hV.ne',hNpos.ne']
          ring
    · rw [blockPairMass_eq_zero_of_unoccupied K b trim width N j order pair hOcc]
      simp only [finiteProductSignedError,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,norm_zero]
      positivity
  let cell (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) :=
    finiteProductSignedError B Q N ρC
      (labelledHeathBrownOrderMass 2 N (fun i => (2:ℝ)^j i) (projectedChartWeight K b trim width N j) order)
  let tail (j : Fin 2 → ℕ) :=
    finiteProductSignedError B Q N ρC (labelledProperPowerResidual 2 N (projectedChartWeight K b trim width N j))
  have hChart (j : Fin 2 → ℕ) :
      ‖(∑ order : Fin 2 → Fin 3, cell j order) - tail j‖ ≤ (9*Bcost*Cblock+1)*N/V^(P+2) := by
    have hEach (order : Fin 2 → Fin 3) : ‖cell j order‖ ≤ Bcost*Cblock*N/V^(P+2) :=
      projected_order_of_paired_blocks (P+2) K b trim width N j order B Q ρC hCblock hLog (hBlock j order)
    have hOrdersCard : Fintype.card (Fin 2 → Fin 3) = 9 := by norm_num [Fintype.card_fun]
    have hOrders : ‖∑ order : Fin 2 → Fin 3, cell j order‖ ≤ 9*(Bcost*Cblock*N/V^(P+2)) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun order _ => hEach order).trans_eq ?_)
      simp only [sum_const, card_univ,hOrdersCard,nsmul_eq_mul,Nat.cast_ofNat]
    have hTail : ‖tail j‖ ≤ (N:ℝ)/V^(P+2) := by
      simpa only [tail,B,physicalCarrier,ρC,V,one_mul,Real.rpow_natCast] using hProper Q ρ
        (fun q hq hn => by simpa only [one_mul] using hActive q hq hn) (fun q _ _ => hρ q) j
    exact (norm_sub_le _ _).trans ((add_le_add hOrders hTail).trans_eq (by ring))
  have hCard : (JN.card:ℝ) ≤ Jcost*V^2 :=
    originalChartBank_card_le_log 2 (Real.exp_pos width) (by omega) hScale hLog
  have hEq := hIdentity Q ρ
  change (primeProductSignedError 2 N N Q ρ
      (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width):ℂ) =
    (∑ j ∈ JN, ∑ order : Fin 2 → Fin 3, cell j order) - ∑ j ∈ JN, tail j at hEq
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hEq, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ JN, ‖(∑ order : Fin 2 → Fin 3, cell j order) - tail j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ JN, (9*Bcost*Cblock+1)*N/V^(P+2) := sum_le_sum (fun j _ => hChart j)
    _ = (JN.card:ℝ)*((9*Bcost*Cblock+1)*N/V^(P+2)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (Jcost*V^2)*((9*Bcost*Cblock+1)*N/V^(P+2)) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by
      dsimp only [Cblock,degree]
      change _ = Jcost*(9*Bcost*(F₁*D₀+F₂*M)+1)*N/V^P + (Jcost*9*Bcost*F₁)*V^14*R
      rw [pow_add V P 2, pow_add V P 14]
      field_simp [hNpos.ne',hV.ne']
      ring

/-- Preserve the earlier one-or-two-Brun public interface without changing
the original coefficient, sum, or its quantifier order. -/
theorem eventually_tagged_smooth_error_le_one_or_two_brun_remainder
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a ω ell : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hreserve : trim + width < κ / (4*(1+κ)))
    (hshort : 18*ζ < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (hω : 0 < ω) (hEll : 0 ≤ ell) (hell : ell ≤ 1/1000)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (htag : ∀ N : ℕ, 2 ≤ N →
      preservesFirst N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho) (keep N) (tag N))
    {e : ℝ} {m : ℕ} (he : 0 ≤ e)
    (hfirst : ∀ N : ℕ, 2 ≤ N →
      ∀ p ∈ roughPrimeUniverse N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho),
      keep N [p] = true ↔ historicalFirstTests e m N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) :
    ∃ D C : ℝ, 0 < D ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N:ℝ)^ω
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^ell
      let Q := P4AUpperTaggedBetaAttachment.support N (cap N) w z
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) w z tau L
      (∀ q ∈ Q, ρ q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ s : Row K b trim width ζ, s.N = N →
        ¬ (brunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
        ‖modeRemainder s (cap N) w z tau L (keep N) (tag N)‖ ≤ R) →
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
          D * (N:ℝ) / Real.log N^P + C * Real.log N^14 * R := by
  obtain ⟨D,C,hD,hC,h⟩ := eventually_tagged_smooth_error_le_one_or_wide_two_brun_remainder
    P K hK hb hwidth hζ hζmax hκ hκmax hreserve hshort hgapExponent hgap
    hω hEll hell cap ht keep tag htag he hfirst J hJ t khol RM RH lambda RE inputs
  refine ⟨D,C,hD,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℕ)] with N hN hN1
  intro w z L Q ρ hCap R hR hRest
  exact hN hCap R hR (fun s hs hn => hRest s hs (fun hOld =>
    hn (hOld.elim (fun hTwo => Or.inl (wideBrunEligible_of_brunEligible hN1 hTwo)) Or.inr)))

/-- Preserve the previous public two-Brun remainder interface. -/
theorem eventually_tagged_smooth_error_le_brun_remainder
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a ω ell : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hreserve : trim + width < κ / (4*(1+κ)))
    (hshort : 18*ζ < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (hω : 0 < ω) (hEll : 0 ≤ ell) (hell : ell ≤ 1/1000)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (htag : ∀ N : ℕ, 2 ≤ N →
      preservesFirst N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho) (keep N) (tag N))
    {e : ℝ} {m : ℕ} (he : 0 ≤ e)
    (hfirst : ∀ N : ℕ, 2 ≤ N →
      ∀ p ∈ roughPrimeUniverse N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho),
      keep N [p] = true ↔ historicalFirstTests e m N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) :
    ∃ D C : ℝ, 0 < D ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N:ℝ)^ω
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^ell
      let Q := P4AUpperTaggedBetaAttachment.support N (cap N) w z
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) w z tau L
      (∀ q ∈ Q, ρ q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ s : Row K b trim width ζ, s.N = N →
        ¬ brunEligible N s.order s.pair →
        ‖modeRemainder s (cap N) w z tau L (keep N) (tag N)‖ ≤ R) →
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
          D * (N:ℝ) / Real.log N^P + C * Real.log N^14 * R := by
  obtain ⟨D,C,hD,hC,h⟩ := eventually_tagged_smooth_error_le_one_or_two_brun_remainder
    P K hK hb hwidth hζ hζmax hκ hκmax hreserve hshort hgapExponent hgap
    hω hEll hell cap ht keep tag htag he hfirst J hJ t khol RM RH lambda RE inputs
  refine ⟨D,C,hD,hC,?_⟩
  filter_upwards [h] with N hN
  intro w z L Q ρ hCap R hR hRest
  exact hN hCap R hR (fun s hs hn => hRest s hs (fun he => hn (Or.inl he)))

/-- Compatibility with the original consumer: the new Brun cut is
a genuine weakening of the required remainder estimate. -/
theorem eventually_tagged_smooth_error_le_remainder
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a ω ell : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hreserve : trim + width < κ / (4*(1+κ)))
    (hshort : 18*ζ < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (hω : 0 < ω) (hEll : 0 ≤ ell) (hell : ell ≤ 1/1000)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (htag : ∀ N : ℕ, 2 ≤ N →
      preservesFirst N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho) (keep N) (tag N))
    {e : ℝ} {m : ℕ} (he : 0 ≤ e)
    (hfirst : ∀ N : ℕ, 2 ≤ N →
      ∀ p ∈ roughPrimeUniverse N (cap N) ((N:ℝ)^ω) ((N:ℝ)^thirdPrefixRho),
      keep N [p] = true ↔ historicalFirstTests e m N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) :
    ∃ D C : ℝ, 0 < D ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N:ℝ)^ω
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^ell
      let Q := P4AUpperTaggedBetaAttachment.support N (cap N) w z
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) w z tau L
      (∀ q ∈ Q, ρ q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
      ∀ R : ℝ, 0 ≤ R →
      (∀ s : Row K b trim width ζ, s.N = N →
        ‖modeRemainder s (cap N) w z tau L (keep N) (tag N)‖ ≤ R) →
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
          D * (N:ℝ) / Real.log N^P + C * Real.log N^14 * R := by
  obtain ⟨D,C,hD,hC,h⟩ := eventually_tagged_smooth_error_le_brun_remainder
    P K hK hb hwidth hζ hζmax hκ hκmax hreserve hshort hgapExponent hgap
    hω hEll hell cap ht keep tag htag he hfirst J hJ t khol RM RH lambda RE inputs
  refine ⟨D,C,hD,hC,?_⟩
  filter_upwards [h] with N hN
  intro w z L Q ρ hCap R hR hRest
  exact hN hCap R hR (fun s hs _ => hRest s hs)

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
