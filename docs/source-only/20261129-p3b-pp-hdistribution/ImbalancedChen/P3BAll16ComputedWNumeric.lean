import ImbalancedChen.P3BAll16ComputedWEndpoints
import ImbalancedChen.RestrictedResidueScale
import ImbalancedChen.P5ActualHBDyadicProductWindow
import ImbalancedChen.P5ZU1011OriginalSixteenNearCapCommonSmallParameters

/-!
Strict manuscript Medium inequalities for exactly the computed W factors
of the certified F043 whole cell, at the complete-product scale.
-/

namespace ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenNearCapCommonSmallParameters (kappaMax)

def zeta (n : ℕ) (eta : ℚ) : ℝ := (kappaMax n eta : ℝ) / 16
def sigma (n : ℕ) (eta : ℚ) : ℝ := zeta n eta / 2000
def innerQuery (x U z : ℝ) : ℝ := U * x ^ (-z)

def NumericGates (N : ℕ) (x U a b c s : ℝ) : Prop :=
  a < U * x ^ (-s) ∧ U ^ 2 * b * c ^ 2 < x ^ (1 - 8 * s) ∧
    (N : ℝ) ^ (7 / 32 : ℝ) * U * a * b ^ 5 * c ^ 2 < x ^ (2 - 15 * s) ∧
    U ^ (23 / 16 : ℝ) * a * b ^ (73 / 16 : ℝ) * c ^ (39 / 16 : ℝ) <
      x ^ (2 - 15 * s)

theorem analytic_choice_bounds (n : ℕ) (eta : ℚ) (heta : 0 < eta) :
    0 < zeta n eta ∧ zeta n eta ≤ 1 / 128 ∧
      0 < sigma n eta ∧ sigma n eta < 1 / 100 := by
  have hp : (0 : ℝ) < (kappaMax n eta : ℝ) := by
    exact_mod_cast U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_pos n eta heta
  have hu : (kappaMax n eta : ℝ) ≤ 1 / 8 := by
    simpa using (Rat.cast_le (K := ℝ)).2
      (U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_eighth n eta)
  dsimp [zeta, sigma]
  constructor
  · positivity
  constructor
  · linarith
  constructor <;> linarith

end
end ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates

namespace ImbalancedChen.P5Z.ActualComputedWLocalScale
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles

open Filter ImbalancedChen
open PresievedRoughGateMeshReserve
open All16MarkedCommonFineSource All16MarkedFineScalarBudget All16ComputedWholeWordAssignment
open U1011OriginalFifteenMediumNumericGates

private theorem eventually_power_in_chart {c t a b : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) (hg : a < (1 - t) * b) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      c * (N : ℝ) ^ (1 - t) ≤ x → (N : ℝ) ^ a ≤ x ^ b := by
  have hp : 0 < c ^ b := Real.rpow_pos_of_pos hc _
  filter_upwards [eventually_const_mul_rpow_le_rpow (c ^ b)⁻¹ hg] with N hN
  intro x hx
  have hpaid : (N : ℝ) ^ a ≤ c ^ b * (N : ℝ) ^ ((1 - t) * b) := by
    have hm := mul_le_mul_of_nonneg_left hN hp.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] using hm
  calc
    _ ≤ c ^ b * (N : ℝ) ^ ((1 - t) * b) := hpaid
    _ = (c * (N : ℝ) ^ (1 - t)) ^ b := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg (Nat.cast_nonneg N) _),
        ← Real.rpow_mul (Nat.cast_nonneg N)]
    _ ≤ x ^ b := Real.rpow_le_rpow
      (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hx hb

private theorem inner_query_range {x U z : ℝ} (hx : 1 < x) (hz : 0 < z)
    (hlo : x ^ (2 * z) ≤ U) (hhi : U ≤ x ^ (1 / 3 + z / 2)) :
    1 ≤ innerQuery x U z ∧ innerQuery x U z ≤ x ^ (1 / 3 - z / 2) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hp : 0 ≤ x ^ (-z) := Real.rpow_nonneg hx0.le _
  have hl : x ^ z ≤ innerQuery x U z := by
    have h := mul_le_mul_of_nonneg_right hlo hp
    simpa only [innerQuery, ← Real.rpow_add hx0,
      show 2 * z + -z = z by ring] using h
  have hu : innerQuery x U z ≤ x ^ (1 / 3 - z / 2) := by
    have h := mul_le_mul_of_nonneg_right hhi hp
    simpa only [innerQuery, ← Real.rpow_add hx0,
      show 1 / 3 + z / 2 + -z = 1 / 3 - z / 2 by ring] using h
  exact ⟨(Real.one_le_rpow hx.le hz.le).trans hl, hu⟩

private theorem numeric_of_local_reserves {N : ℕ} {x U z A a b c : ℝ}
    (hN : 0 < (N : ℝ)) (hx : 1 < x) (hz : 0 < z)
    (hU : 0 < U) (hA : A = innerQuery x U z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (haa : a ≤ A)
    (h1 : A ^ 2 * b * c ^ 2 ≤ x ^ (1 - 3 * z))
    (h2 : (N : ℝ) ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 3 * z))
    (h3 : (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 3 * z)) :
    NumericGates N x U a b c (z / 2000) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hAp : 0 < A := by rw [hA, innerQuery]; positivity
  have hL : 0 < Real.log x := Real.log_pos hx
  have hAl : Real.log A = Real.log U - z * Real.log x := by
    rw [hA, innerQuery, Real.log_mul hU.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
    ring
  have hla := (Real.log_le_log_iff ha hAp).mpr haa
  have hl1 := (Real.le_rpow_iff_log_le (by positivity : 0 < A ^ 2 * b * c ^ 2) hx0).mp h1
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hb.ne'] at hl1
  simp only [Real.log_pow] at hl1
  have hl2 := (Real.le_rpow_iff_log_le
    (by positivity : 0 < (N : ℝ) ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2) hx0).mp h2
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ha.ne',
    Real.log_mul (by positivity) hAp.ne', Real.log_rpow hN] at hl2
  simp only [Real.log_pow] at hl2
  have hl3 := (Real.le_rpow_iff_log_le
    (by positivity : 0 < (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2) hx0).mp h3
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ha.ne',
    Real.log_mul (by positivity) hAp.ne', Real.log_rpow (div_pos (mul_pos hAp hc) hb),
    Real.log_div (mul_ne_zero hAp.ne' hc.ne') hb.ne', Real.log_mul hAp.ne' hc.ne'] at hl3
  simp only [Real.log_pow] at hl3
  have hzL := mul_pos hz hL
  unfold NumericGates
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (Real.log_lt_log_iff ha (mul_pos hU (Real.rpow_pos_of_pos hx0 _))).mp
    rw [Real.log_mul hU.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
    nlinarith
  · apply (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hx0 _)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hb.ne', Real.log_rpow hx0]
    simp only [Real.log_pow]
    norm_num at hl1 ⊢
    nlinarith
  · apply (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hx0 _)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ha.ne',
      Real.log_mul (by positivity) hU.ne', Real.log_rpow hN, Real.log_rpow hx0]
    simp only [Real.log_pow]
    nlinarith
  · apply (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hx0 _)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ha.ne',
      Real.log_rpow hU, Real.log_rpow hb, Real.log_rpow hc, Real.log_rpow hx0]
    nlinarith

/-- One threshold covers EVERY original W owner, fine grid, residual rank,
small beta exponent, complete scale and prescribed HB medium length.
The capacity and three monomials are consequences, not input fields. -/
theorem exists_computed_W_medium_numeric_threshold
    (n : ℕ) (eta : ℚ) (heta : 0 < eta) {c C kappa kappa0 : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hk0 : 0 < kappa)
    (hk : kappa ≤ sigma n eta / 200) (ht0 : 0 < kappa0)
    (ht : kappa0 < kappa / (4 * (1 + kappa))) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ x : ℝ,
      c * (N : ℝ) ^ (1 - kappa0) ≤ x → x ≤ C * N →
      1 < x ∧ C⁻¹ * x ≤ N ∧ (N : ℝ) ≤ x ^ (1 + kappa) ∧
      ∀ U : ℝ, x ^ (2 * zeta n eta) ≤ U → U ≤ x ^ (1 / 3 + zeta n eta / 2) →
      let A := innerQuery x U (zeta n eta)
      1 ≤ A ∧ A ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
      ∀ (m r : ℕ) (rho epsilon : ℝ) (M : Set (ℝ × ℝ)) (k : Key n m r),
      WholeCell eta rho M k.1 k.2.1 k.2.2 →
      U1011OriginalSixteenStaticNativeCompiler.boxPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n k.1) = wPolicy →
      logPrimeMeshStep 0 1 m ≤ OriginalNearCapRealEndpointGeometry.endpointPadding wPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta →
      ActualInnerWholeEndpointCapacity.roughWidth r m ≤ (delta wPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta : ℝ) →
      epsilon ≤ (delta wPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta : ℝ) / 4 →
      let g := labelGroups n N m r eta A k
      NumericGates N x U (labelEndpoint N m g.1) (labelEndpoint N m g.2.1)
        ((N : ℝ) ^ epsilon * labelEndpoint N m g.2.2) (sigma n eta) := by
  obtain ⟨hz0, hzhi, _, _⟩ := analytic_choice_bounds n eta heta
  let z := zeta n eta
  have hz : 0 < z := hz0
  have hzu : z ≤ 1 / 128 := hzhi
  have hkz : kappa ≤ z / 400000 := by
    dsimp [sigma] at hk
    dsimp [z]
    linarith
  have hkmax : kappa ≤ (U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax n eta : ℝ) := by
    dsimp [z, zeta] at hkz
    linarith
  have hfrac : kappa / (4 * (1 + kappa)) ≤ kappa / 4 :=
    div_le_div_of_nonneg_left hk0.le (by norm_num) (by linarith)
  have htiny : kappa0 < z / 1000000 := by linarith [ht.trans_le hfrac]
  have htprod := mul_pos ht0 hz
  have hg1 : 1 - 4 * z < (1 - kappa0) * (1 - 3 * z) := by nlinarith
  have hg2 : 2 - 4 * z < (1 - kappa0) * (2 - 3 * z) := by nlinarith
  obtain ⟨_, N1, hN1, hscale⟩ := exists_manuscript_restrictedResidueScale_threshold hc hC hk0 ht
  have hpay1 := eventually_power_in_chart hc (by linarith : 0 ≤ 1 - 3 * z) hg1
  have hpay2 := eventually_power_in_chart hc (by linarith : 0 ≤ 2 - 3 * z) hg2
  have hAend := eventually_const_mul_rpow_le_rpow (C ^ (1 / 3 - z / 2))
    (by linarith : 1 / 3 - z / 2 < (1 / 3 : ℝ))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hpay1.and (hpay2.and hAend))
  refine ⟨max N1 N2, hN1.trans (le_max_left _ _), ?_⟩
  intro N hN x hlow hupp
  have hNN : 1 < N := lt_of_lt_of_le (by omega : 1 < N1) ((le_max_left _ _).trans hN)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hNN
  have hNp : (0 : ℝ) < N := zero_lt_one.trans hNr
  obtain ⟨hx, hlo, hhi⟩ := hscale N ((le_max_left _ _).trans hN) x hlow hupp
  have hpays := hN2 N ((le_max_right _ _).trans hN)
  refine ⟨hx, hlo, hhi, ?_⟩
  intro U hUlo hUhi
  have hUp : 0 < U := (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le hUlo
  let A := innerQuery x U z
  obtain ⟨hA1, hAx⟩ := inner_query_range hx hz hUlo hUhi
  have hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ x ^ (1 / 3 - z / 2) := hAx
      _ ≤ (C * (N : ℝ)) ^ (1 / 3 - z / 2) :=
        Real.rpow_le_rpow (zero_lt_one.trans hx).le hupp (by linarith)
      _ = C ^ (1 / 3 - z / 2) * (N : ℝ) ^ (1 / 3 - z / 2) := Real.mul_rpow hC.le hNp.le
      _ ≤ _ := hpays.2.2
  refine ⟨hA1, hAupper, ?_⟩
  intro m r rho epsilon M k hcell hW hmesh hwidth hepsilon
  have hselected := (U1011OriginalSixteenCommonSmallParameters.mem_selectedCells k.1).mpr hcell.tag
  have hcommon : (U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax n eta : ℝ) ≤
      (delta wPolicy (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta : ℝ) / 64 := by
    have hh := U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_cell eta k.1 hselected
    simp only [U1011OriginalSixteenNearCapCommonSmallParameters.cellDelta, hW] at hh
    simpa using (Rat.cast_le (K := ℝ)).2 hh
  have hzdelta : 1024 * z ≤
      (delta wPolicy (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta : ℝ) := by
    dsimp [z, zeta]
    linarith
  let g := labelGroups n N m r eta A k
  let a := labelEndpoint N m g.1
  let b := labelEndpoint N m g.2.1
  let c3 := (N : ℝ) ^ epsilon * labelEndpoint N m g.2.2
  have hep : ∀ word : List (Fin (m + 1)), 0 < labelEndpoint N m word := by
    intro word
    apply List.prod_pos
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact Real.rpow_pos_of_pos hNp _
  have ha : 0 < a := hep _
  have hb : 0 < b := hep _
  have hc3 : 0 < c3 := mul_pos (Real.rpow_pos_of_pos hNp _) (hep _)
  obtain ⟨haa, h1, h2, h3⟩ := actual_computed_W_beta_monomials hNN heta (epsilon := epsilon) k hcell hW hmesh hwidth
    A hA1 hAupper hk0.le (hkmax.trans hcommon) hepsilon
  have hmono1 : A ^ 2 * b * c3 ^ 2 ≤ x ^ (1 - 3 * z) :=
    (h1.trans (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith))).trans (hpays.1 x hlow)
  have hmono2big : (N : ℝ) ^ (7 * (1 + 3 * kappa) / 32) * A * a * b ^ 5 * c3 ^ 2 ≤
      x ^ (2 - 3 * z) :=
    (h2.trans (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith))).trans (hpays.2.1 x hlow)
  have hmono2 : (N : ℝ) ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c3 ^ 2 ≤ x ^ (2 - 3 * z) := by
    have hspectral := Real.rpow_le_rpow_of_exponent_le hNr.le
      (by linarith : (7 / 32 : ℝ) ≤ 7 * (1 + 3 * kappa) / 32)
    have hh := mul_le_mul_of_nonneg_right hspectral (by positivity : 0 ≤ A * a * b ^ 5 * c3 ^ 2)
    have hsmall : (N : ℝ) ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c3 ^ 2 ≤
        (N : ℝ) ^ (7 * (1 + 3 * kappa) / 32) * A * a * b ^ 5 * c3 ^ 2 := by
      simpa only [mul_assoc] using hh
    exact hsmall.trans hmono2big
  have hmono3 : (A * c3 / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c3 ^ 2 ≤ x ^ (2 - 3 * z) :=
    (h3.trans (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith))).trans (hpays.2.1 x hlow)
  exact numeric_of_local_reserves hNp hx hz hUp rfl ha hb hc3 haa hmono1 hmono2 hmono3

end
end ImbalancedChen.P5Z.ActualComputedWLocalScale

namespace ImbalancedChen.P5Z.OriginalHBCompleteProductScale
noncomputable section
open Classical
open LiteralHeathBrownOccurrenceWords
open HBRightClosedDyadicRoles ActualHBDyadicProductWindow

/-- An original HB row contains actual ordered occurrences. Equal values
do not merge their positions, or remove any original group log. -/
structure OriginalGroupTuple where
  integer : ℕ
  row : ℕ
  factors : List ℕ
  mem : factors ∈ factorTuples (2 * (row + 1)) integer

def joined (gs : List OriginalGroupTuple) : List ℕ := (gs.map (·.factors)).flatten
def completeInteger (gs : List OriginalGroupTuple) : ℕ := (gs.map (·.integer)).prod

theorem joined_prod (gs : List OriginalGroupTuple) : (joined gs).prod = completeInteger gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      have hg := (factorTuples_spec _ _ g.factors g.mem).2.1
      simpa only [joined, completeInteger, List.map_cons, List.flatten_cons,
        List.prod_append, List.prod_cons, hg] using congrArg (g.integer * ·) ih

/-- Literal dyadic complete scale after selecting one HB occurrence and
dyadically regrouping ALL its complementary occurrences. b and c are fixed
block labels, before any source tuple is summed. -/
def localScale (b c : Block) : ℝ := (lower b : ℝ) * (lower c : ℝ)

theorem actual_occurrence_complete_window (gs : List OriginalGroupTuple)
    {p : ℕ} (hp : p ∈ joined gs) {b c : Block}
    (hb : Owns b p) (hc : Owns c (completeInteger gs / p)) :
    1 ≤ (lower b : ℝ) ∧ 1 ≤ (lower c : ℝ) ∧
      localScale b c ≤ (completeInteger gs : ℝ) ∧
      (completeInteger gs : ℝ) ≤ 4 * localScale b c := by
  have hd : p ∣ completeInteger gs := by rw [← joined_prod]; exact List.dvd_prod hp
  have hprod : p * (completeInteger gs / p) = completeInteger gs := Nat.mul_div_cancel' hd
  have hblo := (owns_bounds hb).1
  have hbhi := (owns_bounds hb).2
  have hclo := (owns_bounds hc).1
  have hchi := (owns_bounds hc).2
  have hlo := Nat.mul_le_mul hblo hclo
  have hhi := Nat.mul_le_mul hbhi hchi
  rw [hprod] at hlo hhi
  refine ⟨by exact_mod_cast (Nat.succ_le_iff.mpr (lower_pos b)),
    by exact_mod_cast (Nat.succ_le_iff.mpr (lower_pos c)), ?_, ?_⟩
  · dsimp only [localScale]
    exact_mod_cast hlo
  · have hh : completeInteger gs ≤ 4 * (lower b * lower c) := by nlinarith
    dsimp only [localScale]
    exact_mod_cast hh

/-- The original smooth complete-product trim and upper support transfer
to x with explicit constants. No bound on a residual quotient is used. -/
theorem actual_trimmed_complete_scale {N : ℕ} {C κ₀ : ℝ}
    (gs : List OriginalGroupTuple) {p : ℕ} (hp : p ∈ joined gs) {b c : Block}
    (hb : Owns b p) (hc : Owns c (completeInteger gs / p))
    (htrim : (N : ℝ) ^ (1 - κ₀) ≤ (completeInteger gs : ℝ))
    (hsupport : (completeInteger gs : ℝ) ≤ C * N) :
    (1 / 4 : ℝ) * (N : ℝ) ^ (1 - κ₀) ≤ localScale b c ∧
      localScale b c ≤ C * N := by
  have hw := actual_occurrence_complete_window gs hp hb hc
  exact ⟨by linarith [hw.2.2.2], hw.2.2.1.trans hsupport⟩

end
end ImbalancedChen.P5Z.OriginalHBCompleteProductScale

namespace ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors
open U1011OriginalFifteenMediumNumericGates

/-- Every monomial is increasing in each positive factor length. Thus
the lower dyadic lengths inherit the EXACT four strict gates; no 2Q
inflation or reserve expenditure occurs at this step. -/
theorem numeric_downward {N : ℕ} {x U A B C a b c s : ℝ}
    (hU : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (haA : a ≤ A) (hbB : b ≤ B) (hcC : c ≤ C)
    (hg : NumericGates N x U A B C s) : NumericGates N x U a b c s := by
  have hA : 0 ≤ A := ha.trans haA
  have hB : 0 ≤ B := hb.trans hbB
  have hC : 0 ≤ C := hc.trans hcC
  have hb5 : b ^ 5 ≤ B ^ 5 := pow_le_pow_left₀ hb hbB 5
  have hc2 : c ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hc hcC 2
  have hbR : b ^ (73 / 16 : ℝ) ≤ B ^ (73 / 16 : ℝ) :=
    Real.rpow_le_rpow hb hbB (by norm_num)
  have hcR : c ^ (39 / 16 : ℝ) ≤ C ^ (39 / 16 : ℝ) :=
    Real.rpow_le_rpow hc hcC (by norm_num)
  refine ⟨haA.trans_lt hg.1, ?_, ?_, ?_⟩
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hbB (sq_nonneg U)) hc2
      (sq_nonneg c) (mul_nonneg (sq_nonneg U) hB)).trans_lt hg.2.1
  · have hfirst : (N : ℝ) ^ (7 / 32 : ℝ) * U * a ≤ (N : ℝ) ^ (7 / 32 : ℝ) * U * A :=
      mul_le_mul_of_nonneg_left haA (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hU)
    exact (mul_le_mul (mul_le_mul hfirst hb5 (pow_nonneg hb 5)
      (by positivity)) hc2 (sq_nonneg c) (by positivity)).trans_lt hg.2.2.1
  · have hfirst : U ^ (23 / 16 : ℝ) * a ≤ U ^ (23 / 16 : ℝ) * A :=
      mul_le_mul_of_nonneg_left haA (Real.rpow_nonneg hU _)
    exact (mul_le_mul (mul_le_mul hfirst hbR (Real.rpow_nonneg hb _) (by positivity))
      hcR (Real.rpow_nonneg hc _) (by positivity)).trans_lt hg.2.2.2

end ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors

namespace ImbalancedChen.P5Z.ActualComputedWLocalScale

noncomputable section
open Classical Filter
open ImbalancedChen U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenNearCapBoxProfiles
open All16MarkedCommonFineSource All16MarkedFineScalarBudget All16ComputedWholeWordAssignment
open ActualCommonFineWEndpointInputs
open U1011OriginalFifteenMediumNumericGates UniqueHalfOpenDyadicFactors
open HBRightClosedDyadicRoles ActualHBDyadicProductWindow OriginalHBCompleteProductScale
open ActualInnerPerLabelGamma (gamma)
open SameWholeAssignmentPerLabel (attachedGamma)

/-- The original trimmed HB support supplies the complete scale. One
threshold works for every W owner and every active triple of lower dyadic
lengths of its exact marked coefficients. The rank bound pays the original
fine-mesh conditions uniformly. -/
theorem exists_actual_HB_W_dyadic_threshold
    (n R : ℕ) (eta : ℚ) (heta : 0 < eta) {C kappa kappa0 : ℝ}
    (hC : 0 < C) (hk0 : 0 < kappa) (hk : kappa ≤ sigma n eta / 200)
    (ht0 : 0 < kappa0) (ht : kappa0 < kappa / (4 * (1 + kappa))) :
    ∃ N0 m0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
    ∀ (gs : List OriginalGroupTuple) (p : ℕ) (b v : Block),
    p ∈ joined gs → Owns b p → Owns v (completeInteger gs / p) →
    (N : ℝ) ^ (1 - kappa0) ≤ (completeInteger gs : ℝ) →
    (completeInteger gs : ℝ) ≤ C * N →
    let x := localScale b v
    let U : ℝ := lower b
    x ^ (2 * zeta n eta) ≤ U → U ≤ x ^ (1 / 3 + zeta n eta / 2) →
    1 < x ∧ C⁻¹ * x ≤ N ∧ (N : ℝ) ≤ x ^ (1 + kappa) ∧
    ∀ (m r : ℕ) (rho epsilon : ℝ) (M : Set (ℝ × ℝ)) (k : Key n m r),
    m0 ≤ m → r ≤ R → WholeCell eta rho M k.1 k.2.1 k.2.2 →
    rho ≤ cellZeta n eta k.1 →
    U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) = wPolicy →
    epsilon ≤ (delta wPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) eta : ℝ) / 4 →
    let A := innerQuery x U (zeta n eta)
    let B := commonAlphabet N m
    let g := labelGroups n N m r eta A k
    let f₃ := attachedGamma B g.2.2 N (cellCap n N eta k.1) r
      ((N : ℝ) ^ rho) ((N : ℝ) ^ epsilon)
    NumericGates N x U (labelEndpoint N m g.1) (labelEndpoint N m g.2.1)
      ((N : ℝ) ^ epsilon * labelEndpoint N m g.2.2) (sigma n eta) ∧
    ∀ i1 i2 i3 q1 q2 q3 : ℕ,
      piece (gamma B g.1) i1 q1 ≠ 0 → piece (gamma B g.2.1) i2 q2 ≠ 0 →
      piece f₃ i3 q3 ≠ 0 →
      NumericGates N x U (length i1) (length i2) (length i3) (sigma n eta) := by
  obtain ⟨N0, hN0, hnum⟩ := exists_computed_W_medium_numeric_threshold n eta heta
    (by norm_num : (0 : ℝ) < 1 / 4) hC hk0 hk ht0 ht
  obtain ⟨m0, hmesh⟩ := Filter.eventually_atTop.mp
    (eventually_all_W_owner_mesh_costs n R eta heta)
  refine ⟨N0, m0, hN0, ?_⟩
  intro N hN gs p b v hp hb hv htrim hs x U hUlo hUhi
  have hw := actual_trimmed_complete_scale gs hp hb hv htrim hs
  obtain ⟨hx, hlo, hhi, hUs⟩ := hnum N hN x hw.1 hw.2
  obtain ⟨_, _, hWnum⟩ := hUs U hUlo hUhi
  refine ⟨hx, hlo, hhi, ?_⟩
  intro m r rho epsilon M k hm hr hcell hρ hW heps A B g f₃
  obtain ⟨hpad, hwidth⟩ := hmesh m hm k.1 hcell.tag hW
  have hg := hWnum m r rho epsilon M k hcell hW hpad (hwidth r hr) heps
  have hNN : 1 < N := (show 1 < N0 by omega).trans_le hN
  obtain ⟨hf1, hf2, hf3⟩ := whole_cell_computed_dyadic_factors
    hNN (βLevel := epsilon) k hcell hρ A
  refine ⟨hg, ?_⟩
  intro i1 i2 i3 q1 q2 q3 h1 h2 h3
  exact numeric_downward (Nat.cast_nonneg (lower b))
    (zero_le_one.trans (hf1.2.1 i1))
    (zero_le_one.trans (hf2.2.1 i2))
    (zero_le_one.trans (hf3.2.1 i3))
    (((hf1.2.2 i1 q1).2 h1).2.2.2)
    (((hf2.2.2 i2 q2).2 h2).2.2.2)
    (((hf3.2.2 i3 q3).2 h3).2.2.2) hg

end
end ImbalancedChen.P5Z.ActualComputedWLocalScale
