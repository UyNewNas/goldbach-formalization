import ImbalancedChen.P5OriginalOrdinaryWholeAtomMediumGates
import ImbalancedChen.P5OriginalWWholeAtomGroups

namespace ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates
noncomputable section
open Classical Filter
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open U1011OriginalSixteenNearCapCommonSmallParameters (kappaMax)
open OriginalNearCapRealEndpointGeometry
open U1011OriginalFifteenMediumNumericGates OriginalCommonBetaActualParameters
open OriginalWWholeAtomGroups
open ImbalancedChen.Part3.ActualWThreeCapacityRun (wp)
open ImbalancedChen.Part3.ActualWSameKeyMonomials (Monomials)
open ImbalancedChen.Part3.ActualWSmallThirdAttachment (third_attachment_monomials)
open SelectedRealWholeAtomGroups (weight)

open private eventually_whole_power_in_chart whole_numeric_of_local_reserves from ImbalancedChen.P5OriginalOrdinaryWholeAtomMediumGates

def betaEndpointFactors {r : ℕ} (N : ℕ) (B : Box) (eta : ℚ)
    (u : LogFour) (v : Fin r → ℝ) (A ell : ℝ) : ℝ × ℝ × ℝ :=
  let out := OriginalWWholeAtomGroups.groups N B eta u v A
  let w := weight N u v
  (wp w out.left, wp w out.middle, (N : ℝ) ^ ell * wp w out.right)

/-- The original W16 fixed whole-box groups with the full common beta
endpoint satisfy the same four strict numerical Medium gates. Endpoint
ordering and rough-slot coverage are retained as explicit inputs. -/
theorem exists_actual_W_whole_box_medium_threshold
    (n : ℕ) (eta : ℚ) (heta : 0 < eta) (nu0 epsilon : ℝ)
    (hnu : 0 < nu0) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu0)
    {c C kappa kappa0 : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hk0 : 0 < kappa) (hk : kappa ≤ sigma n eta / 200)
    (ht0 : 0 < kappa0) (ht : kappa0 < kappa / (4 * (1 + kappa))) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ x : ℝ,
      c * (N : ℝ) ^ (1 - kappa0) ≤ x → x ≤ C * N →
      1 < x ∧ C⁻¹ * x ≤ N ∧ (N : ℝ) ≤ x ^ (1 + kappa) ∧
      ∀ U : ℝ, x ^ (2 * zeta n eta) ≤ U → U ≤ x ^ (1 / 3 + zeta n eta / 2) →
      ∀ (j : Grid n), j ∈ selectedCells n → boxPolicy (gridBox n j) = wPolicy →
      ∀ (u : LogFour), (∀ i, ((gridBox n j).lo i : ℝ) ≤ u i) →
        (∀ i, u i ≤ ((gridBox n j).hi i : ℝ) + endpointPadding wPolicy (gridBox n j) eta) →
      0 ≤ u 2 → u 1 ≤ u 0 → u 3 ≤ u 2 →
      ∀ {r : ℕ} (v : Fin r → ℝ), (∀ i, 0 ≤ v i) → Antitone v → (∀ i, v i ≤ u 2) →
      ∀ roughWidth : ℝ, roughWidth ≤ (delta wPolicy (gridBox n j) eta : ℝ) →
        (∀ i : Fin r, Even i.val → PresievedRoughSlotAffineGates.cube v i <
          (physicalResidual wPolicy (gridBox n j) eta : ℝ) + roughWidth) →
      let abc := betaEndpointFactors N (gridBox n j) eta u v
        (innerQuery x U (zeta n eta)) (nu0 * epsilon)
      1 ≤ abc.1 ∧ 1 ≤ abc.2.1 ∧ 1 ≤ abc.2.2 ∧ NumericGates N x U abc.1 abc.2.1 abc.2.2 (sigma n eta) := by
  obtain ⟨hz0, hzhi, _, _⟩ := analytic_choice_bounds n eta heta
  let z := zeta n eta
  have hz : 0 < z := hz0
  have hzu : z ≤ 1 / 128 := hzhi
  have hkz : kappa ≤ z / 400000 := by dsimp [sigma] at hk; dsimp [z]; linarith
  have hfrac : kappa / (4 * (1 + kappa)) ≤ kappa / 4 :=
    div_le_div_of_nonneg_left hk0.le (by norm_num) (by linarith)
  have htiny : kappa0 < z / 1000000 := by linarith [ht.trans_le hfrac]
  have htprod := mul_pos ht0 hz
  have hg1 : 1 - 4 * z < (1 - kappa0) * (1 - 3 * z) := by nlinarith
  have hg2 : 2 - 4 * z < (1 - kappa0) * (2 - 3 * z) := by nlinarith
  obtain ⟨N1, hN1, hnative⟩ := exists_original15_medium_numeric_threshold n eta heta hc hC hk0 hk ht0 ht
  have hpay1 := eventually_whole_power_in_chart hc (by linarith : 0 ≤ 1 - 3 * z) hg1
  have hpay2 := eventually_whole_power_in_chart hc (by linarith : 0 ≤ 2 - 3 * z) hg2
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hpay1.and hpay2)
  refine ⟨max N1 N2, hN1.trans (le_max_left _ _), ?_⟩
  intro N hN x hlow hupp
  have hNN : 1 < N := lt_of_lt_of_le (by omega : 1 < N1) ((le_max_left _ _).trans hN)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hNN
  have hNp : (0 : ℝ) < N := zero_lt_one.trans hNr
  obtain ⟨hx, hlo, hhi, hquery⟩ := hnative N ((le_max_left _ _).trans hN) x hlow hupp
  have hpays := hN2 N ((le_max_right _ _).trans hN)
  refine ⟨hx, hlo, hhi, ?_⟩
  intro U hUlo hUhi j hj hp u hulo huhi hu2 hu10 hu32 r v hv0 hvanti hvlate roughWidth hrw hcubes
  let B := gridBox n j
  let A := innerQuery x U z
  let d := (delta wPolicy B eta : ℝ)
  have hUp : 0 < U := (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le hUlo
  obtain ⟨hA1, hAupper, _⟩ := hquery U hUlo hUhi
  have hAp : 0 < A := zero_lt_one.trans_le hA1
  have hcert := (boxPolicy_certificate B ((mem_selectedCells j).mp hj)).2
  change wholeBoxEligibleTest (boxPolicy (gridBox n j)) B = true at hcert
  rw [hp] at hcert
  have hcommon : (kappaMax n eta : ℝ) ≤ d / 64 := by
    have hh := U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_cell eta j hj
    dsimp only [U1011OriginalSixteenNearCapCommonSmallParameters.cellDelta] at hh
    rw [hp] at hh
    dsimp [d, B]
    exact_mod_cast hh
  have hzdelta : 1024 * z ≤ d := by dsimp [z, zeta]; linarith
  have hellMin : (U1011OriginalSixteenNearCapCommonSmallParameters.ellMax n eta : ℝ) ≤ d / 2 := by
    have hh := U1011OriginalSixteenNearCapCommonSmallParameters.ellMax_le_cell eta j hj
    dsimp only [U1011OriginalSixteenNearCapCommonSmallParameters.cellDelta] at hh
    rw [hp] at hh
    dsimp [d, B]
    exact_mod_cast hh
  have heEll : epsilon ≤ (U1011OriginalSixteenNearCapCommonSmallParameters.ellMax n eta : ℝ) / (4 * nu0) :=
    heBudget.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hell : nu0 * epsilon ≤ d / 8 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 4 * nu0)).mp heEll
    nlinarith
  have hdpos : 0 < d := by linarith
  let out := OriginalWWholeAtomGroups.groups N B eta u v A
  let w := weight N u v
  let a := wp w out.left
  let b := wp w out.middle
  let c' := wp w out.right
  obtain ⟨_, _, ha, hb, hcp, haA, h1, h2, h3⟩ :=
    actual_W_whole_atom_monomials hNN B eta (gridBox_valid n j)
      (gridBox_lower_positive n j 3) hcert heta u hulo huhi hu2 hu10 hu32
      v hv0 hvanti hvlate roughWidth hrw hcubes A hA1 hAupper
  have hm : Monomials (N : ℝ) d A a b c' := ⟨h1, h2, h3⟩
  have hbeta := third_attachment_monomials hNr hAp ha hb hcp
    (Real.rpow_pos_of_pos hNp (nu0 * epsilon)) (le_refl _) (show nu0 * epsilon ≤ d by linarith) hm
  let abc := betaEndpointFactors N B eta u v A (nu0 * epsilon)
  have hm1 : A ^ 2 * abc.2.1 * abc.2.2 ^ 2 ≤ x ^ (1 - 3 * z) :=
    (hbeta.1.trans (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith))).trans (hpays.1 x hlow)
  have hm2 : (N : ℝ) ^ (7 / 32 : ℝ) * A * abc.1 * abc.2.1 ^ 5 * abc.2.2 ^ 2 ≤ x ^ (2 - 3 * z) :=
    (hbeta.2.1.trans (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith))).trans (hpays.2 x hlow)
  have hm3 : (A * abc.2.2 / abc.2.1) ^ (7 / 16 : ℝ) * A * abc.1 * abc.2.1 ^ 5 * abc.2.2 ^ 2 ≤ x ^ (2 - 3 * z) :=
    (hbeta.2.2.trans (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith))).trans (hpays.2 x hlow)
  have hu0 : ∀ i, 0 ≤ u i := by
    intro i
    have hh : (0 : ℝ) < (B.lo i : ℝ) := by exact_mod_cast gridBox_lower_positive n j i
    exact hh.le.trans (hulo i)
  have hw (i : Fin 4 ⊕ Fin r) : 1 ≤ w i := by
    cases i with
    | inl i => exact Real.one_le_rpow hNr.le (hu0 i)
    | inr i => exact Real.one_le_rpow hNr.le (hv0 i)
  have hprod (l : List (Fin 4 ⊕ Fin r)) : 1 ≤ wp w l := by
    induction l with
    | nil => simp [wp]
    | cons i l ih =>
      change 1 ≤ w i * wp w l
      exact (by simpa only [one_mul] using
        (mul_le_mul (hw i) ih zero_le_one (zero_le_one.trans (hw i))))
  have ha1 : 1 ≤ a := hprod _
  have hb1 : 1 ≤ b := hprod _
  have hc1 : 1 ≤ c' := hprod _
  have hbeta1 : (1 : ℝ) ≤ (N : ℝ) ^ (nu0 * epsilon) := Real.one_le_rpow hNr.le (mul_pos hnu heps).le
  have hlast1 : 1 ≤ abc.2.2 := by
    change 1 ≤ (N : ℝ) ^ (nu0 * epsilon) * c'
    simpa only [one_mul] using mul_le_mul hbeta1 hc1 zero_le_one (zero_le_one.trans hbeta1)
  exact ⟨ha1, hb1, hlast1, whole_numeric_of_local_reserves hNp hx hz hUp rfl
    ha hb (mul_pos (Real.rpow_pos_of_pos hNp _) hcp) haA hm1 hm2 hm3⟩

end
end ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates
