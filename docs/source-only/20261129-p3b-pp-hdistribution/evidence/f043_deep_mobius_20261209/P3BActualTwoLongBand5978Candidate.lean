import ImbalancedChen.P3BActualBrunEligibleRetainedModes

/-! CANDIDATE ONLY — namespace ambiguity corrected after the failed focused build.
Not accepted, not a production import. Exact existing two-long completion at
the single required physical band cap .5978. The former .6 declarations
are unchanged. No new analytic input. -/
namespace ImbalancedChen.P3BActualTwoLongBand5978
noncomputable section
open Classical Filter Finset Part3 P3BSharpTwoLongRough P3BSharpTwoLongMellin
open scoped BigOperators Topology
open BrunScalarBounds

theorem eventually_twoLongJointSignedError_logAccuracy_band5978
    (A K : ℕ) (C : ℝ) (hC : 0 ≤ C)
    {s : ℝ} (hs : s < 1033/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℂ)
      (L H M V z : ℕ) (S P : Finset ℕ) (alpha f g : ℕ → ℂ),
      Q ⊆ Ioc 0 (Nat.floor ((N : ℝ)^(5978/10000 : ℝ))) →
      (∀ q ∈ Q, N.Coprime q) → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
      1 ≤ z → (z : ℝ) ≤ (N : ℝ) ^ (2 / (Real.log (Real.log N))^3) →
      (∀ p ∈ P, p.Prime ∧ p ≤ z) →
      (∀ n ∈ Ioc L H, ‖f n‖ ≤ 1) →
      (∀ n ∈ Ioc M V, ‖g n‖ ≤ 1) →
      intervalVariation L H f * intervalVariation M V g ≤ C * Real.log (N : ℝ)^K →
      (∑ m ∈ S, ‖alpha m‖) ≤ (N : ℝ)^s →
      (∑ m ∈ S, ‖alpha m‖) * (H : ℝ) * (V : ℝ) ≤ C * (N : ℝ) * Real.log (N : ℝ)^K →
      ‖twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho
        (fun m n v => alpha m * f n * g v *
          ((brunRoughIndicator P n * brunRoughIndicator P v : ℤ) : ℂ))‖ ≤
          (N : ℝ) / Real.log (N : ℝ)^A := by
  obtain ⟨Cw, _, hW⟩ := exists_eventually_prime_harmonic_le_logLog
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

  let eta : ℝ := (1033/10000 - s)/4
  have heta : 0 < eta := by dsimp [eta]; linarith
  let power : ℝ := s + 2*eta + 8967/10000
  have hpower : 0 < 1 - power := by dsimp [power, eta]; linarith
  filter_upwards [ht.eventually hW,
    ht.eventually (eventually_brun_support_le_rpow eta heta),
    ht.eventually (eventually_brun_factorial_logAccuracy ((A+K+2 : ℕ) : ℝ) Cw),
    ht.eventually (Part3.BrunScalarBounds.eventually_const_mul_log_rpow_le_rpow (512*(C+2)) ((A+K+5 : ℕ) : ℝ)
      (1 - power) hpower),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (128*C)),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2),
    eventually_ge_atTop (2 : ℕ)] with N hW hZ hFact hPower hPay hLog hLL hN
  intro Q rho L H M V z S P alpha f g hQ hCoprime hCoeff hz hzx hP hf hg hVar hJ hHV
  let x : ℝ := N
  let l := Real.log x
  let h := brunRank x
  let R := Nat.floor (x ^ (5978/10000 : ℝ))
  let J := ∑ m ∈ S, ‖alpha m‖
  let E := 1 / l ^ (A+K+2)
  have hx1 : 1 ≤ x := by
    change (1:ℝ) ≤ (N:ℝ)
    exact_mod_cast (show 1 ≤ N by omega)
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hl1 : 1 ≤ l := hLog
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hLL' : 2 ≤ Real.log (Real.log x) := hLL
  have hexp : 2 / (Real.log (Real.log x))^3 ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hLL' 3
    linarith
  have hzx' : (z : ℝ) ≤ x := hzx.trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 hexp).trans_eq (Real.rpow_one x))
  have hWP : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ Cw * Real.log (Real.log x) := by
    apply hW
    intro p hp
    obtain ⟨hp', hpz⟩ := hP p hp
    exact AnalyticNumberTheory.Mertens.mem_primesUpTo.mpr ⟨hp', hpz.trans
      ((Nat.le_floor_iff hx.le).mpr hzx')⟩
  have hE : (∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial ≤ E := by
    have h0 := hFact _ (sum_nonneg fun _ _ => by positivity) hWP
    rw [Real.rpow_neg hl.le, Real.rpow_natCast, ← one_div] at h0
    exact h0
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ 1 := by
    exact div_le_one_of_le₀ (one_le_pow₀ hl1) (by positivity)
  have hZ1 : (z : ℝ)^(h+1) ≤ x^eta := by
    simpa only [Nat.cast_pow] using hZ z hzx
  have hZ0 : (z : ℝ)^h ≤ x^eta :=
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr hz) (Nat.le_succ h)).trans hZ1
  have hR1 : (1 : ℝ) ≤ R := by
    exact_mod_cast (Nat.le_floor (show ((1 : ℕ):ℝ) ≤ x ^ (5978/10000 : ℝ) by
      simpa using Real.one_le_rpow hx1 (by norm_num)))
  have hR : (R : ℝ) ≤ x^(5978/10000 : ℝ) := by
    exact Nat.floor_le (by positivity)
  have hRx : (R : ℝ) ≤ x := hR.trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (5978/10000:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one x))
  have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hlogR : 1+Real.log R ≤ 2*l := by
    have h0 := Real.log_le_log (zero_lt_one.trans_le hR1) hRx
    linarith only [h0, hl1]
  have hRpow : (R : ℝ)*Real.sqrt R ≤ x^(8967/10000 : ℝ) := by
    calc
      _ ≤ x^(5978/10000:ℝ) * Real.sqrt (x^(5978/10000:ℝ)) :=
        mul_le_mul hR (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
        norm_num
  have hCompletion : 8 * (R : ℝ) * Real.sqrt R * (1+Real.log R)^5 ≤
      256 * x^(8967/10000:ℝ) * l^5 := by
    calc
      _ = 8*((R:ℝ)*Real.sqrt R)*(1+Real.log R)^5 := by ring
      _ ≤ 8*x^(8967/10000:ℝ)*(2*l)^5 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRpow (by norm_num))
          (pow_le_pow_left₀ (by linarith only [hlogR0]) hlogR 5) (by positivity) (by positivity)
      _ = _ := by ring
  let F := intervalVariation L H f * intervalVariation M V g * ((z:ℝ)^h)^2 +
    2 * ((z:ℝ)^(h+1))^2
  have hF0 : 0 ≤ F := by
    dsimp [F]
    exact add_nonneg (mul_nonneg (mul_nonneg (intervalVariation_nonneg _ _ _)
      (intervalVariation_nonneg _ _ _)) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hF : F ≤ (C+2)*l^K*(x^eta)^2 := by
    calc
      _ ≤ C*l^K*(x^eta)^2 + 2*(x^eta)^2 := by
        dsimp [F]
        exact add_le_add
          (mul_le_mul hVar (pow_le_pow_left₀ (by positivity) hZ0 2) (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hZ1 2) (by norm_num))
      _ = (C*l^K+2)*(x^eta)^2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h0 : 1 ≤ l^K := one_le_pow₀ hl1
        nlinarith only [h0]
  have hFirst : J * (F * (8*(R:ℝ)*Real.sqrt R*(1+Real.log R)^5)) ≤
      256*(C+2)*l^(K+5)*x^power := by
    calc
      _ ≤ x^s*(((C+2)*l^K*(x^eta)^2)*(256*x^(8967/10000:ℝ)*l^5)) :=
        mul_le_mul hJ (mul_le_mul hF hCompletion (by positivity) (by positivity))
          (mul_nonneg hF0 (by positivity)) (by positivity)
      _ = 256*(C+2)*l^(K+5)*(x^s*(x^eta)^2*x^(8967/10000:ℝ)) := by
        rw [pow_add]
        ring
      _ = _ := by
        have hZpow : (x^eta)^2 = x^(2*eta) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
          congr 1
          ring
        rw [hZpow, ← Real.rpow_add hx, ← Real.rpow_add hx]
  have hFirstPay : 256*(C+2)*l^(K+5)*x^power ≤ (x/l^A)/2 := by
    have h0 : 512*(C+2)*l^(A+K+5) ≤ x^(1-power) := by
      simpa only [Real.rpow_natCast] using hPower
    have h1 := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ x^power)
    rw [← Real.rpow_add hx] at h1
    rw [sub_add_cancel, Real.rpow_one] at h1
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_div_iff₀ (pow_pos hl A)).mpr
    calc
      _ = (512*(C+2)*l^(A+K+5))*x^power := by
        simp only [pow_add]
        ring
      _ ≤ _ := h1
  have hMean : J * (16*(H:ℝ)*(V:ℝ)*E*(1+E)*(1+Real.log R)) ≤
      (x/l^A)/2 := by
    calc
      _ = 16*(J*(H:ℝ)*(V:ℝ))*E*(1+E)*(1+Real.log R) := by ring
      _ ≤ 16*(J*(H:ℝ)*(V:ℝ))*E*2*(2*l) := by
        gcongr
        linarith only [hE1]
      _ = 64*(J*(H:ℝ)*(V:ℝ))*E*l := by ring
      _ ≤ 64*(C*x*l^K)*E*l := by
        gcongr
      _ = (64*C/l)*(x/l^A) := by
        dsimp [E]
        simp only [pow_add]
        field_simp
      _ ≤ (1/2)*(x/l^A) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀ hl).mpr (by linarith only [hPay])
      _ = _ := by ring
  have hRnat : 1 ≤ R := by exact_mod_cast hR1
  have hBase := norm_twoLongJointSignedError_Ioc_rough_le N R L H M V z h Q S P
    rho alpha f g hRnat hQ hCoprime hCoeff hz hP (brunRank_even x) hf hg hE
  refine hBase.trans ?_
  change J * (F * (8*(R:ℝ)*Real.sqrt R*(1+Real.log R)^5) +
    16*(H:ℝ)*(V:ℝ)*E*(1+E)*(1+Real.log R)) ≤ x/l^A
  rw [mul_add]
  exact (add_le_add (hFirst.trans hFirstPay) hMean).trans_eq (by ring)

end
end ImbalancedChen.P3BActualTwoLongBand5978

namespace ImbalancedChen.P3BActualTwoLongBand5978
noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators Topology
open P3BActualTwoLongProfile P3BActualTwoLongFibres P3BActualTwoLongMass
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion
open P3BActualSmoothRoughCutoff P3BActualSmoothCarrierWidening
open P3BActualSmoothNoMediumGeometry P3BActualSmoothNoMediumReserves
open P3BActualNoMediumSelectedSupport P3BActualAttachedCoarseCap
open P3BSharpTwoLongReserve P3BSharpTwoLongMellin P3BActualMediumRoleProfile
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition
open AnalyticNumberTheory.Mertens
open private weighted_nonzero_parts arithmetic_nonzero_rows chartRoughness_nonneg from ImbalancedChen.P3BActualSmoothCarrierWidening
open private twoLongProductError_eq_sum_kernel from ImbalancedChen.Part3TwoLongBrunComparison

open Part3.BrunScalarBounds
open private dyadic_of_lower_gt_one jointError_scale from ImbalancedChen.P3BActualNoMediumRetainedModes

def band5978Eligible (N : ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) : Prop :=
  ∃ (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length),
    1 < lower (pair.1[i₀.val]'i₀.isLt) ∧
    1 < lower (pair.2[i₁.val]'i₁.isLt) ∧
    ((roles (order 0).val)[i₀.val]? = some Role.one ∨
      (roles (order 0).val)[i₀.val]? = some Role.logarithm) ∧
    ((roles (order 1).val)[i₁.val]? = some Role.one ∨
      (roles (order 1).val)[i₁.val]? = some Role.logarithm) ∧
    ((((pair.1.eraseIdx i₀.val).map lower).prod : ℕ):ℝ) *
      ((((pair.2.eraseIdx i₁.val).map lower).prod : ℕ):ℝ) ≤ (N:ℝ)^(102/1000:ℝ)

set_option maxHeartbeats 1600000 in
/-- Apply the original two-integer Brun estimate to the actual occupied
block pair, including medium-owner pairs that satisfy the direct short
product and role test. -/
theorem eventually_occupied_band5978_retainedMode_logAccuracy
    (K A : ℕ) {b kappa width alpha a zeta : ℝ}
    (hb : 0<b) (hwidth : 0<width) (hzeta : 0<zeta)
    (hshort : 18*zeta<a) (hgapExponent : a<alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-alpha)
    :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℂ),
      Q ⊆ Ioc 0 (Nat.floor ((N : ℝ)^(5978/10000 : ℝ))) →
      (∀ q ∈ Q, N.Coprime q) → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
        (pair : List Block × List Block),
        pair∈blockPairBank N order →
        (∃ t : Fin 2 → Fin (N+1), blockPairWeight K b kappa width N j order pair t ≠ 0) →
        band5978Eligible N order pair →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1+Real.log (N:ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N rho
            (modeBlockMass K N j order pair xi)‖ ≤ (N:ℝ)/Real.log (N:ℝ)^A := by
  have ha : 0<a := by linarith only [hzeta,hshort]
  have hgapA : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-a := by linarith only [hgap,hgapExponent]
  let C : ℝ := 36*Real.exp width*2^10+(2+4*Real.pi)^2
  have hC : 0≤C := by dsimp [C]; positivity
  have ht : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Part3.BrunScalarBounds.eventually_const_mul_log_rpow_le_rpow (9*2^10) 10 (1/2000) (by norm_num)),
    eventually_modeBlockError_eq_twoLongJointSignedError K hb hwidth ha hgapA,
    eventually_occupied_chartRoughness_brun_budget K hb ha hwidth hgapA,
    eventually_twoLongJointSignedError_logAccuracy_band5978 (A+3) 10 C hC
      (by norm_num : (41/400:ℝ) < 1033/10000),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    eventually_ge_atTop (2:ℕ)] with N hPay hEq hRough hReserve hLog hN
  intro Q rho hQ hCoprime hCoeff j order pair hBank hOcc hBranch xi hXi
  obtain ⟨t, hOcc⟩ := hOcc
  obtain ⟨i₀,i₁,hLong₀,hLong₁,hr0,hr1,hProduct⟩ := hBranch
  obtain ⟨hBank₀,hBank₁⟩ := mem_product.mp hBank
  have h₀ := (blockWords_spec N _ pair.1 hBank₀).1
  have h₁ := (blockWords_spec N _ pair.2 hBank₁).1
  let r₀ := (roles (order 0).val)[i₀.val]'(by rw [roles_length,←h₀]; exact i₀.isLt)
  let r₁ := (roles (order 1).val)[i₁.val]'(by rw [roles_length,←h₁]; exact i₁.isLt)
  have hr₀ : r₀=.one ∨ r₀=.logarithm := by
    have hh : i₀.val < (roles (order 0).val).length := by rw [roles_length,←h₀]; exact i₀.isLt
    simpa only [List.getElem?_eq_getElem hh, Option.some.injEq, r₀] using hr0
  have hr₁ : r₁=.one ∨ r₁=.logarithm := by
    have hh : i₁.val < (roles (order 1).val).length := by rw [roles_length,←h₁]; exact i₁.isLt
    simpa only [List.getElem?_eq_getElem hh, Option.some.injEq, r₁] using hr1
  obtain ⟨k₀,hb₀,hU₀⟩ := dyadic_of_lower_gt_one _ (by exact_mod_cast hLong₀)
  obtain ⟨k₁,hb₁,hU₁⟩ := dyadic_of_lower_gt_one _ (by exact_mod_cast hLong₁)
  obtain ⟨hChart,hArith⟩ := weighted_nonzero_parts hOcc
  obtain ⟨hR₀,hR₁⟩ := arithmetic_nonzero_rows hArith
  have hz : 0≤chartRoughness K j := chartRoughness_nonneg K j
  have hcap₀ : 2^k₀≤N := by
    have hh := (actual_block_product_window hz hR₀).2.2.2 _ (List.getElem_mem i₀.isLt)
    rw [hb₀] at hh
    exact hh.trans (Nat.le_of_lt_succ (t 0).isLt)
  have hcap₁ : 2^k₁≤N := by
    have hh := (actual_block_product_window hz hR₁).2.2.2 _ (List.getElem_mem i₁.isLt)
    rw [hb₁] at hh
    exact hh.trans (Nat.le_of_lt_succ (t 1).isLt)
  let z := chartRoughness K j
  let y (i:Fin 2) := (2*(2:ℝ)^j i)^(1/3:ℝ)
  let eta₀ := modeFrequency xi 0
  let eta₁ := modeFrequency xi 1
  let P := primesUpTo (Nat.floor z)
  let S := Icc 1 (N*N)
  let c := selectedShortCoefficient z (y 0) eta₀ (order 0) pair.1 i₀
  let d := selectedShortCoefficient z (y 1) eta₁ (order 1) pair.2 i₁
  let w := shortPairCoefficient N c d
  let f := longProfile k₀ r₀ eta₀
  let g := longProfile k₁ r₁ eta₁
  let f' := selectedLongCoefficient z (y 0) eta₀ (order 0) pair.1 h₀ i₀
  let g' := selectedLongCoefficient z (y 1) eta₁ (order 1) pair.2 h₁ i₁
  let s₀ := roleScalar ((2^k₀:ℕ):ℝ) r₀
  let s₁ := roleScalar ((2^k₁:ℕ):ℝ) r₁
  let L : ℕ := 2^k₀
  let H : ℕ := 2^(k₀+1)
  let M : ℕ := 2^k₁
  let V : ℕ := 2^(k₁+1)
  let J := ∑ m∈S, ‖w m‖
  let l := Real.log (N:ℝ)
  have hl1 : 1≤l := by linarith only [hLog]
  have hl : 0<l := zero_lt_one.trans_le hl1
  have h2l : 1+l≤2*l := by linarith only [hl1]
  have hfreq (i:Fin 2) : |modeFrequency xi i| ≤ 4*Real.pi*l := by
    calc
      _ ≤ 2*Real.pi*‖xi‖ := modeFrequency_abs_le xi i
      _ ≤ 2*Real.pi*(1+l) := mul_le_mul_of_nonneg_left hXi (by positivity)
      _ ≤ 2*Real.pi*(2*l) := mul_le_mul_of_nonneg_left h2l (by positivity)
      _ = _ := by ring
  have hvar₀ : intervalVariation L H f ≤ (2+4*Real.pi)*l := by
    refine (longProfile_intervalVariation_le k₀ r₀ eta₀ hU₀).trans ?_
    calc
      _ ≤ 2+4*Real.pi*l := add_le_add le_rfl (hfreq 0)
      _ ≤ _ := by nlinarith only [hl1]
  have hvar₁ : intervalVariation M V g ≤ (2+4*Real.pi)*l := by
    refine (longProfile_intervalVariation_le k₁ r₁ eta₁ hU₁).trans ?_
    calc
      _ ≤ 2+4*Real.pi*l := add_le_add le_rfl (hfreq 1)
      _ ≤ _ := by nlinarith only [hl1]
  have hVar : intervalVariation L H f*intervalVariation M V g ≤ C*l^10 := by
    calc
      _ ≤ ((2+4*Real.pi)*l)*((2+4*Real.pi)*l) :=
        mul_le_mul hvar₀ hvar₁ (intervalVariation_nonneg _ _ _) (by positivity)
      _ = (2+4*Real.pi)^2*l^2 := by ring
      _ ≤ C*l^10 := mul_le_mul (by dsimp [C]; exact le_add_of_nonneg_left (by positivity)) (pow_le_pow_right₀ hl1 (by norm_num)) (by positivity) hC
  have hJ : J≤(N:ℝ)^(41/400:ℝ) := by
    have hh := selected_shortPair_mass_le N z (y 0) (y 1) eta₀ eta₁
      (order 0) (order 1) pair.1 pair.2 h₀ h₁ i₀ i₁
    have hPay' : (9*2^10:ℝ)*l^10 ≤ (N:ℝ)^(1/2000:ℝ) := by
      rw [show Real.log (N:ℝ)^(10:ℝ) = Real.log (N:ℝ)^(10:ℕ) from Real.rpow_natCast _ 10] at hPay
      exact hPay
    have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    let U : ℝ := ((pair.1.eraseIdx i₀.val).map lower).prod
    let V' : ℝ := ((pair.2.eraseIdx i₁.val).map lower).prod
    calc
      _ ≤ 9*(1+l)^10*U*V' := hh
      _ = (9*(1+l)^10)*(U*V') := by ring
      _ ≤ (9*(2*l)^10)*(N:ℝ)^(102/1000:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2l 10) (by norm_num))
          hProduct (by positivity : 0 ≤ U*V') (by positivity)
      _ = ((9*2^10:ℝ)*l^10)*(N:ℝ)^(102/1000:ℝ) := by ring
      _ ≤ (N:ℝ)^(1/2000:ℝ)*(N:ℝ)^(102/1000:ℝ) :=
        mul_le_mul_of_nonneg_right hPay' (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hHV : J*(H:ℝ)*(V:ℝ)≤C*(N:ℝ)*l^10 := by
    have hh := occupied_shortPair_joint_mass_le K N hN hwidth j order pair t hOcc h₀ h₁ i₀ i₁ eta₀ eta₁
    dsimp only at hh
    rw [hb₀,hb₁] at hh
    have hH : (H:ℝ)=2*((2^k₀:ℕ):ℝ) := by simp [H,pow_succ,mul_comm]
    have hV : (V:ℝ)=2*((2^k₁:ℕ):ℝ) := by simp [V,pow_succ,mul_comm]
    calc
      _ ≤ 36*Real.exp width*(N:ℝ)*(1+l)^10 := by
        rw [hH,hV]
        exact hh
      _ ≤ 36*Real.exp width*(N:ℝ)*(2*l)^10 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2l _) (by positivity)
      _ = (36*Real.exp width*2^10)*(N:ℝ)*l^10 := by ring
      _ ≤ _ := by
        gcongr
        dsimp [C]
        linarith only [sq_nonneg (2+4*Real.pi)]
  obtain ⟨hz1,hzcap⟩ := hRough j t hChart
  have hP : ∀ p∈P, p.Prime ∧ p≤Nat.floor z := fun p hp => mem_primesUpTo.mp hp
  have hF := longProfile_norm_le_one k₀ r₀ eta₀ hU₀
  have hG := longProfile_norm_le_one k₁ r₁ eta₁ hU₁
  let v (m n k:ℕ) : ℂ := w m * f n * g k *
    ((brunRoughIndicator P n * brunRoughIndicator P k:ℤ):ℂ)
  have hRes : ‖twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho v‖ ≤ (N:ℝ)/l^(A+3) :=
    hReserve Q rho L H M V (Nat.floor z) S P w f g hQ hCoprime hCoeff hz1 hzcap hP hF hG hVar hJ hHV
  have hf (n:ℕ) (hn:n∈Ioc L H) : f' n=(s₀:ℂ)*f n*(brunRoughIndicator P n:ℂ) :=
    selectedLongCoefficient_eq_profile z (y 0) eta₀ hz (order 0) pair.1 h₀ i₀ k₀ hb₀ hU₀ r₀ rfl hr₀ n hn
  have hg (n:ℕ) (hn:n∈Ioc M V) : g' n=(s₁:ℂ)*g n*(brunRoughIndicator P n:ℂ) :=
    selectedLongCoefficient_eq_profile z (y 1) eta₁ hz (order 1) pair.2 h₁ i₁ k₁ hb₁ hU₁ r₁ rfl hr₁ n hn
  have hscale : twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho
    (fun m n k => w m * (f' n*g' k)) =
      ((s₀:ℂ)*(s₁:ℂ))*twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho v := by
    apply jointError_scale
    intro m hm n hn k hk
    rw [hf n hn,hg k hk]
    dsimp only [v]
    push_cast
    ring
  have hEq' := hEq j order pair t hOcc h₀ h₁ i₀ i₁ xi Q rho
  dsimp only at hEq'
  rw [hb₀,hb₁] at hEq'
  change finiteProductSignedError (widenedCarrier width N) Q N rho (modeBlockMass K N j order pair xi) =
    centerPhase j xi * twoLongJointSignedError Q S (Ioc L H) (Ioc M V) N rho
      (fun m n k => w m * (f' n*g' k)) at hEq'
  rw [hscale] at hEq'
  rw [hEq',norm_mul,norm_mul,norm_mul]
  have hPhase : ‖centerPhase j xi‖=1 := Complex.norm_exp_ofReal_mul_I _
  rw [hPhase,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (roleScalar_pos hU₀ r₀),abs_of_pos (roleScalar_pos hU₁ r₁)]
  have hS₀ := longRoleScalar_le_log N k₀ r₀ hU₀ hcap₀ hl1
  have hS₁ := longRoleScalar_le_log N k₁ r₁ hU₁ hcap₁ hl1
  calc
    _ ≤ ((2*l)*(2*l))*((N:ℝ)/l^(A+3)) :=
      mul_le_mul (mul_le_mul hS₀ hS₁ (roleScalar_pos hU₁ r₁).le (by positivity)) hRes (norm_nonneg _) (by positivity)
    _ = (4/l)*((N:ℝ)/l^A) := by rw [pow_add]; field_simp; ring
    _ ≤ _ := by
      have h4 : 4/l≤1 := (div_le_one hl).mpr hLog
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h4 (by positivity : 0≤(N:ℝ)/l^A)


end
end ImbalancedChen.P3BActualTwoLongBand5978

#print axioms ImbalancedChen.P3BActualTwoLongBand5978.eventually_twoLongJointSignedError_logAccuracy_band5978
#print axioms ImbalancedChen.P3BActualTwoLongBand5978.eventually_occupied_band5978_retainedMode_logAccuracy
