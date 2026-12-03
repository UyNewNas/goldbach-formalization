import ImbalancedChen.P3BActualTwoLongProfile
import ImbalancedChen.P3BActualAttachedCoarseCap
import Batteries.Tactic.OpenPrivate

/-! The occupied no-medium retained modes with the fixed signed
carrier at arbitrary logarithmic accuracy. -/
namespace ImbalancedChen.P3BActualNoMediumRetainedModes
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

private theorem role_zip_mem (o : Fin 3) (row : List Block)
    (hlen : row.length=2*(o.val+1)) (i : Fin row.length) :
    ((roles o.val)[i.val]'(by rw [roles_length,←hlen]; exact i.isLt), row[i.val]'i.isLt) ∈
      (roles o.val).zip row := by
  have hi : i.val < ((roles o.val).zip row).length := by
    rw [List.length_zip,roles_length,←hlen,min_self]
    exact i.isLt
  have hm := List.getElem_mem hi
  rwa [List.getElem_zip] at hm

private theorem dyadic_of_lower_gt_one (b : Block) (h : (1:ℝ)<(lower b:ℝ)) :
    ∃ k : ℕ, b = .dyadic k ∧ (1:ℝ)<((2^k:ℕ):ℝ) := by
  cases b with
  | unit => simp [lower] at h
  | dyadic k => exact ⟨k,rfl,h⟩

private theorem jointError_scale (Q A S T : Finset ℕ) (N : ℕ) (rho : ℕ→ℂ)
    (w v : ℕ→ℕ→ℕ→ℂ) (c : ℂ)
    (h : ∀ m∈A, ∀ n∈S, ∀ k∈T, w m n k=c*v m n k) :
    twoLongJointSignedError Q A S T N rho w =
      c*twoLongJointSignedError Q A S T N rho v := by
  simp only [twoLongJointSignedError,twoLongJointError,twoLongProductError_eq_sum_kernel,mul_sum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro k hk
  rw [h m hm n hn k hk]
  ring

set_option maxHeartbeats 1600000 in
/-- The actual retained signed mode on two free integer slots. The core
completion, joint mass and phase are those of the original two-long proof. -/
private theorem eventually_occupied_twoFree_retainedMode_logAccuracy_of_mass
    (K A : ℕ) {b kappa width a s : ℝ}
    (hb : 0<b) (hwidth : 0<width)
    (ha : 0 < a) (hgapA : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-a)
    (hs : s < 1/10) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℂ),
      Q ⊆ Ioc 0 (Nat.floor ((N : ℝ)^(3/5 : ℝ))) →
      (∀ q ∈ Q, N.Coprime q) → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
        (pair : List Block × List Block),
        pair∈blockPairBank N order →
        (∃ t : Fin 2 → Fin (N+1), blockPairWeight K b kappa width N j order pair t ≠ 0) →
        (∃ (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length),
          let r₀ := (roles (order 0).val).getD i₀.val .mobius
          let r₁ := (roles (order 1).val).getD i₁.val .mobius
          (r₀ = .one ∨ r₀ = .logarithm) ∧ (r₁ = .one ∨ r₁ = .logarithm) ∧
          (1 : ℝ) < (lower pair.1[i₀.val] : ℝ) ∧ (1 : ℝ) < (lower pair.2[i₁.val] : ℝ) ∧
          ∀ eta₀ eta₁ : ℝ,
            let z := chartRoughness K j
            let y (i : Fin 2) := (2 * (2 : ℝ)^j i)^(1/3 : ℝ)
            (∑ m ∈ Icc 1 (N*N), ‖shortPairCoefficient N
              (selectedShortCoefficient z (y 0) eta₀ (order 0) pair.1 i₀)
              (selectedShortCoefficient z (y 1) eta₁ (order 1) pair.2 i₁) m‖) ≤
              (N : ℝ)^s) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1+Real.log (N:ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N rho
            (modeBlockMass K N j order pair xi)‖ ≤ (N:ℝ)/Real.log (N:ℝ)^A := by
  let C : ℝ := 36*Real.exp width*2^10+(2+4*Real.pi)^2
  have hC : 0≤C := by dsimp [C]; positivity
  have ht : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_modeBlockError_eq_twoLongJointSignedError K hb hwidth ha hgapA,
    eventually_occupied_chartRoughness_brun_budget K hb ha hwidth hgapA,
    eventually_twoLongJointSignedError_logAccuracy_of_mass_exponent (A+3) 10 C hC hs,
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    eventually_ge_atTop (2:ℕ)] with N hEq hRough hReserve hLog hN
  intro Q rho hQ hCoprime hCoeff j order pair hBank hOcc hChoice xi hXi
  obtain ⟨t, hOcc⟩ := hOcc
  obtain ⟨i₀, i₁, hr₀', hr₁', hLong₀, hLong₁, hShort⟩ := hChoice
  obtain ⟨hBank₀,hBank₁⟩ := mem_product.mp hBank
  have h₀ := (blockWords_spec N _ pair.1 hBank₀).1
  have h₁ := (blockWords_spec N _ pair.2 hBank₁).1
  let r₀ := (roles (order 0).val)[i₀.val]'(by rw [roles_length,←h₀]; exact i₀.isLt)
  let r₁ := (roles (order 1).val)[i₁.val]'(by rw [roles_length,←h₁]; exact i₁.isLt)
  have hi₀ : i₀.val < (roles (order 0).val).length := by rw [roles_length, ← h₀]; exact i₀.isLt
  have hi₁ : i₁.val < (roles (order 1).val).length := by rw [roles_length, ← h₁]; exact i₁.isLt
  have hr₀ : r₀ = .one ∨ r₀ = .logarithm := by
    simpa only [List.getD_eq_getElem _ _ hi₀] using hr₀'
  have hr₁ : r₁ = .one ∨ r₁ = .logarithm := by
    simpa only [List.getD_eq_getElem _ _ hi₁] using hr₁'
  obtain ⟨k₀,hb₀,hU₀⟩ := dyadic_of_lower_gt_one _ hLong₀
  obtain ⟨k₁,hb₁,hU₁⟩ := dyadic_of_lower_gt_one _ hLong₁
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
  have hJ : J ≤ (N : ℝ)^s := hShort eta₀ eta₁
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

/-- For every fixed accuracy and sufficiently large target the no-medium
branch of the literal retained modes satisfies the desired saving. -/
theorem eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
    (K A : ℕ) {b kappa width alpha a zeta : ℝ}
    (hb : 0<b) (hwidth : 0<width) (hzeta : 0<zeta)
    (hshort : 18*zeta<a) (hgapExponent : a<alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-alpha)
    (hpower : 30*zeta < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℂ),
      Q ⊆ Ioc 0 (Nat.floor ((N : ℝ)^(3/5 : ℝ))) →
      (∀ q ∈ Q, N.Coprime q) → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
        (pair : List Block × List Block),
        pair∈blockPairBank N order →
        (∃ t : Fin 2 → Fin (N+1), blockPairWeight K b kappa width N j order pair t ≠ 0) →
        firstMedium (originalLower (completeChartScale j) zeta)
          (originalUpper (completeChartScale j) zeta) (pair.1++pair.2) = none →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1+Real.log (N:ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N rho
            (modeBlockMass K N j order pair xi)‖ ≤ (N:ℝ)/Real.log (N:ℝ)^A := by
  have ha : 0 < a := by linarith only [hzeta, hshort]
  have hgapA : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-a := by
    linarith only [hgap, hgapExponent]
  filter_upwards [eventually_occupied_noMedium_blockPair_selected_short_support K hb hwidth
    hzeta hshort hgapExponent hgap,
    eventually_active_noMedium_blockPair_has_two_long K hb hwidth hzeta hshort hgapExponent hgap,
    eventually_occupied_shortPair_mass_le_power K (b := b) (kappa := kappa) hwidth hzeta hpower,
    eventually_occupied_twoFree_retainedMode_logAccuracy_of_mass K A hb hwidth
      ha hgapA (by norm_num : (1/20 : ℝ) < 1/10)] with N hSel hGeom hShort hBound
  intro Q rho hQ hCoprime hCoeff j order pair hBank hOcc hBranch xi hXi
  obtain ⟨t, ht⟩ := hOcc
  obtain ⟨i₀, i₁, hLong₀, hLong₁, hs₀, hs₁, _⟩ := hSel j order pair hBank ⟨t, ht⟩ hBranch
  have hRoles := (hGeom j order pair t ht hBranch).2.2
  obtain ⟨hBank₀, hBank₁⟩ := mem_product.mp hBank
  have h₀ := (blockWords_spec N _ pair.1 hBank₀).1
  have h₁ := (blockWords_spec N _ pair.2 hBank₁).1
  have hi₀ : i₀.val < (roles (order 0).val).length := by rw [roles_length, ← h₀]; exact i₀.isLt
  have hi₁ : i₁.val < (roles (order 1).val).length := by rw [roles_length, ← h₁]; exact i₁.isLt
  have hX : 1 ≤ completeChartScale j := by
    unfold completeChartScale
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hB : 1 ≤ originalUpper (completeChartScale j) zeta := Real.one_le_rpow hX (by positivity)
  apply hBound Q rho hQ hCoprime hCoeff j order pair hBank ⟨t, ht⟩ ?_ xi hXi
  refine ⟨i₀, i₁, ?_, ?_, hB.trans_lt hLong₀, hB.trans_lt hLong₁, ?_⟩
  · simpa only [List.getD_eq_getElem _ _ hi₀] using hRoles 0 _ (role_zip_mem _ _ h₀ i₀) hLong₀
  · simpa only [List.getD_eq_getElem _ _ hi₁] using hRoles 1 _ (role_zip_mem _ _ h₁ i₁) hLong₁
  · exact hShort j order pair t ht h₀ h₁ i₀ i₁ hs₀ hs₁

/-- The original compact branch is a specialization of the same occupied modes. -/
theorem eventually_occupied_noMedium_retainedMode_logAccuracy
    (K A : ℕ) {b kappa width alpha a zeta : ℝ}
    (hb : 0<b) (hwidth : 0<width) (hzeta : 0<zeta)
    (hshort : 18*zeta<a) (hgapExponent : a<alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-alpha)
    (hpower : 30*zeta < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (e h epsilon : ℝ) (mesh : ℕ) (cap : ℕ→ℕ),
      0≤e → e≤1/384 → epsilon≤e →
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
        (pair : List Block × List Block),
        pair∈blockPairBank N order →
        (∃ t : Fin 2 → Fin (N+1), blockPairWeight K b kappa width N j order pair t ≠ 0) →
        firstMedium (originalLower (completeChartScale j) zeta)
          (originalUpper (completeChartScale j) zeta) (pair.1++pair.2) = none →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1+Real.log (N:ℝ) →
          let retain := fun T => actualExtendedThirdCompactUpperPolicy e h mesh T false
          let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
          let Q := activeModuli e h epsilon mesh N cap
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (rho q:ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ (N:ℝ)/Real.log (N:ℝ)^A := by
  filter_upwards [eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
    K A hb hwidth hzeta hshort hgapExponent hgap hpower, eventually_ge_atTop (2 : ℕ)] with N hLong hN
  intro e h epsilon mesh cap he he' heps j order pair hBank hOcc hBranch xi hXi retain rho Q
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hGrow : (N : ℝ)^(299/500 : ℝ) ≤ (N : ℝ)^(3/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hGeometry (q : ℕ) (hq : q ∈ Q) :=
    activeModuli_geometry e h epsilon mesh N cap hN he he' heps hq
  exact hLong Q (fun q => (rho q : ℂ))
    (fun q hq => mem_Ioc.mpr ⟨(hGeometry q hq).1, Nat.le_floor ((hGeometry q hq).2.2.2.2.trans hGrow)⟩)
    (fun q hq => (hGeometry q hq).2.2.1.symm) (fun q hq => (hGeometry q hq).2.2.2.1)
    j order pair hBank hOcc hBranch xi hXi

/-- One free slot in each original group, with the product of all other
dyadic lower endpoints inside the two-variable completion budget. -/
def hasTwoFreeSlots (N : ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (s : ℝ) : Prop :=
  ∃ (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length),
    let r₀ := (roles (order 0).val).getD i₀.val .mobius
    let r₁ := (roles (order 1).val).getD i₁.val .mobius
    (r₀ = .one ∨ r₀ = .logarithm) ∧ (r₁ = .one ∨ r₁ = .logarithm) ∧
    (1 : ℝ) < (lower pair.1[i₀.val] : ℝ) ∧ (1 : ℝ) < (lower pair.2[i₁.val] : ℝ) ∧
    (((pair.1.eraseIdx i₀.val).map lower).prod : ℝ) *
      (((pair.2.eraseIdx i₁.val).map lower).prod : ℝ) ≤ (N : ℝ)^s

/-- The actual two-slot rows pay the full compact modulus carrier, including
the part outside the F041 Medium range. The selected slots may satisfy the
Medium length condition. -/
theorem eventually_compact_twoFree_retainedMode_logAccuracy
    (K A : ℕ) {b kappa width a s : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (ha : 0 < a)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    (hs : s < 1/10) :
    ∀ᶠ N : ℕ in atTop, ∀ (e h epsilon : ℝ) (mesh : ℕ) (cap : ℕ → ℕ),
      0 ≤ e → e ≤ 1/384 → epsilon ≤ e →
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
        (pair : List Block × List Block),
        pair ∈ blockPairBank N order →
        (∃ t : Fin 2 → Fin (N+1), blockPairWeight K b kappa width N j order pair t ≠ 0) →
        hasTwoFreeSlots N order pair s →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          let retain := fun T => actualExtendedThirdCompactUpperPolicy e h mesh T false
          let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
          let Q := activeModuli e h epsilon mesh N cap
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (rho q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ (N : ℝ) / Real.log (N : ℝ)^A := by
  let budget := (s + 1/10) / 2
  have hbudget : budget < 1/10 := by dsimp [budget]; linarith
  have hreserve : 0 < budget - s := by dsimp [budget]; linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_occupied_twoFree_retainedMode_logAccuracy_of_mass
    K A hb hwidth ha hgap hbudget, eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log,
    ht.eventually (eventually_const_mul_log_rpow_le_rpow (9*(2:ℝ)^10) 10
      (budget - s) hreserve)] with N hLong hN hLog hPower
  intro e h epsilon mesh cap he he' heps j order pair hBank hOcc hFree xi hXi retain rho Q
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hGrow : (N : ℝ)^(299/500 : ℝ) ≤ (N : ℝ)^(3/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hGeometry (q : ℕ) (hq : q ∈ Q) :=
    activeModuli_geometry e h epsilon mesh N cap hN he he' heps hq
  apply hLong Q (fun q => (rho q : ℂ))
    (fun q hq => mem_Ioc.mpr ⟨(hGeometry q hq).1, Nat.le_floor ((hGeometry q hq).2.2.2.2.trans hGrow)⟩)
    (fun q hq => (hGeometry q hq).2.2.1.symm) (fun q hq => (hGeometry q hq).2.2.2.1)
    j order pair hBank hOcc ?_ xi hXi
  obtain ⟨i₀, i₁, hr₀, hr₁, hL₀, hL₁, hProduct⟩ := hFree
  refine ⟨i₀, i₁, hr₀, hr₁, hL₀, hL₁, ?_⟩
  intro eta₀ eta₁ z y
  obtain ⟨hBank₀, hBank₁⟩ := mem_product.mp hBank
  have h₀ := (blockWords_spec N _ pair.1 hBank₀).1
  have h₁ := (blockWords_spec N _ pair.2 hBank₁).1
  have hFor := selected_shortPair_mass_le N z (y 0) (y 1) eta₀ eta₁
    (order 0) (order 1) pair.1 pair.2 h₀ h₁ i₀ i₁
  have hNpos := zero_lt_one.trans_le hN1
  refine hFor.trans ?_
  calc
    _ ≤ (9 * (1 + Real.log (N : ℝ))^10) * (N : ℝ)^s := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hProduct (by positivity)
    _ ≤ (9 * (2 * Real.log (N : ℝ))^10) * (N : ℝ)^s := by
      gcongr
      linarith
    _ = (9 * (2:ℝ)^10 * Real.log (N : ℝ)^10) * (N : ℝ)^s := by rw [mul_pow]; ring
    _ ≤ (N : ℝ)^(budget - s) * (N : ℝ)^s := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_ofNat] using hPower
    _ = _ := by rw [← Real.rpow_add hNpos, sub_add_cancel]

end
end ImbalancedChen.P3BActualNoMediumRetainedModes

