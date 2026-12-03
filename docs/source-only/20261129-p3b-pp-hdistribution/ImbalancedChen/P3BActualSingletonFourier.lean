import ImbalancedChen.P3BActualSingletonOneLong
import ImbalancedChen.P3BActualSmoothReciprocalFourier
import ImbalancedChen.P4BSmoothStepDerivativeBudget
import ImbalancedChen.P3BActualBlockFibreDivisorMass
import ImbalancedChen.P3BSignedDivisorMomentBudget
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTauPointwise
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaClean

/-! Fourier return for the actual C singleton in F043
(`coef:prime-product-insertion`, `eq:current-PP`). The physical upper
window has width `N / (log N)^6`, so each logarithmic derivative
costs six powers of `log N`. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler
noncomputable section
open Classical Filter Finset MeasureTheory Part3 P4B
open scoped BigOperators ContDiff FourierTransform Topology
open P3BActualSmoothReciprocalLogChart P3BActualSmoothChartPartition
open private jointSingletonUpper jointSingletonTrim from ImbalancedChen.P3BActualJointSingleton
set_option autoImplicit false
set_option maxRecDepth 6000

private def chartInterval : Set ℝ := Set.Icc (Real.log (1/2)) (Real.log 2)

private def logWindow (x : ℝ) : ℝ := originalDyadicWindow dyadicCutoff 0 (Real.exp x)

private theorem logWindow_contDiff : ContDiff ℝ ∞ logWindow :=
  (originalDyadicWindow_contDiff dyadicCutoff
    ((contDiff_smoothGateUpperStep 1).comp (contDiff_const.sub contDiff_id)) 0).comp Real.contDiff_exp

private theorem logWindow_support : tsupport logWindow ⊆ chartInterval := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  obtain ⟨h₁,h₂⟩ := originalDyadicWindow_support dyadicCutoff 0 (Real.exp x)
    (fun s hs => smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hs))
    (fun s hs => smoothGateUpperStep_eq_zero (by norm_num) (by linarith)) hx
  simp only [zpow_zero, div_one] at h₁ h₂
  exact ⟨((Real.log_lt_iff_lt_exp (by norm_num)).mpr h₁).le,
    ((Real.lt_log_iff_exp_lt (by norm_num)).mpr h₂).le⟩

private def singletonReciprocal (u : ℝ × ℝ) : ℝ :=
  u.1 * safeReciprocal (1 + u.1*u.2)

private theorem singletonReciprocal_contDiff : ContDiff ℝ ∞ singletonReciprocal :=
  contDiff_fst.mul (contDiff_safeReciprocal.comp (contDiff_const.add (contDiff_fst.mul contDiff_snd)))

private theorem exists_reciprocal_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 2 ≤ r → ∀ x ∈ chartInterval,
      ‖iteratedFDeriv ℝ k (reciprocalLogFactor r) x‖ ≤ C := by
  have hc := singletonReciprocal_contDiff.continuous_iteratedFDeriv
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  have hK : IsCompact (Set.Icc (0 : ℝ) (1/2) ×ˢ chartInterval) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun r hr x hx => ?_⟩
  let L := ContinuousLinearMap.inr ℝ ℝ ℝ
  let u := (r⁻¹, (0 : ℝ))
  let f (p : ℝ × ℝ) := singletonReciprocal (u+p)
  have hf : ContDiff ℝ ∞ f := singletonReciprocal_contDiff.comp (contDiff_const.add contDiff_id)
  have heq : reciprocalLogFactor r = f ∘ L := by
    funext y
    simp [reciprocalLogFactor, f, u, L, singletonReciprocal]
  rw [heq, L.iteratedFDeriv_comp_right hf x
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))]
  change ‖(iteratedFDeriv ℝ k (fun p => singletonReciprocal (u+p))
    (L x)).compContinuousLinearMap (fun _ => L)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  have hPoint : u+L x = (r⁻¹,x) := by simp [u,L]
  rw [hPoint]
  have hL := ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ
  have hr' : 0 < r := by linarith
  have hsubset : (r⁻¹,x) ∈ Set.Icc (0 : ℝ) (1/2) ×ˢ chartInterval :=
    ⟨⟨inv_nonneg.mpr hr'.le, by simpa only [one_div] using (inv_le_inv₀ hr' (by norm_num)).mpr hr⟩,hx⟩
  calc
    _ ≤ ‖iteratedFDeriv ℝ k singletonReciprocal (r⁻¹,x)‖ * ∏ _ : Fin k, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k singletonReciprocal (r⁻¹,x)‖ := by
      simp only [prod_const, card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)
    _ ≤ C := hC _ hsubset
    _ ≤ _ := le_max_left _ _

private theorem exists_logWindow_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ chartInterval, ‖iteratedFDeriv ℝ k logWindow x‖ ≤ C := by
  have hK : IsCompact chartInterval := isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (logWindow_contDiff.continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))).continuousOn
  exact ⟨max C 0,le_max_right _ _,fun x hx => (hC x hx).trans (le_max_left _ _)⟩

private def exponentialRamp (a b x : ℝ) : ℝ := Real.smoothTransition (a+b*Real.exp x)

private theorem exponentialRamp_contDiff (a b : ℝ) : ContDiff ℝ ∞ (exponentialRamp a b) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul Real.contDiff_exp))

private theorem exponentialRamp_jet (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a b x T : ℝ, 1 ≤ T → |b*Real.exp x| ≤ T →
      ‖iteratedFDeriv ℝ k (exponentialRamp a b) x‖ ≤ C*T^k := by
  choose C hC hD using exists_smoothTransition_global_derivative_bound
  let D := (k.factorial : ℝ) * ∑ i ∈ range (k+1), C i
  refine ⟨max 1 D, le_max_left _ _, fun a b x T hT hb => ?_⟩
  let g (y : ℝ) := a+b*Real.exp y
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul Real.contDiff_exp)
  have hOuter (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDeriv ℝ i Real.smoothTransition (g x)‖ ≤ ∑ j ∈ range (k+1), C j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact (hD i _).trans (single_le_sum (fun j _ => (hC j).trans' zero_le_one)
      (mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hInner (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ k) : ‖iteratedFDeriv ℝ i g x‖ ≤ T^i := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    have hExp : iteratedDeriv i Real.exp = Real.exp := by
      simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul i 1
    have hcd : ContDiffAt ℝ i (fun y : ℝ => b*Real.exp y) x :=
      (contDiff_const.mul Real.contDiff_exp).contDiffAt
    change |iteratedDeriv i ((fun _ : ℝ => a) + (fun y : ℝ => b*Real.exp y)) x| ≤ _
    rw [iteratedDeriv_add contDiffAt_const hcd, iteratedDeriv_const, if_neg (by omega),
      zero_add, iteratedDeriv_const_mul_field, hExp]
    exact hb.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hT hi))
  have h := norm_iteratedFDeriv_comp_le Real.smoothTransition.contDiff hg
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)) x hOuter hInner
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem exponentialTrim_jet (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b x : ℝ, 0 ≤ b →
      ‖iteratedFDeriv ℝ k (exponentialRamp (-1) b) x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := exponentialRamp_jet k
  refine ⟨C*2^k,by positivity,fun b x hb => ?_⟩
  by_cases hx : b*Real.exp x ≤ 2
  · exact h _ _ _ _ (by norm_num) (by rwa [abs_of_nonneg (by positivity)])
  · have hgt : 2 < b*Real.exp x := lt_of_not_ge hx
    have he : exponentialRamp (-1) b =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      have hc : Continuous (fun y : ℝ => b*Real.exp y) := continuous_const.mul Real.continuous_exp
      filter_upwards [hc.continuousAt (Ioi_mem_nhds hgt)] with y hy
      exact Real.smoothTransition.one_of_one_le (by have hh := hy; change 2 < b*Real.exp y at hh; linarith)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,he.iteratedDeriv_eq,iteratedDeriv_const]
    split_ifs
    · rw [norm_one]
      exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
    · rw [norm_zero]
      positivity

/-- The exact real chart weight with its single logarithmic denominator.
The coordinate is `log p - log (2^j)`. -/
def singletonFourierProfile (N : ℕ) (κ : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  let X := (2 : ℝ)^j
  let W := jointSingletonWidth 3 N
  (exponentialRamp (N/W) (-(X/W)) x *
    exponentialRamp (-1) (X/(N : ℝ)^(1-κ)) x *
    (logWindow x * reciprocalLogFactor (Real.log X) x) : ℝ)

theorem singletonFourierProfile_contDiff (N : ℕ) (κ : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (singletonFourierProfile N κ j) := by
  let X := (2 : ℝ)^j
  let W := jointSingletonWidth 3 N
  have hrec : ContDiff ℝ ∞ (reciprocalLogFactor (Real.log X)) := by
    exact singletonReciprocal_contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact Complex.ofRealCLM.contDiff.comp
    (((exponentialRamp_contDiff (N/W) (-(X/W))).mul
      (exponentialRamp_contDiff (-1) (X/(N : ℝ)^(1-κ)))).mul
      (logWindow_contDiff.mul hrec))

private theorem singletonFourierProfile_support (N : ℕ) (κ : ℝ) (j : ℕ) :
    tsupport (singletonFourierProfile N κ j) ⊆ chartInterval := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply logWindow_support (subset_closure ?_)
  intro hz
  apply hx
  simp [singletonFourierProfile, hz]

theorem singletonFourierProfile_compact (N : ℕ) (κ : ℝ) (j : ℕ) :
    HasCompactSupport (singletonFourierProfile N κ j) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (singletonFourierProfile_support N κ j)

private theorem product_jet {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (x : ℝ) {C D T : ℝ} (hC : 0 ≤ C) (_hD : 0 ≤ D) (hT : 0 ≤ T)
    (hfBound : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ C*T^i)
    (hgBound : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g x‖ ≤ D*T^i) :
    ‖iteratedFDeriv ℝ k (fun y => f y*g y) x‖ ≤ (C*D*2^k)*T^k := by
  apply (norm_iteratedFDeriv_mul_le hf hg x
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))).trans
  calc
    _ ≤ ∑ i ∈ range (k+1), (k.choose i : ℝ) * (C*D*T^k) := by
      apply sum_le_sum
      intro i hi
      have hik := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have h := mul_le_mul (hfBound i hik) (hgBound (k-i) (Nat.sub_le _ _))
        (norm_nonneg _) (mul_nonneg hC (pow_nonneg hT _))
      calc
        _ ≤ (k.choose i : ℝ)*((C*T^i)*(D*T^(k-i))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = _ := by
          rw [show (C*T^i)*(D*T^(k-i)) = C*D*(T^i*T^(k-i)) by ring,
            ← pow_add,Nat.add_sub_of_le hik]
    _ = _ := by
      rw [← sum_mul]
      have h : (∑ i ∈ range (k+1), (k.choose i : ℝ)) = 2^k := by
        exact_mod_cast Nat.sum_range_choose k
      rw [h]
      ring

private theorem tsum_orders_ge {k i : ℕ} {C : ℕ → ℝ}
    (hC : ∀ j, 0 ≤ C j) (hi : i ≤ k) : C i ≤ ∑ j ∈ range (k+1), C j :=
  single_le_sum (fun j _ => hC j) (mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem singletonFourierProfile_jet (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ : ℝ) (j : ℕ),
      1 ≤ Real.log (N : ℝ) → 2 ≤ Real.log ((2 : ℝ)^j) → (2 : ℝ)^j ≤ 2*N →
      ∀ x, ‖iteratedFDeriv ℝ k (singletonFourierProfile N κ j) x‖ ≤
        C*Real.log (N : ℝ)^(6*k) := by
  choose A hA haBound using exponentialRamp_jet
  choose B hB hbBound using exponentialTrim_jet
  choose C hC hcBound using exists_logWindow_bound
  choose D hD hdBound using exists_reciprocal_bound
  let U := ∑ i ∈ range (k+1), A i
  let V := ∑ i ∈ range (k+1), B i
  let G := ∑ i ∈ range (k+1), C i
  let H := ∑ i ∈ range (k+1), D i
  have hU : 0 ≤ U := sum_nonneg fun i _ => zero_le_one.trans (hA i)
  have hV : 0 ≤ V := sum_nonneg fun i _ => hB i
  have hG : 0 ≤ G := sum_nonneg fun i _ => hC i
  have hH : 0 ≤ H := sum_nonneg fun i _ => hD i
  refine ⟨(U*V*G*H*2^(3*k))*4^k,by positivity,fun N κ j hN hj hX x => ?_⟩
  by_cases hx : x ∈ chartInterval
  · let X := (2 : ℝ)^j
    let W := jointSingletonWidth 3 N
    let L := Real.log (N : ℝ)
    let T := 4*L^6
    let f := exponentialRamp (N/W) (-(X/W))
    let g := exponentialRamp (-1) (X/(N : ℝ)^(1-κ))
    let r := reciprocalLogFactor (Real.log X)
    have hr : ContDiff ℝ ∞ r := singletonReciprocal_contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hf := exponentialRamp_contDiff (N/W) (-(X/W))
    have hg := exponentialRamp_contDiff (-1) (X/(N : ℝ)^(1-κ))
    have hT1 : 1 ≤ T := by
      have h := one_le_pow₀ (n := 6) hN
      dsimp only [T,L]
      linarith
    have hNp : 0 < (N : ℝ) := by
      by_contra! h
      have hZero : (N : ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
      rw [hZero,Real.log_zero] at hN
      exact (not_le_of_gt zero_lt_one) hN
    have hWp : 0 < W := by unfold W jointSingletonWidth; positivity
    have hExp : Real.exp x ≤ 2 := (Real.le_log_iff_exp_le (by norm_num)).mp hx.2
    have hCap : |-(X/W)*Real.exp x| ≤ T := by
      rw [neg_mul,abs_neg,abs_of_nonneg (by positivity)]
      have hxRatio : X/W ≤ 2*L^6 := by
        apply (div_le_iff₀ hWp).mpr
        have hW : W = (N : ℝ)/L^6 := rfl
        rw [hW]
        have hL : L ≠ 0 := (zero_lt_one.trans_le hN).ne'
        calc
          _ ≤ 2*(N : ℝ) := hX
          _ = _ := by field_simp [hL]
      calc
        _ ≤ (2*L^6)*2 := mul_le_mul hxRatio hExp (Real.exp_pos _).le (by positivity)
        _ = _ := by unfold T; ring
    have hF (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i f x‖ ≤ U*T^i :=
      (haBound i _ _ _ _ hT1 hCap).trans
        (mul_le_mul_of_nonneg_right (tsum_orders_ge (fun j => zero_le_one.trans (hA j)) hi)
          (by positivity))
    have hG' (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i g x‖ ≤ V*T^i :=
      (hbBound i _ _ (by positivity)).trans
        ((tsum_orders_ge hB hi).trans (le_mul_of_one_le_right hV (one_le_pow₀ hT1)))
    have hWin (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i logWindow x‖ ≤ G*T^i :=
      (hcBound i _ hx).trans
        ((tsum_orders_ge hC hi).trans (le_mul_of_one_le_right hG (one_le_pow₀ hT1)))
    have hRec (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i r x‖ ≤ H*T^i :=
      (hdBound i _ hj _ hx).trans
        ((tsum_orders_ge hD hi).trans (le_mul_of_one_le_right hH (one_le_pow₀ hT1)))
    have hFG (i : ℕ) (hi : i ≤ k) :
        ‖iteratedFDeriv ℝ i (fun y => f y*g y) x‖ ≤ (U*V*2^k)*T^i := by
      apply (product_jet hf hg i x hU hV (zero_le_one.trans hT1)
        (fun t ht => hF t (ht.trans hi)) (fun t ht => hG' t (ht.trans hi))).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by positivity)) (by positivity)
    have hWR (i : ℕ) (hi : i ≤ k) :
        ‖iteratedFDeriv ℝ i (fun y => logWindow y*r y) x‖ ≤ (G*H*2^k)*T^i := by
      apply (product_jet logWindow_contDiff hr i x hG hH (zero_le_one.trans hT1)
        (fun t ht => hWin t (ht.trans hi)) (fun t ht => hRec t (ht.trans hi))).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by positivity)) (by positivity)
    let F (y : ℝ) := f y*g y*(logWindow y*r y)
    have hcd : ContDiff ℝ ∞ F := (hf.mul hg).mul (logWindow_contDiff.mul hr)
    change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ F) x‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hcd.contDiffAt
      (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))]
    calc
      _ ≤ ((U*V*2^k)*(G*H*2^k)*2^k)*T^k :=
        product_jet (hf.mul hg) (logWindow_contDiff.mul hr) k x
          (by positivity) (by positivity) (zero_le_one.trans hT1) hFG hWR
      _ = _ := by simp only [T,L,mul_pow, pow_mul, Nat.mul_comm 3 k]; ring
  · have hz : x ∉ tsupport (iteratedFDeriv ℝ k (singletonFourierProfile N κ j)) :=
      fun h => hx (singletonFourierProfile_support N κ j (tsupport_iteratedFDeriv_subset k h))
    rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
    positivity

theorem singletonFourierProfile_at_tuple (N : ℕ) (κ : ℝ) (j : ℕ)
    (hN : 1 < N) (hj : 2 ≤ Real.log ((2 : ℝ)^j)) (t : Fin 1 → Fin (N+1))
    (hp : 0 < (t 0).val) :
    singletonFourierProfile N κ j (Real.log ((t 0).val : ℝ) - Real.log ((2 : ℝ)^j)) =
      ((jointSingletonChartWeight 3 N κ j t / Real.log ((t 0).val : ℝ)) : ℝ) := by
  let X := (2 : ℝ)^j
  let p := ((t 0).val : ℝ)
  let x := Real.log p - Real.log X
  let W := jointSingletonWidth 3 N
  have hX : 0 < X := by positivity
  have hP : 0 < p := Nat.cast_pos.mpr hp
  have hExp : Real.exp x = p/X := by rw [show x = _ from rfl,Real.exp_sub,Real.exp_log hP,Real.exp_log hX]
  have hW : 0 < W := by
    unfold W jointSingletonWidth
    have h := Real.log_pos (by exact_mod_cast hN : 1 < (N : ℝ))
    positivity
  have hw : logWindow x = originalDyadicWindow dyadicCutoff j p := by
    unfold logWindow originalDyadicWindow
    rw [hExp, zpow_zero, div_one, div_one, zpow_natCast]
    change _ - dyadicCutoff (2*(p/X)) = _ - dyadicCutoff (2*p/X)
    rw [mul_div_assoc]
  have hUp : exponentialRamp (N/W) (-(X/W)) x = jointSingletonUpper 3 N (t 0).val := by
    unfold exponentialRamp jointSingletonUpper smoothGateUpperStep
    change Real.smoothTransition (↑N/W+(-(X/W))*Real.exp x) =
      Real.smoothTransition (1+(↑N-W-p)/W)
    rw [hExp]
    congr 1
    field_simp
    ring
  have hTrim : exponentialRamp (-1) (X/(N : ℝ)^(1-κ)) x =
      jointSingletonTrim (p/(N : ℝ)^(1-κ)) := by
    unfold exponentialRamp jointSingletonTrim smoothGateUpperStep
    rw [hExp]
    have hnp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    congr 1
    field_simp [(Real.rpow_pos_of_pos hnp _).ne']
    ring
  apply congrArg Complex.ofReal
  change exponentialRamp (N/W) (-(X/W)) x *
    exponentialRamp (-1) (X/(N : ℝ)^(1-κ)) x *
    (logWindow x * reciprocalLogFactor (Real.log X) x) = _
  rw [hUp,hTrim]
  simp only [jointSingletonChartWeight,jointSingletonSmoothWeight,originalDyadicChartWeight,
    Fin.prod_univ_one,labelledProduct,zero_add]
  rw [← hw]
  by_cases hx : logWindow x = 0
  · simp [hx]
  · have hz := logWindow_support (subset_closure (show x ∈ Function.support logWindow from hx))
    have hlog : Real.log (2 : ℝ) ≤ 1 := by
      simpa only [show (2:ℝ)-1 = 1 by norm_num] using (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    have hlogHalf : -1 ≤ Real.log (1/2 : ℝ) := by
      rw [one_div, Real.log_inv]
      linarith only [hlog]
    have hlo : -1 ≤ x := hlogHalf.trans hz.1
    rw [reciprocalLogFactor_eq_inv hj hlo, show Real.log X+x = Real.log p by dsimp [x]; ring]
    change _ = _/Real.log p
    ring


private theorem iteratedDeriv_singleton_support (N : ℕ) (κ : ℝ) (j k : ℕ) :
    tsupport (iteratedDeriv k (singletonFourierProfile N κ j)) ⊆ chartInterval := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra! hn
  have hF : x ∉ tsupport (iteratedFDeriv ℝ k (singletonFourierProfile N κ j)) :=
    fun h => hn (singletonFourierProfile_support N κ j (tsupport_iteratedFDeriv_subset k h))
  have hZero := image_eq_zero_of_notMem_tsupport hF
  apply hx
  apply norm_eq_zero.mp
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hZero, norm_zero]

private theorem integrable_iteratedDeriv_singleton (N : ℕ) (κ : ℝ) (j k : ℕ) :
    Integrable (iteratedDeriv k (singletonFourierProfile N κ j)) :=
  (ContDiff.continuous_iteratedDeriv k (singletonFourierProfile_contDiff N κ j)
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (iteratedDeriv_singleton_support N κ j k))

private theorem singletonFourierProfile_jet_integral (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ : ℝ) (j : ℕ),
      1 ≤ Real.log (N : ℝ) → 2 ≤ Real.log ((2 : ℝ)^j) → (2 : ℝ)^j ≤ 2*N →
      (∫ x, ‖iteratedDeriv k (singletonFourierProfile N κ j) x‖) ≤
        C*Real.log (N : ℝ)^(6*k) := by
  obtain ⟨C,hC,hjet⟩ := singletonFourierProfile_jet k
  let μ := (volume : Measure ℝ)
  have hK : IsCompact chartInterval := isCompact_Icc
  refine ⟨(μ chartInterval).toReal*C,by positivity,fun N κ j hN hj hjN => ?_⟩
  let B := C*Real.log (N : ℝ)^(6*k)
  have hInt : Integrable (chartInterval.indicator (fun _ => B)) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  calc
    _ ≤ ∫ x, chartInterval.indicator (fun _ => B) x ∂μ := by
      apply integral_mono (integrable_iteratedDeriv_singleton N κ j k).norm hInt
      intro x
      change ‖iteratedDeriv k (singletonFourierProfile N κ j) x‖ ≤ _
      by_cases hx : x ∈ chartInterval
      · rw [Set.indicator_of_mem hx,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hjet N κ j hN hj hjN x
      · rw [Set.indicator_of_notMem hx,
          image_eq_zero_of_notMem_tsupport (fun h => hx (iteratedDeriv_singleton_support N κ j k h)),
          norm_zero]
    _ = _ := by
      rw [integral_indicator_const _ hK.measurableSet,smul_eq_mul]
      exact (mul_assoc _ _ _).symm

private theorem singletonFourierProfile_pow_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ : ℝ) (j : ℕ),
      1 ≤ Real.log (N : ℝ) → 2 ≤ Real.log ((2 : ℝ)^j) → (2 : ℝ)^j ≤ 2*N →
      ∀ ξ : ℝ, |ξ|^k * ‖𝓕 (singletonFourierProfile N κ j) ξ‖ ≤
        C*Real.log (N : ℝ)^(6*k) := by
  obtain ⟨C,hC,h⟩ := singletonFourierProfile_jet_integral k
  refine ⟨C,hC,fun N κ j hN hj hjN ξ => ?_⟩
  let f := singletonFourierProfile N κ j
  have hEq := congrFun (Real.fourier_iteratedDeriv (singletonFourierProfile_contDiff N κ j)
    (fun n _ => integrable_iteratedDeriv_singleton N κ j n) (n := k) (by exact le_top)) ξ
  have hNorm := congrArg norm hEq
  change ‖𝓕 (iteratedDeriv k f) ξ‖ =
    ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ k • (𝓕 f ξ)‖ at hNorm
  simp only [norm_smul, norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one] at hNorm
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hPi : 1 ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  calc
    _ ≤ ((2*Real.pi)*|ξ|)^k * ‖𝓕 f ξ‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hPi) _
    _ = ‖𝓕 (iteratedDeriv k f) ξ‖ := by simpa only [hTwo] using hNorm.symm
    _ ≤ ∫ x, ‖iteratedDeriv k f x‖ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    _ ≤ _ := h N κ j hN hj hjN

private theorem singletonFourierProfile_decay (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ : ℝ) (j : ℕ),
      1 ≤ Real.log (N : ℝ) → 2 ≤ Real.log ((2 : ℝ)^j) → (2 : ℝ)^j ≤ 2*N →
      ∀ ξ : ℝ, ‖𝓕 (singletonFourierProfile N κ j) ξ‖ ≤
        (C*Real.log (N : ℝ)^(6*k))/(1+|ξ|)^k := by
  obtain ⟨B,hB,hBase⟩ := singletonFourierProfile_pow_bound 0
  obtain ⟨C,hC,hPow⟩ := singletonFourierProfile_pow_bound k
  refine ⟨2^k*(B+C),by positivity,fun N κ j hN hj hjN ξ => ?_⟩
  let f := singletonFourierProfile N κ j
  let L := Real.log (N : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hN
  have hξ : 0 < 1+|ξ| := by positivity
  apply (le_div_iff₀ (pow_pos hξ _)).mpr
  by_cases hlo : |ξ| ≤ 1
  · have hbase : ‖𝓕 f ξ‖ ≤ B := by simpa only [Nat.mul_zero,pow_zero,mul_one,one_mul] using hBase N κ j hN hj hjN ξ
    calc
      _ ≤ B*2^k := mul_le_mul hbase (pow_le_pow_left₀ hξ.le (by linarith only [hlo]) _)
        (by positivity) hB
      _ ≤ (B+C)*2^k := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity)
      _ = 2^k*(B+C) := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN)
  · have hlarge : 1 ≤ |ξ| := (lt_of_not_ge hlo).le
    calc
      _ ≤ ‖𝓕 f ξ‖*(2*|ξ|)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ.le (by linarith only [hlarge]) _) (norm_nonneg _)
      _ = 2^k*(|ξ|^k*‖𝓕 f ξ‖) := by rw [mul_pow]; ring
      _ ≤ 2^k*(C*L^(6*k)) := mul_le_mul_of_nonneg_left (hPow N κ j hN hj hjN ξ) (by positivity)
      _ = (2^k*C)*L^(6*k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) (by positivity)) (by positivity)

/-- The exact F043 singleton Fourier profile has polynomial log mass and
arbitrary log accuracy beyond the retained cutoff `1 + (log N)^8`. -/
theorem singletonFourierProfile_truncation_budget (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ : ℝ) (j : ℕ),
      1 ≤ Real.log (N : ℝ) → 2 ≤ Real.log ((2 : ℝ)^j) → (2 : ℝ)^j ≤ 2*N →
      let F := 𝓕 (singletonFourierProfile N κ j)
      let L := Real.log (N : ℝ)
      Integrable F ∧ (∫ ξ, ‖F ξ‖) ≤ C*L^12 ∧
        (∫ ξ in {ξ : ℝ | 1+L^8 < |ξ|}, ‖F ξ‖) ≤ C/L^P := by
  let r := P+12
  obtain ⟨B,hB,hBase⟩ := singletonFourierProfile_decay 2
  obtain ⟨D,hD,hTail⟩ := singletonFourierProfile_decay (r+2)
  let G (ξ : ℝ) := (1+‖ξ‖) ^ (-(2 : ℝ))
  have hG : Integrable G := integrable_one_add_norm (by norm_num)
  have hG0 (ξ : ℝ) : 0 ≤ G ξ := Real.rpow_nonneg (by positivity) _
  let I := ∫ ξ, G ξ
  have hI : 0 ≤ I := integral_nonneg hG0
  let C := (B+D)*I
  refine ⟨C,by positivity,?_⟩
  intro N κ j hN hj hjN F L
  let S := {ξ : ℝ | 1+L^8 < |ξ|}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hL : 0 < L := zero_lt_one.trans_le hN
  have hGr (ξ : ℝ) : G ξ = ((1+|ξ|)^2)⁻¹ := by
    rw [show G ξ = (1+|ξ|)^(-(2 : ℝ)) by simp only [G,Real.norm_eq_abs], Real.rpow_neg (by positivity), Real.rpow_ofNat]
  have hFcont : Continuous F := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂
    (by simpa only [iteratedDeriv_zero] using integrable_iteratedDeriv_singleton N κ j 0)
  have hDom : Integrable (fun ξ => (B*L^12)*G ξ) := hG.const_mul _
  have hPoint (ξ : ℝ) : ‖F ξ‖ ≤ (B*L^12)*G ξ := by
    rw [hGr]
    simpa only [div_eq_mul_inv,Nat.reduceMul] using hBase N κ j hN hj hjN ξ
  have hF : Integrable F := hDom.mono' hFcont.aestronglyMeasurable (Eventually.of_forall hPoint)
  refine ⟨hF,?_ ,?_⟩
  · calc
      _ ≤ ∫ ξ, (B*L^12)*G ξ := integral_mono hF.norm hDom hPoint
      _ = (B*I)*L^12 := by rw [integral_const_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hI) (by positivity)
  · have hHigh (ξ : ℝ) (hξ : ξ ∈ S) : ‖F ξ‖ ≤ (D/L^P)*G ξ := by
      have hξ' : 0 < 1+|ξ| := by positivity
      have hξL : L^8 ≤ 1+|ξ| := by change 1+L^8 < |ξ| at hξ; linarith only [hξ]
      have hScale : (L^P)*L^(6*(r+2)) ≤ (1+|ξ|)^r := by
        rw [← pow_add]
        calc
          _ ≤ L^(8*r) := pow_le_pow_right₀ hN (by dsimp [r]; omega)
          _ = (L^8)^r := pow_mul _ _ _
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hξL _
      have hRatio : (D*L^(6*(r+2)))/(1+|ξ|)^r ≤ D/L^P := by
        rw [div_le_div_iff₀ (pow_pos hξ' _) (pow_pos hL _)]
        calc
          _ = D*(L^P*L^(6*(r+2))) := by ring
          _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hScale hD
      calc
        _ ≤ (D*L^(6*(r+2)))/(1+|ξ|)^(r+2) := hTail N κ j hN hj hjN ξ
        _ = ((D*L^(6*(r+2)))/(1+|ξ|)^r)*G ξ := by
          rw [hGr, pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hRatio (hG0 ξ)
    have hDG : Integrable (fun ξ => (D/L^P)*G ξ) := hG.const_mul _
    change (∫ ξ in S, ‖F ξ‖) ≤ _
    calc
      _ ≤ ∫ ξ in S, (D/L^P)*G ξ := setIntegral_mono_on hF.norm.integrableOn hDG.integrableOn hS hHigh
      _ ≤ ∫ ξ, (D/L^P)*G ξ := setIntegral_le_integral hDG
        (Eventually.of_forall (fun ξ => mul_nonneg (by positivity) (hG0 ξ)))
      _ = (D*I)/L^P := by rw [integral_const_mul]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hI) (by positivity)


open PrimeProducts.MellinInsertion20261028
open P3BActualSmoothFourierInsertion
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open private natMellin_eq_exp from ImbalancedChen.P3BActualSmoothFourierInsertion

private def singletonFrequency (ξ : ℝ) : ℝ := 2*Real.pi*ξ

private def singletonCenterPhase (j : ℕ) (ξ : ℝ) : ℂ :=
  Complex.exp (↑(-(singletonFrequency ξ * Real.log ((2 : ℝ)^j))) * Complex.I)

/-- The original singleton HB row after inserting the actual smooth chart
and the logarithmic denominator. -/
def singletonFourierBlockMass (K N : ℕ) (κ : ℝ) (j : ℕ) (o : Fin 3)
    (row : List Block) (m : ℕ) : ℂ :=
  if m = 0 then 0 else
    singletonFourierProfile N κ j (Real.log (m : ℝ) - Real.log ((2 : ℝ)^j)) *
      singletonRetainedMass (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) 0 o row m

private def singletonFourierModeMass (K j : ℕ) (o : Fin 3) (row : List Block)
    (ξ : ℝ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else singletonCenterPhase j ξ *
    singletonRetainedMass (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) (singletonFrequency ξ) o row m

theorem singletonFourierBlockMass_at_tuple (K N : ℕ) (κ : ℝ) (j : ℕ) (o : Fin 3)
    (row : List Block) (hN : 1 < N) (hj : 2 ≤ Real.log ((2:ℝ)^j)) (t : Fin 1 → Fin (N+1))
    (hp : 0 < (t 0).val) :
    singletonFourierBlockMass K N κ j o row (t 0).val =
      ((jointSingletonChartWeight 3 N κ j t / Real.log ((t 0).val : ℝ)) : ℝ) *
        (orderScalar o * blockCoefficient (singletonChartRoughness K j)
          ((2*(2:ℝ)^j)^(1/3:ℝ)) o.val (t 0).val row) := by
  simp only [singletonFourierBlockMass, if_neg hp.ne',
    singletonFourierProfile_at_tuple N κ j hN hj t hp,
    singletonRetainedMass, Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one]

theorem singletonFourierBlockMass_zero_above (K N : ℕ) (κ : ℝ) (j : ℕ) (o : Fin 3)
    (row : List Block) (hN : 1 < N) {m : ℕ} (hm : N ≤ m) :
    singletonFourierBlockMass K N κ j o row m = 0 := by
  have hmpos : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hmpos
  let X := (2 : ℝ)^j
  let W := jointSingletonWidth 3 N
  have hX : 0 < X := by positivity
  have hW : 0 < W := by
    unfold W jointSingletonWidth
    have h := Real.log_pos (by exact_mod_cast hN : 1 < (N : ℝ))
    positivity
  have hUp : exponentialRamp (N/W) (-(X/W)) (Real.log (m : ℝ)-Real.log X) = 0 := by
    unfold exponentialRamp
    rw [Real.exp_sub,Real.exp_log hm',Real.exp_log hX]
    have harg : ↑N/W + -(X/W)*(↑m/X) = ((N : ℝ)-m)/W := by field_simp; ring
    rw [harg]
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hm)) hW.le
  rw [singletonFourierBlockMass, if_neg hmpos.ne']
  let x := Real.log (m : ℝ)-Real.log X
  change (↑(exponentialRamp (N/W) (-(X/W)) x *
    exponentialRamp (-1) (X/(N : ℝ)^(1-κ)) x * (logWindow x * reciprocalLogFactor (Real.log X) x)) : ℂ)
    * _ = 0
  rw [hUp]
  simp only [zero_mul,Complex.ofReal_zero]

private theorem singletonFourierModeMass_phase (K j : ℕ) (o : Fin 3) (row : List Block)
    (ξ : ℝ) {m : ℕ} (hm : 0 < m) :
    singletonFourierModeMass K j o row ξ m =
      Complex.exp (↑(2*Real.pi*(Real.log (m : ℝ)-Real.log ((2 : ℝ)^j))*ξ) * Complex.I) *
        singletonRetainedMass (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) 0 o row m := by
  let a : ℂ := ↑(-(singletonFrequency ξ*Real.log ((2 : ℝ)^j)))*Complex.I
  let b : ℂ := ↑(singletonFrequency ξ*Real.log (m : ℝ))*Complex.I
  let c : ℂ := ↑(2*Real.pi*(Real.log (m : ℝ)-Real.log ((2 : ℝ)^j))*ξ)*Complex.I
  have hPhase : Complex.exp a*Complex.exp b = Complex.exp c := by
    rw [← Complex.exp_add]
    congr 1
    unfold a b c singletonFrequency
    push_cast
    ring
  unfold singletonFourierModeMass
  rw [if_neg hm.ne']
  unfold singletonRetainedMass
  rw [natMellin_eq_exp hm]
  simp only [Complex.ofReal_zero,mul_zero,Complex.cpow_zero,mul_one]
  change Complex.exp a*(_*Complex.exp b) = Complex.exp c*_
  rw [← hPhase]
  ring

/-- Fourier inversion returns the original signed singleton block, with
the unchanged complete-product kernel and marked moduli. -/
theorem finiteProductSignedError_singleton_eq_fourier_integral
    (K N : ℕ) (κ : ℝ) (j : ℕ) (o : Fin 3) (row : List Block)
    (B Q : Finset ℕ) (rho : ℕ → ℂ)
    (hN : 1 ≤ Real.log (N : ℝ)) (hj : 2 ≤ Real.log ((2 : ℝ)^j)) (hjN : (2:ℝ)^j ≤ 2*N) :
    finiteProductSignedError B Q N rho (singletonFourierBlockMass K N κ j o row) =
      ∫ ξ, 𝓕 (singletonFourierProfile N κ j) ξ *
        finiteProductSignedError B Q N rho (singletonFourierModeMass K j o row ξ) := by
  let f := singletonFourierProfile N κ j
  let A := 𝓕 f
  let M := singletonFourierModeMass K j o row
  let u := singletonRetainedMass (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) 0 o row
  obtain ⟨_, _, hBudget⟩ := singletonFourierProfile_truncation_budget 0
  have hA : Integrable A := (hBudget N κ j hN hj hjN).1
  have hf := (singletonFourierProfile_contDiff N κ j).continuous
  have hInv : 𝓕⁻ A = f := hf.fourierInv_fourier_eq
    (hf.integrable_of_hasCompactSupport (singletonFourierProfile_compact N κ j)) hA
  have hRep (m : ℕ) :
      singletonFourierBlockMass K N κ j o row m = ∫ ξ, A ξ * M ξ m := by
    by_cases hm : m = 0
    · simp [singletonFourierBlockMass,M,singletonFourierModeMass,hm]
    have hp := Nat.pos_of_ne_zero hm
    let x := Real.log (m : ℝ)-Real.log ((2:ℝ)^j)
    change (if m = 0 then 0 else f x*u m) = _
    rw [if_neg hm, ← congrFun hInv x, Real.fourierInv_eq', ← integral_mul_const]
    congr 1
    funext ξ
    dsimp only [M]
    rw [singletonFourierModeMass_phase _ _ _ _ _ hp, smul_eq_mul, Real.inner_apply]
    have hPhase : Complex.exp (↑(2*Real.pi*(ξ*x))*Complex.I) =
        Complex.exp (↑(2*Real.pi*(Real.log (m : ℝ)-Real.log ((2 : ℝ)^j))*ξ)*Complex.I) := by
      congr 1
      unfold x
      push_cast
      ring
    rw [hPhase]
    change _ = A ξ * (_ * u m)
    ring
  have hInt (m : ℕ) : Integrable (fun ξ => A ξ*M ξ m) := by
    by_cases hm : m = 0
    · simp [M,singletonFourierModeMass,hm]
    dsimp only [M]
    simp_rw [singletonFourierModeMass_phase _ _ _ _ _ (Nat.pos_of_ne_zero hm)]
    have hphase : Continuous (fun ξ : ℝ =>
        Complex.exp (↑(2*Real.pi*(Real.log (m : ℝ)-Real.log ((2 : ℝ)^j))*ξ)*Complex.I)*u m) := by
      fun_prop
    refine (hA.norm.mul_const ‖u m‖).mono' (hA.aestronglyMeasurable.mul hphase.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, u, le_rfl]
  let P := Q ×ˢ B
  let c (p : ℕ × ℕ) := rho p.1*finiteProductKernel p.1 N p.2
  have hFunc (v : ℕ → ℂ) :
      finiteProductSignedError B Q N rho v = functional P c (fun p => v p.2) := by
    simp only [finiteProductSignedError,functional,P,c,sum_product,mul_sum]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro m _
    ring
  change _ = ∫ ξ, A ξ * finiteProductSignedError B Q N rho (M ξ)
  rw [hFunc, show (fun p : ℕ × ℕ => singletonFourierBlockMass K N κ j o row p.2) =
    (fun p : ℕ × ℕ => ∫ ξ, A ξ*M ξ p.2) from funext (fun p => hRep p.2)]
  rw [functional_integral P c (fun ξ p => A ξ*M ξ p.2) (fun p _ => hInt p.2)]
  simp_rw [functional_mul, ← hFunc]


open P3BActualHBBlockNorm P3BActualHBFactorTupleCard P3BSignedDivisorMomentBudget
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open private orderScalar_norm_le from ImbalancedChen.P3BActualBlockFibreDivisorMass

private theorem singleton_retained_norm_le
    (K Y j : ℕ) (o : Fin 3) (row : List Block) (τ : ℝ)
    (m : ℕ) (hm : 0 < m) (hmY : m ≤ Y) :
    ‖singletonRetainedMass (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) τ o row m‖ ≤
      (3*(1+Real.log (Y : ℝ)))*(fouvryTau 6 m : ℝ) := by
  let z := singletonChartRoughness K j
  let y := (2*(2:ℝ)^j)^(1/3:ℝ)
  have hLog := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmY)
  have hTau : (fouvryTau (2*(o.val+1)) m : ℝ) ≤ (fouvryTau 6 m : ℝ) := by
    have hh : Monotone (fun k : ℕ => fouvryTau k m) :=
      monotone_nat_of_le_succ (fun k => fouvryTau_le_succ k m)
    exact_mod_cast hh (by omega : 2*(o.val+1) ≤ 6)
  have h := norm_blockCoefficient_le_log_mul_card z y o.val m row
  rw [card_factorTuples_eq_fouvryTau] at h
  rw [singletonRetainedMass,natMellin_eq_exp hm,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  calc
    _ ≤ 3*((1+Real.log (m : ℝ))*(fouvryTau (2*(o.val+1)) m : ℝ)) :=
      mul_le_mul (orderScalar_norm_le o) h (norm_nonneg _) (by norm_num)
    _ ≤ 3*((1+Real.log (Y : ℝ))*(fouvryTau 6 m : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (by linarith only [hLog]) hTau (Nat.cast_nonneg _)
        (add_nonneg zero_le_one (Real.log_natCast_nonneg _))
    _ = _ := by ring

/-- The original singleton mode has a frequency-independent envelope
for the Fourier tail, on any finite subset of the physical modulus cap. -/
private theorem eventually_singleton_row_tail_envelope (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (j : ℕ) (o : Fin 3) (row : List Block) (Q : Finset ℕ) (rho : ℕ → ℂ),
      Q ⊆ Ioc 0 ⌊(N : ℝ)^(153/256 : ℝ)⌋₊ → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
      ∀ τ : ℝ,
      ‖finiteProductSignedError (Icc 1 (64*N)) Q N rho
        (singletonRetainedMass (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) τ o row)‖ ≤
        C*(N : ℝ)*Real.log (N : ℝ)^36 := by
  let Z := 2+Real.log (64 : ℝ)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let C := (3*Z)*(32*(Z^35+2*Z^3)+256*Z^5+1)
  refine ⟨C,by positivity,?_⟩
  filter_upwards [eventually_fouvryTau_le_rpow (k := 6) (by norm_num) (by norm_num : 0 < (1/4 : ℝ)),
    eventually_one_le_nat_log, eventually_ge_atTop (1 : ℕ)] with N hTau hL hN
  intro j o row Q rho hQ hRho τ
  let Y := 64*N
  let A := 3*(1+Real.log (Y : ℝ))
  let R := (N : ℝ)^(153/256 : ℝ)
  let L := Real.log (N : ℝ)
  let V := 1+Real.log (Y : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hR : 1 ≤ R := Real.one_le_rpow hN1 (by norm_num)
  have hY : N ≤ Y := by dsimp [Y]; omega
  have hV : 0 ≤ V := add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  have hVcap : V ≤ Z*L := by
    unfold V Y Z L
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hNp.ne']
    nlinarith only [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 64))
      (sub_nonneg.mpr hL),hL]
  have hA : 0 ≤ A := by unfold A; positivity
  have hAcap : A ≤ (3*Z)*L := by change 3*V ≤ _; linarith only [hVcap]
  have hRLog : 1+Real.log R ≤ 2*L := by
    rw [show R = _ from rfl,Real.log_rpow hNp]
    linarith only [hL]
  have hRLog0 : 0 ≤ 1+Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
  have hDiag : (fouvryTau 6 N : ℝ)*R ≤ N := by
    calc
      _ ≤ (N : ℝ)^(1/4 : ℝ)*R := mul_le_mul_of_nonneg_right hTau (by positivity)
      _ = (N : ℝ)^(1/4+153/256 : ℝ) := by unfold R; rw [← Real.rpow_add hNp]
      _ ≤ (N : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = _ := Real.rpow_one _
  let v := singletonRetainedMass (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) τ o row
  have hBase := finiteProductSignedError_le_divisor_moments (Icc 1 Y) Q N Y 6 rho v
    hN hY (by norm_num) hA hR Subset.rfl hQ hRho fun m hm =>
      singleton_retained_norm_le K Y j o row τ m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
  have hPow (k b : ℕ) (hk : k ≤ b) : V^k ≤ Z^k*L^b := by
    calc
      _ ≤ (Z*L)^k := pow_le_pow_left₀ hV hVcap _
      _ = Z^k*L^k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk) (by positivity)
  have hOff : ((Y : ℝ)*V^35+2*((Y : ℝ)*V^3))/2 ≤
      (32*(Z^35+2*Z^3))*(N : ℝ)*L^35 := by
    have h1 := mul_le_mul_of_nonneg_left (hPow 35 35 le_rfl) (show 0 ≤ (Y : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hPow 3 35 (by norm_num)) (show 0 ≤ (Y : ℝ) by positivity)
    simp only [Y,Nat.cast_mul,Nat.cast_ofNat] at h1 h2 ⊢
    linarith only [h1,h2]
  have hMean : ((Y : ℝ)*V^5)*(1+Real.log R)^2 ≤ (256*Z^5)*(N : ℝ)*L^35 := by
    calc
      _ ≤ ((Y : ℝ)*(Z^5*L^33))*(2*L)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hPow 5 33 (by norm_num)) (by positivity))
          (pow_le_pow_left₀ hRLog0 hRLog _) (by positivity) (by positivity)
      _ = _ := by simp only [Y,Nat.cast_mul,Nat.cast_ofNat]; ring
  have hDiag' : (fouvryTau 6 N : ℝ)*R ≤ (N : ℝ)*L^35 :=
    hDiag.trans (le_mul_of_one_le_right hNp.le (one_le_pow₀ hL))
  change ‖finiteProductSignedError (Icc 1 Y) Q N rho v‖ ≤ C*(N:ℝ)*L^36
  apply hBase.trans
  norm_num only [Nat.reducePow,Nat.reduceSub] at *
  calc
    _ ≤ A*((32*(Z^35+2*Z^3))*(N : ℝ)*L^35) +
        A*((256*Z^5)*(N : ℝ)*L^35) + A*((N : ℝ)*L^35) := by
      apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left hOff hA) ?_) ?_
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hMean hA
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hDiag' hA
    _ = A*((32*(Z^35+2*Z^3)+256*Z^5+1)*(N : ℝ)*L^35) := by ring
    _ ≤ ((3*Z)*L)*((32*(Z^35+2*Z^3)+256*Z^5+1)*(N : ℝ)*L^35) :=
      mul_le_mul_of_nonneg_right hAcap (by positivity)
    _ = _ := by dsimp [C]; ring


/-- An actual occupied singleton block returns at any requested logarithmic
order. The only retained input is the estimate on the same physical moduli
through the proved Fourier cutoff. The arithmetic tail is paid here. -/
theorem eventually_actual_singleton_block_fourier_log_saving
    (K P : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ κ j o row Q rho,
      2 ≤ Real.log ((2 : ℝ)^j) → (2:ℝ)^j ≤ 2*N →
      Q ⊆ Ioc 0 ⌊(N : ℝ)^(153/256 : ℝ)⌋₊ → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
      (∀ τ : ℝ, |τ| ≤ 2*Real.pi*(1+Real.log (N : ℝ)^8) →
        ‖finiteProductSignedError (Icc 1 (64*N)) Q N rho
          (singletonRetainedMass (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) τ o row)‖ ≤
          D*(N : ℝ)/Real.log (N : ℝ)^(P+12)) →
      ‖finiteProductSignedError (Icc 1 (64*N)) Q N rho (singletonFourierBlockMass K N κ j o row)‖ ≤
        C*(N : ℝ)/Real.log (N : ℝ)^P := by
  obtain ⟨M,hM,hAll⟩ := eventually_singleton_row_tail_envelope K
  obtain ⟨A,hA,hProfile⟩ := singletonFourierProfile_truncation_budget (P+36)
  refine ⟨A*(D+M),by positivity,?_⟩
  filter_upwards [hAll,eventually_one_le_nat_log] with N hAllN hLog
  intro κ j o row Q rho hj hjN hQ hrho hLow
  let L := Real.log (N : ℝ)
  let B := Icc 1 (64*N)
  let F := 𝓕 (singletonFourierProfile N κ j)
  let E (ξ : ℝ) := finiteProductSignedError B Q N rho (singletonFourierModeMass K j o row ξ)
  let S : Set ℝ := {ξ : ℝ | |ξ| ≤ 1+L^8}
  have hS : MeasurableSet S := (isClosed_le continuous_abs continuous_const).measurableSet
  have hSc : Sᶜ = {ξ : ℝ | 1+L^8 < |ξ|} := by ext ξ; simp [S,not_le]
  have hL : 0 < L := zero_lt_one.trans_le hLog
  obtain ⟨hF,hL1,hTail⟩ := hProfile N κ j hLog hj hjN
  have hMode (ξ : ℝ) : E ξ = singletonCenterPhase j ξ *
      finiteProductSignedError B Q N rho
        (singletonRetainedMass (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ))
          (singletonFrequency ξ) o row) := by
    simp only [E,finiteProductSignedError,mul_sum]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro m hm
    have hm' : m ≠ 0 := Nat.ne_of_gt ((mem_Icc.mp hm).1 : 0 < m)
    simp only [singletonFourierModeMass,if_neg hm']
    ring
  have hPhase (ξ : ℝ) : ‖singletonCenterPhase j ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let d := D*(N : ℝ)/L^(P+12)
  let m := M*(N : ℝ)*L^36
  have hd : 0 ≤ d := by positivity
  have hm : 0 ≤ m := by positivity
  have hLow' (ξ : ℝ) (hξ : ξ ∈ S) : ‖E ξ‖ ≤ d := by
    rw [hMode,norm_mul,hPhase,one_mul]
    have hFreq : |singletonFrequency ξ| ≤ 2*Real.pi*(1+L^8) := by
      rw [singletonFrequency,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
      exact mul_le_mul_of_nonneg_left hξ (by positivity)
    exact hLow _ hFreq
  have hAll' (ξ : ℝ) : ‖E ξ‖ ≤ m := by
    rw [hMode,norm_mul,hPhase,one_mul]
    exact hAllN j o row Q rho hQ hrho (singletonFrequency ξ)
  let g₁ (ξ : ℝ) := ‖F ξ‖*d
  let g₂ (ξ : ℝ) := ‖F ξ‖*m
  have hg₁ : Integrable g₁ := hF.norm.mul_const d
  have hg₂ : Integrable g₂ := hF.norm.mul_const m
  have hDom : Integrable (S.indicator g₁ + Sᶜ.indicator g₂) :=
    (hg₁.indicator hS).add (hg₂.indicator hS.compl)
  have hBound (ξ : ℝ) : ‖F ξ*E ξ‖ ≤ S.indicator g₁ ξ + Sᶜ.indicator g₂ ξ := by
    rw [norm_mul]
    by_cases hξ : ξ ∈ S
    · have hc : ξ ∉ Sᶜ := fun h => h hξ
      rw [Set.indicator_of_mem hξ,Set.indicator_of_notMem hc,add_zero]
      exact mul_le_mul_of_nonneg_left (hLow' ξ hξ) (norm_nonneg _)
    · have hc : ξ ∈ Sᶜ := hξ
      rw [Set.indicator_of_notMem hξ,Set.indicator_of_mem hc,zero_add]
      exact mul_le_mul_of_nonneg_left (hAll' ξ) (norm_nonneg _)
  have hL1' : (∫ ξ in S, ‖F ξ‖) ≤ A*L^12 :=
    (setIntegral_le_integral hF.norm (Eventually.of_forall fun ξ => norm_nonneg _)).trans hL1
  have hTail' : (∫ ξ in Sᶜ, ‖F ξ‖) ≤ A/L^(P+36) := by rw [hSc]; exact hTail
  rw [finiteProductSignedError_singleton_eq_fourier_integral K N κ j o row _ Q rho hLog hj hjN]
  change ‖∫ ξ, F ξ*E ξ‖ ≤ _
  calc
    _ ≤ ∫ ξ, ‖F ξ*E ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, (S.indicator g₁ + Sᶜ.indicator g₂) ξ :=
      integral_mono_of_nonneg (Eventually.of_forall fun ξ => norm_nonneg _) hDom
        (Eventually.of_forall hBound)
    _ = (∫ ξ in S, ‖F ξ‖)*d + (∫ ξ in Sᶜ, ‖F ξ‖)*m := by
      change (∫ ξ, S.indicator g₁ ξ + Sᶜ.indicator g₂ ξ) = _
      rw [integral_add (hg₁.indicator hS) (hg₂.indicator hS.compl),
        integral_indicator hS,integral_indicator hS.compl]
      exact congrArg₂ (· + ·) (integral_mul_const _ _) (integral_mul_const _ _)
    _ ≤ (A*L^12)*d + (A/L^(P+36))*m :=
      add_le_add (mul_le_mul_of_nonneg_right hL1' hd) (mul_le_mul_of_nonneg_right hTail' hm)
    _ = _ := by
      change _ = (A*(D+M))*(N : ℝ)/L^P
      unfold d m
      rw [pow_add L P 12,pow_add L P 36]
      field_simp

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
