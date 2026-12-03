import ImbalancedChen.P3BActualSingletonChartSum
import ImbalancedChen.Part3ProperPowerChartSum

/-! Return F043 to the original C prime singleton. The rank-one
Heath–Brown identity and the prime-power subtraction use exactly the
same marked moduli, signed coefficient, and primitive-coprime mean. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler
noncomputable section
open Classical Filter Finset MeasureTheory Part3 P4B
open scoped BigOperators Topology
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open P3BActualSmoothFourierInsertion P3BActualSmoothChartPartition
open P3BActualSmoothProjectedOrderWords P3BActualSmoothBlockOrders
open Part3.RoughSlotCharacterLift20261026b Part3.ProperPowerChartSum
open private jointSingletonUpper jointSingletonTrim from ImbalancedChen.P3BActualJointSingleton
open private occupied_singleton_chart_bounds eventually_singleton_rough_budget
  from ImbalancedChen.P3BActualSingletonOneLong
open private active_fourierBlockMass_has_witness from ImbalancedChen.P3BActualSingletonChartSum
open private roughOrderWordSum_div_eq_fixedBank blockOrderQuotient
  from ImbalancedChen.P3BActualSmoothBlockOrders
open private finiteProductSignedError_congr finiteProductSignedError_sum
  from ImbalancedChen.Part3PrimeProductChartTransfer
set_option autoImplicit false
set_option maxRecDepth 8000

private theorem singletonCutoff_one (x : ℝ) (hx : x ≤ 1) : dyadicCutoff x = 1 :=
  smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hx)

private theorem singletonCutoff_zero (x : ℝ) (hx : 2 ≤ x) : dyadicCutoff x = 0 :=
  smoothGateUpperStep_eq_zero (by norm_num) (by linarith)

private theorem singletonCutoff_range (x : ℝ) : dyadicCutoff x ∈ Set.Icc (0 : ℝ) 1 :=
  smoothGateUpperStep_bounds 1 (1-x)

private theorem singleton_weight_bounds (N : ℕ) (κ : ℝ) (t : Fin 1 → Fin (N+1)) :
    jointSingletonSmoothWeight 3 N κ t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold jointSingletonSmoothWeight
  unfold jointSingletonUpper jointSingletonTrim
  exact ⟨mul_nonneg (smoothGateUpperStep_nonneg _ _) (smoothGateUpperStep_nonneg _ _),
    mul_le_one₀ (smoothGateUpperStep_le_one _ _) (smoothGateUpperStep_nonneg _ _)
      (smoothGateUpperStep_le_one _ _)⟩

private theorem singleton_trim_support {N : ℕ} {κ : ℝ} {t : Fin 1 → Fin (N+1)}
    (hN : 0 < N) (ht : jointSingletonSmoothWeight 3 N κ t ≠ 0) :
    (N : ℝ)^(1-κ) < ((t 0).val : ℝ) := by
  have h := (mul_ne_zero_iff.mp ht).2
  unfold jointSingletonTrim at h
  have hpos : 0 < (N : ℝ)^(1-κ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have harg := smoothGateUpperStep_nonzero_support (by norm_num : (0 : ℝ) < 1) h
  simp only [labelledProduct,Fin.prod_univ_one] at harg
  have hr : 1 < ((t 0).val : ℝ)/(N : ℝ)^(1-κ) := by linarith only [harg]
  simpa only [one_mul] using (lt_div_iff₀ hpos).mp hr

private theorem singleton_chart_window {N j : ℕ} {κ : ℝ} {t : Fin 1 → Fin (N+1)}
    (ht : jointSingletonChartWeight 3 N κ j t ≠ 0) :
    ((t 0).val : ℝ) < 2*(2 : ℝ)^j := by
  have hwindow : originalDyadicWindow dyadicCutoff (j : ℤ) ((t 0).val : ℝ) ≠ 0 := by
    simpa only [originalDyadicChartWeight,Fin.prod_univ_one,zero_add] using (mul_ne_zero_iff.mp ht).2
  have h := (originalDyadicWindow_support dyadicCutoff (j : ℤ) ((t 0).val : ℝ)
    singletonCutoff_one singletonCutoff_zero hwindow).2
  rw [zpow_natCast] at h
  exact (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mp h

private theorem singleton_chart_log_scale {N j : ℕ} {κ : ℝ} {t : Fin 1 → Fin (N+1)}
    (hN : 0 < N) (hGrow : 2*Real.exp 2 ≤ (N : ℝ)^(1-κ))
    (ht : jointSingletonChartWeight 3 N κ j t ≠ 0) : 2 ≤ Real.log ((2 : ℝ)^j) := by
  obtain ⟨hlo,_⟩ := occupied_singleton_chart_bounds hN ht
  have h : Real.exp 2 ≤ (2:ℝ)^j := by linarith only [hGrow,hlo]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h

private theorem rough_singleton_nonneg (K j : ℕ) : 0 ≤ singletonChartRoughness K j := by
  unfold singletonChartRoughness roughChartCutoff
  positivity

private def singletonRoughMask (K j p : ℕ) : ℝ :=
  if p.Coprime (smallProduct (singletonChartRoughness K j)) then 1 else 0

private theorem singletonRoughMask_range (K j p : ℕ) : singletonRoughMask K j p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold singletonRoughMask
  split_ifs <;> norm_num

private theorem cast_singletonRoughMask (K j p : ℕ) :
    (singletonRoughMask K j p : ℂ) = roughOneSlot (singletonChartRoughness K j) p := by
  rw [roughOneSlot_eq_coprime_indicator (rough_singleton_nonneg K j)]
  simp only [singletonRoughMask,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]

private theorem singletonRoughMask_prime (K j p : ℕ) (hp : p.Prime)
    (hz : singletonChartRoughness K j < (p : ℝ)) : singletonRoughMask K j p = 1 := by
  apply Complex.ofReal_injective
  rw [cast_singletonRoughMask,Complex.ofReal_one,roughOneSlot,if_pos]
  intro ℓ hℓ hd
  have he := (Nat.dvd_prime_two_le hp hℓ.two_le).mp hd
  simpa only [he] using hz

private theorem eventually_singleton_rough_below_chart (K : ℕ) {κ : ℝ} (hκ : κ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, ∀ t : Fin 1 → Fin (N+1),
      jointSingletonChartWeight 3 N κ j t ≠ 0 → singletonChartRoughness K j < ((t 0).val : ℝ) := by
  let a := 1-κ
  have ha : 0 < a := sub_pos.mpr hκ
  let C := max 1 (4/a)
  have hL : ∀ᶠ N : ℕ in atTop, C ≤ Real.log (Real.log (N : ℝ)) :=
    (((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  have hGrow : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ)^(a/2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < a/2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_singleton_rough_budget K ha,hL,hGrow,eventually_ge_atTop (2:ℕ)]
    with N hR hLog hGrowN hN
  intro j t ht
  let L := Real.log (Real.log (N : ℝ))
  let z := singletonChartRoughness K j
  let T := (N : ℝ)^(a/2)
  have hn : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hLv : 1 ≤ L := (le_max_left _ _).trans hLog
  have hLC : 4/a ≤ L := (le_max_right _ _).trans hLog
  have hPow : L ≤ L^3 := by simpa only [pow_one] using (pow_le_pow_right₀ hLv (by norm_num : 1 ≤ 3))
  have hInv : 2/L^3 ≤ a/2 := by
    have h := (div_le_iff₀ ha).mp (hLC.trans hPow)
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hLv) _)).mpr
    linarith only [h]
  obtain ⟨hj1,hj2⟩ := occupied_singleton_chart_bounds hn ht
  obtain ⟨_,hFloor⟩ := hR j hj1 hj2
  calc
    z < (⌊z⌋₊ : ℝ)+1 := Nat.lt_floor_add_one _
    _ ≤ (N : ℝ)^(2/L^3)+1 := add_le_add hFloor le_rfl
    _ ≤ T+1 := add_le_add (Real.rpow_le_rpow_of_exponent_le hN1 hInv) le_rfl
    _ ≤ T*T := by
      have ht : 2 ≤ T := hGrowN
      exact (by linarith only [ht] : T+1 ≤ 2*T).trans
        (mul_le_mul_of_nonneg_right ht (by positivity))
    _ = (N : ℝ)^a := by unfold T; rw [← Real.rpow_add (by positivity)]; congr 1; ring
    _ < ((t 0).val : ℝ) := singleton_trim_support hn (mul_ne_zero_iff.mp ht).1

private theorem chart_bank_singleton_sum {V : Type*} [AddCommMonoid V] (N : ℕ)
    (f : (Fin 1 → ℕ) → V) :
    (∑ j ∈ originalChartBank 1 (N : ℝ), f j) =
      ∑ j ∈ range (originalChartHeight (N : ℝ)), f (fun _ => j) := by
  refine sum_bij (fun j _ => j 0) ?_ ?_ ?_ ?_
  · intro j hj
    exact Fintype.mem_piFinset.mp hj 0
  · intro j _ k _ h
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi] using h
  · intro j hj
    exact ⟨fun _ => j,Fintype.mem_piFinset.mpr (fun _ => hj),rfl⟩
  · intro j _
    congr 1
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp only [hi]

private theorem singletonLambda_fibre (N m : ℕ) (W : (Fin 1 → Fin (N+1)) → ℝ)
    (p : Fin 1 → Fin (N+1)) (hp : (p 0).val = m) :
    labelledVonMangoldtProductMass 1 N W m =
      (↑(W p * vonMangoldtOverLog m) : ℂ) := by
  unfold labelledVonMangoldtProductMass finiteProductMass
  rw [sum_eq_single p]
  · simp only [labelledProduct,Fin.prod_univ_one,hp,if_true,labelledVonMangoldtWeight]
  · intro t _ hne
    apply if_neg
    intro ht
    apply hne
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    apply Fin.ext
    simpa only [labelledProduct,Fin.prod_univ_one,hp] using ht
  · intro h
    exact (h (mem_univ p)).elim

private theorem singletonLambda_fibre_outside (N m : ℕ) (W : (Fin 1 → Fin (N+1)) → ℝ)
    (hm : N < m) : labelledVonMangoldtProductMass 1 N W m = 0 := by
  unfold labelledVonMangoldtProductMass finiteProductMass
  apply sum_eq_zero
  intro t _
  apply if_neg
  have h := Nat.le_of_lt_succ (t 0).isLt
  simp only [labelledProduct,Fin.prod_univ_one]
  omega

private theorem singleton_chart_HB_fibre {K N : ℕ} {κ : ℝ} {j : ℕ}
    (hN : 2 ≤ N) (hGrow : 2*Real.exp 2 ≤ (N : ℝ)^(1-κ)) {m : ℕ} (hm : 0 < m) :
    labelledVonMangoldtProductMass 1 N
      (fun t => jointSingletonChartWeight 3 N κ j t * singletonRoughMask K j (t 0).val) m =
      ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)), singletonFourierBlockMass K N κ j o row m := by
  by_cases hmN : m ≤ N
  · let p : Fin 1 → Fin (N+1) := fun _ => ⟨m,Nat.lt_succ_of_le hmN⟩
    let X := (2 : ℝ)^j
    let y := (2*X)^(1/3:ℝ)
    let z := singletonChartRoughness K j
    let W := jointSingletonChartWeight 3 N κ j p
    have hp : (p 0).val = m := rfl
    rw [singletonLambda_fibre N m _ p hp]
    change (↑(W*singletonRoughMask K j m*vonMangoldtOverLog m) : ℂ) = _
    have hz := rough_singleton_nonneg K j
    by_cases hj : 2 ≤ Real.log X
    · have hEval (o : Fin 3) (row : List Block) :
          singletonFourierBlockMass K N κ j o row m = (W:ℂ)*blockOrderQuotient z y o m row := by
        have h := singletonFourierBlockMass_at_tuple K N κ j o row (by omega) hj p (by rwa [hp])
        rw [hp] at h
        rw [h]
        unfold blockOrderQuotient orderScalar
        change (↑(W/Real.log m):ℂ)*_ = _
        rw [Complex.ofReal_div]
        ring
      simp_rw [hEval,← mul_sum,← roughOrderWordSum_div_eq_fixedBank _ _ _ hmN]
      by_cases hW : W = 0
      · simp only [hW,zero_mul,Complex.ofReal_zero]
      have hBound := (singleton_chart_window (show jointSingletonChartWeight 3 N κ j p ≠ 0 from hW)).le
      rw [hp] at hBound
      have hHB := heathBrown_three_at_original_scale (show 0 ≤ X by positivity) hBound
      have hSum :
          (∑ o : Fin 3, roughOrderWordSum z y o m) =
            (ArithmeticFunction.vonMangoldt m : ℂ)*roughOneSlot z m := by
        simp_rw [show ∀ o : Fin 3, roughOrderWordSum z y o m =
            (heathBrownThreeTerm y o m : ℂ)*roughOneSlot z m from
          fun o => (heathBrownThreeTerm_mul_roughOneSlot_eq_sum_words hz y o m).symm]
        rw [← sum_mul,← Complex.ofReal_sum,sum_heathBrownThreeTerm,hHB]
      rw [← sum_div,hSum]
      simp only [vonMangoldtOverLog,Complex.ofReal_mul,Complex.ofReal_div,cast_singletonRoughMask]
      ring
    · have hNone (t : Fin 1 → Fin (N+1)) : jointSingletonChartWeight 3 N κ j t = 0 :=
        not_ne_iff.mp (fun ht => hj (singleton_chart_log_scale (by omega) hGrow ht))
      have hZero (o : Fin 3) (row : List Block) : singletonFourierBlockMass K N κ j o row m = 0 := by
        by_contra hn
        obtain ⟨t,ht,_⟩ := active_fourierBlockMass_has_witness hN hGrow hm hn
        exact ht (hNone t)
      have hW : W = 0 := hNone p
      simp only [hW,hZero,zero_mul,Complex.ofReal_zero,sum_const_zero]
  · rw [singletonLambda_fibre_outside _ _ _ (lt_of_not_ge hmN)]
    simp only [singletonFourierBlockMass_zero_above K N κ j _ _ (by omega) (le_of_lt (lt_of_not_ge hmN)),
      sum_const_zero]

private theorem singleton_chart_signed_identity (K N : ℕ) (κ : ℝ) (j : ℕ)
    (Q : Finset ℕ) (rho : ℕ → ℝ) (hN : 2 ≤ N)
    (hGrow : 2*Real.exp 2 ≤ (N : ℝ)^(1-κ))
    (hRough : ∀ t : Fin 1 → Fin (N+1), jointSingletonChartWeight 3 N κ j t ≠ 0 →
      singletonChartRoughness K j < ((t 0).val : ℝ)) :
    let B := Icc 1 (64*N)
    let W := jointSingletonChartWeight 3 N κ j
    let W' := fun t => W t * singletonRoughMask K j (t 0).val
    (primeProductSignedError 1 N N Q rho W : ℂ) =
      (∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)),
        finiteProductSignedError B Q N (fun q => (rho q : ℂ))
          (singletonFourierBlockMass K N κ j o row)) -
      finiteProductSignedError B Q N (fun q => (rho q : ℂ)) (labelledProperPowerResidual 1 N W') := by
  intro B W W'
  have hSame (t : Fin 1 → Fin (N+1)) (ht : t ∈ labelledPrimeTuples 1 N) : W t = W' t := by
    by_cases hw : W t = 0
    · simp only [W',hw,zero_mul]
    · have hp := (mem_filter.mp ht).2 (0 : Fin 1)
      change W t = W t * singletonRoughMask K j (t 0).val
      rw [singletonRoughMask_prime K j _ hp (hRough t hw),mul_one]
  have hPrime :
      primeProductSignedError 1 N N Q rho W = primeProductSignedError 1 N N Q rho W' := by
    unfold primeProductSignedError
    apply sum_congr rfl
    intro q _
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [hSame t ht]
  have hSupport (t : Fin 1 → Fin (N+1)) (ht : t ∈ labelledPrimeTuples 1 N) (_ : W' t ≠ 0) :
      labelledProduct t ∈ B := by
    have hp := (mem_filter.mp ht).2 (0 : Fin 1)
    simp only [B,labelledProduct,Fin.prod_univ_one,mem_Icc]
    exact ⟨hp.pos,(Nat.le_of_lt_succ (t 0).isLt).trans (by omega)⟩
  rw [hPrime,primeProductSignedError_eq_vonMangoldt_sub_properPower 1 N N Q B rho W' hSupport]
  congr 1
  calc
    _ = finiteProductSignedError B Q N (fun q => (rho q : ℂ))
        (fun m => ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)),
          singletonFourierBlockMass K N κ j o row m) :=
      finiteProductSignedError_congr B Q N _ _ _ (fun m hm =>
        singleton_chart_HB_fibre hN hGrow (mem_Icc.mp hm).1)
    _ = _ := by rw [finiteProductSignedError_sum]; simp_rw [finiteProductSignedError_sum]

private theorem singleton_chart_bank_prime_identity (K N : ℕ) (κ : ℝ)
    (Q : Finset ℕ) (rho : ℕ → ℝ) (hN : 2 ≤ N)
    (hGrow : 2*Real.exp 2 ≤ (N : ℝ)^(1-κ))
    (hRough : ∀ j : ℕ, ∀ t : Fin 1 → Fin (N+1), jointSingletonChartWeight 3 N κ j t ≠ 0 →
      singletonChartRoughness K j < ((t 0).val : ℝ)) :
    let B := Icc 1 (64*N)
    let H := originalChartHeight (N : ℝ)
    let r := fun q => (rho q : ℂ)
    (primeProductSignedError 1 N N Q rho (jointSingletonSmoothWeight 3 N κ) : ℂ) =
      (∑ j ∈ range H, ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)),
        finiteProductSignedError B Q N r (singletonFourierBlockMass K N κ j o row)) -
      ∑ j ∈ range H, finiteProductSignedError B Q N r
        (labelledProperPowerResidual 1 N
          (fun t => jointSingletonChartWeight 3 N κ j t * singletonRoughMask K j (t 0).val)) := by
  intro B H r
  have hDyad := primeProductSignedError_eq_sum_originalDyadicCharts 1 N N Q rho
    (jointSingletonSmoothWeight 3 N κ) dyadicCutoff 0 H singletonCutoff_one singletonCutoff_zero
  have hDyad' : primeProductSignedError 1 N N Q rho (jointSingletonSmoothWeight 3 N κ) =
      ∑ j ∈ originalChartBank 1 (N : ℝ), primeProductSignedError 1 N N Q rho
        (fun t => jointSingletonSmoothWeight 3 N κ t * originalDyadicChartWeight dyadicCutoff 0 j t) := by
    apply hDyad
    · intro t ht _ i
      have hpos := ((mem_filter.mp ht).2 i).pos
      have hi : (1 : ℝ) ≤ ((t i).val : ℝ) := by exact_mod_cast hpos
      norm_num only [zero_sub,zpow_neg_one,div_inv_eq_mul]
      linarith only [hi]
    · intro t _ _ i
      have he : (0 : ℤ) - 1 + (H : ℤ) = ((Nat.log 2 N + 1 : ℕ) : ℤ) := by
        simp only [H,originalChartHeight,Nat.ceil_natCast,Nat.cast_add,Nat.cast_ofNat]
        omega
      rw [he,zpow_natCast]
      apply (div_le_one (by positivity)).mpr
      have hh := (Nat.le_of_lt_succ (t i).isLt).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) N).le
      exact_mod_cast hh
  rw [hDyad',chart_bank_singleton_sum,Complex.ofReal_sum]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  exact singleton_chart_signed_identity K N κ j Q rho hN hGrow (hRough j)

/-- The original rank-one HB bank returns the smooth prime error after
the proper-prime-power residual has been paid. The bound retains the
same modulus carrier, residue, signed weights, and coprime mean. -/
theorem eventually_actual_singleton_prime_chart_bank_return (K P : ℕ) {κ : ℝ} (hκ : κ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℝ),
      (∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ (N : ℝ)^(153/256:ℝ) ∧ |rho q| ≤ 1) →
      ‖(primeProductSignedError 1 N N Q rho (jointSingletonSmoothWeight 3 N κ) : ℂ) -
        ∑ j ∈ range (originalChartHeight (N : ℝ)), ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)),
          finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q : ℂ))
            (singletonFourierBlockMass K N κ j o row)‖ ≤ C*(N : ℝ)/Real.log (N : ℝ)^P := by
  have ha := sub_pos.mpr hκ
  have hPower := ProperPowerLogSaving.eventually_labelledProperPowerResidual_originalChart_logAccuracy
    1 0 0 (M := 1) (C := 64) (c := 1) (K := 1) (Cρ := 1) (a := 1-κ) (θ := 153/256)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha
    (by norm_num) (by norm_num) ((P+1:ℕ):ℝ) 1 zero_lt_one
  have hGrow : ∀ᶠ N : ℕ in atTop, 2*Real.exp 2 ≤ (N : ℝ)^(1-κ) :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  let C := 1/Real.log 2+2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hPower,hGrow,eventually_singleton_rough_below_chart K hκ,
    eventually_one_le_nat_log,eventually_ge_atTop (2:ℕ)] with N hPN hGrowN hRough hLog hN
  intro Q rho hQ
  let B := Icc 1 (64*N)
  let H := originalChartHeight (N : ℝ)
  let L := Real.log (N : ℝ)
  let r (q : ℕ) := (rho q : ℂ)
  let E (j : ℕ) := finiteProductSignedError B Q N r
    (labelledProperPowerResidual 1 N
      (fun t => jointSingletonChartWeight 3 N κ j t * singletonRoughMask K j (t 0).val))
  have hH : (H : ℝ) ≤ C*L := by
    have h := Real.log2_le_logb N
    rw [Real.logb] at h
    have h' : (Nat.log 2 N : ℝ) ≤ L/Real.log 2 := by simpa only [Nat.log2_eq_log_two] using h
    unfold H originalChartHeight C
    rw [Nat.ceil_natCast,Nat.cast_add,Nat.cast_ofNat]
    calc
      _ ≤ L/Real.log 2+2*L := add_le_add h' (by linarith only [hLog])
      _ = _ := by ring
  have hEach (j : ℕ) : ‖E j‖ ≤ (N : ℝ)/L^(P+1) := by
    let U (t : Fin 1 → Fin (N+1)) := jointSingletonSmoothWeight 3 N κ t * singletonRoughMask K j (t 0).val
    let Z (t : Fin 1 → Fin (N+1)) := U t * originalDyadicChartWeight dyadicCutoff 0 (fun _ => j) t
    have hUZ : (fun t => jointSingletonChartWeight 3 N κ j t * singletonRoughMask K j (t 0).val) = Z := by
      funext t
      simp only [jointSingletonChartWeight,U,Z]
      ring
    have hB : B ⊆ Icc 1 ⌈64*(N : ℝ)⌉₊ := by
      rw [show 64*(N : ℝ) = ↑(64*N : ℕ) by simp,Nat.ceil_natCast]
    have hZ (t : Fin 1 → Fin (N+1)) : |U t| ≤ 1 * L^0 := by
      have h1 := singleton_weight_bounds N κ t
      have h2 := singletonRoughMask_range K j (t 0).val
      simpa only [U,abs_of_nonneg (mul_nonneg h1.1 h2.1),pow_zero,mul_one] using
        (mul_le_one₀ h1.2 h2.1 h2.2)
    have hGeo (t : Fin 1 → Fin (N+1)) (ht : U t * labelledVonMangoldtWeight t ≠ 0) :
        (∀ i, (1 : ℝ)*(N : ℝ)^(1-κ) ≤ ((t i).val : ℝ)) ∧
          (labelledProduct t : ℝ) ≤ 64*N := by
      have hw := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1
      constructor
      · intro i
        have hi : i = 0 := Subsingleton.elim _ _
        simpa only [hi,one_mul] using (singleton_trim_support (by omega : 0 < N) hw).le
      · simp only [labelledProduct,Fin.prod_univ_one]
        exact_mod_cast (Nat.le_of_lt_succ (t 0).isLt).trans (by omega : N ≤ 64*N)
    have h := hPN N B Q r U dyadicCutoff 0 (fun _ => j) hB
      (fun q hq => ⟨(hQ q hq).1,by simpa only [one_mul] using (hQ q hq).2.1⟩)
      (fun q hq => by
        simpa only [r,Complex.norm_real,Real.norm_eq_abs,pow_zero,mul_one] using (hQ q hq).2.2)
      singletonCutoff_one singletonCutoff_zero singletonCutoff_range hZ hGeo
    unfold E
    rw [hUZ]
    simpa only [Z,L,one_mul,Real.rpow_natCast] using h
  rw [singleton_chart_bank_prime_identity K N κ Q rho hN hGrowN hRough]
  change ‖(∑ j ∈ range H, ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)),
    finiteProductSignedError B Q N r (singletonFourierBlockMass K N κ j o row)) -
      (∑ j ∈ range H, E j) -
    (∑ j ∈ range H, ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)),
      finiteProductSignedError B Q N r (singletonFourierBlockMass K N κ j o row))‖ ≤ _
  rw [sub_sub_cancel_left,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range H, (N : ℝ)/L^(P+1) := sum_le_sum (fun j _ => hEach j)
    _ = (H:ℝ)*((N : ℝ)/L^(P+1)) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (C*L)*((N : ℝ)/L^(P+1)) := mul_le_mul_of_nonneg_right hH (by positivity)
    _ = _ := by
      change _ = C*N/L^P
      rw [pow_succ]
      have hLp : 0 < L := zero_lt_one.trans_le hLog
      field_simp [hLp.ne']


end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
