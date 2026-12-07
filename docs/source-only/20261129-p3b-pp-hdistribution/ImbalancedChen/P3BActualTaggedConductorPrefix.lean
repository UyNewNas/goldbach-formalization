import ImbalancedChen.P3BActualTaggedConductorEnergy

/-! Put the same actual coefficients on the integer prefixes consumed
by the conductor-shell estimate. The divisor norm and both endpoint
rounding costs are paid before any modulus or conductor is selected. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Part3
open scoped BigOperators
open private carrier_subset_positive from ImbalancedChen.P3BActualTaggedConductorEnergy

/-- Actual support, L2 mass and complete-scale geometry for the two
integer prefixes used by the below-half high-conductor estimate. -/
theorem actual_conductor_prefix_data (d : MediumAtom) (N : ℕ) (T a : ℝ)
    (hNpos : 0 < (N:ℝ)) (hT : 1 ≤ T) (hU : 1 ≤ d.U) (hV : 1 ≤ d.V)
    (hl : 2 ≤ Real.log (N:ℝ)) (hgrow : 3*T ≤ (N:ℝ)^a)
    (hUlow : (N:ℝ)^a ≤ d.U) (hVlow : (N:ℝ)^a ≤ d.V)
    (hTop : d.scale ≤ T*(N:ℝ))
    (ha : ∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1)
    (hb : ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card:ℝ)^11) :
    let U := ⌈2*d.U⌉₊
    let V := ⌈2*d.V⌉₊
    let H := 2+|Real.log (2*T)|
    let Z := H^2097152 * Real.log (N:ℝ)^2097152
    d.alphaCarrier ⊆ Icc 1 U ∧ d.betaCarrier ⊆ Icc 1 V ∧
      0 ≤ Z ∧ (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2) ≤ (U:ℝ) ∧
      (∑ m ∈ d.betaCarrier, ‖d.beta m‖^2) ≤ Z^2*(V:ℝ) ∧
      U ≤ N ∧ V ≤ N ∧ (N:ℝ)^a ≤ (U:ℝ) ∧ (N:ℝ)^a ≤ (V:ℝ) ∧
      (U:ℝ)*(V:ℝ) ≤ (9*T)*(N:ℝ) := by
  intro U V H Z
  let l := Real.log (N:ℝ)
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hUn : 0 ≤ d.U := zero_le_one.trans hU
  have hVn : 0 ≤ d.V := zero_le_one.trans hV
  have hl1 : 1 ≤ l := by dsimp only [l]; linarith only [hl]
  have hl0 : 0 < l := zero_lt_one.trans_le hl1
  have hH2 : 2 ≤ H := by
    dsimp only [H]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hH1 : 1 ≤ H := by linarith only [hH2]
  have hZ0 : 0 ≤ Z := by dsimp only [Z]; positivity
  have hCeil (Y : ℝ) (hY : 1 ≤ Y) : (⌈2*Y⌉₊:ℝ) ≤ 3*Y := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2*Y by linarith only [hY])
    linarith only [hc,hY]
  have hUc : (U:ℝ) ≤ 3*d.U := hCeil d.U hU
  have hVc : (V:ℝ) ≤ 3*d.V := hCeil d.V hV
  have hPrefix (Y : ℝ) (hY : 1 ≤ Y) :
      Icc ⌈Y⌉₊ ⌊2*Y⌋₊ ⊆ Icc 1 ⌈2*Y⌉₊ := by
    intro n hn
    have hm := (mem_Ioc.mp (carrier_subset_positive Y hY hn))
    refine mem_Icc.mpr ⟨hm.1,?_⟩
    have hnY : (n:ℝ) ≤ 2*Y :=
      (show (n:ℝ) ≤ (⌊2*Y⌋₊:ℝ) by exact_mod_cast hm.2).trans
        (Nat.floor_le (by linarith only [hY]))
    exact_mod_cast hnY.trans (Nat.le_ceil (2*Y))
  have hSa : d.alphaCarrier ⊆ Icc 1 U :=
    (Finset.filter_subset _ _).trans (hPrefix d.U hU)
  have hSb : d.betaCarrier ⊆ Icc 1 V := hPrefix d.V hV
  have hEa : (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2) ≤ (U:ℝ) :=
    (alphaEnergy_le d hU ha).trans (Nat.le_ceil _)
  have hVTop : d.V ≤ T*(N:ℝ) :=
    (le_mul_of_one_le_left hVn hU).trans hTop
  have hLogB : 1+Real.log (2*d.V) ≤ H*l := by
    have h2V : 2*d.V ≤ (2*T)*(N:ℝ) := by
      calc
        _ ≤ 2*(T*(N:ℝ)) := mul_le_mul_of_nonneg_left hVTop (by norm_num)
        _ = _ := by ring
    have hh := Real.log_le_log (show 0 < 2*d.V by positivity) h2V
    rw [Real.log_mul (show 2*T ≠ 0 by positivity) hNpos.ne'] at hh
    have habs := le_abs_self (Real.log (2*T))
    have hmul := mul_nonneg (abs_nonneg (Real.log (2*T))) (sub_nonneg.mpr hl1)
    dsimp only [H,l] at hh hmul ⊢
    change 1 ≤ Real.log (N:ℝ) at hl1
    nlinarith only [hh,habs,hl1,hmul]
  have hBase0 : 0 ≤ 1+Real.log (2*d.V) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hV]))
  have hBase1 : 1 ≤ H*l := one_le_mul_of_one_le_of_one_le hH1 hl1
  have hZsq : (H*l)^4194304 = Z^2 := by
    change (H*l)^(2097152*2) = (H^2097152*l^2097152)^2
    rw [pow_mul,mul_pow]
  have hLogPow : (1+Real.log (2*d.V))^4194303 ≤ Z^2 := by
    calc
      _ ≤ (H*l)^4194303 := pow_le_pow_left₀ hBase0 hLogB _
      _ ≤ (H*l)^4194304 := pow_le_pow_right₀ hBase1 (by norm_num)
      _ = _ := hZsq
  have hEb : (∑ m ∈ d.betaCarrier, ‖d.beta m‖^2) ≤ Z^2*(V:ℝ) := by
    calc
      _ ≤ (2*d.V)*(1+Real.log (2*d.V))^4194303 := betaEnergy_le d hV hb
      _ ≤ (V:ℝ)*Z^2 := mul_le_mul (Nat.le_ceil _) hLogPow
        (pow_nonneg hBase0 _) (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  have hCeilN (Y X : ℝ) (hY : 1 ≤ Y) (hX : 1 ≤ X)
      (hXY : Y*X ≤ T*(N:ℝ)) (hXlow : 3*T ≤ X) :
      (⌈2*Y⌉₊:ℝ) ≤ (N:ℝ) := by
    have hm : (3*T)*(⌈2*Y⌉₊:ℝ) ≤ (3*T)*(N:ℝ) := by
      calc
        _ ≤ X*(3*Y) := mul_le_mul hXlow (hCeil Y hY)
          (Nat.cast_nonneg _) (zero_le_one.trans hX)
        _ = 3*(Y*X) := by ring
        _ ≤ 3*(T*(N:ℝ)) := mul_le_mul_of_nonneg_left hXY (by norm_num)
        _ = _ := by ring
    exact le_of_mul_le_mul_left hm (by positivity)
  have hUN : U ≤ N := by
    exact_mod_cast hCeilN d.U d.V hU hV hTop (hgrow.trans hVlow)
  have hVN : V ≤ N := by
    have hprod : d.V*d.U ≤ T*(N:ℝ) := by
      simpa only [MediumAtom.scale,mul_comm d.V d.U] using hTop
    exact_mod_cast hCeilN d.V d.U hV hU hprod (hgrow.trans hUlow)
  have hUlo : (N:ℝ)^a ≤ (U:ℝ) := hUlow.trans
    ((show d.U ≤ 2*d.U by linarith only [hUn]).trans (Nat.le_ceil _))
  have hVlo : (N:ℝ)^a ≤ (V:ℝ) := hVlow.trans
    ((show d.V ≤ 2*d.V by linarith only [hVn]).trans (Nat.le_ceil _))
  have hProduct : (U:ℝ)*(V:ℝ) ≤ (9*T)*(N:ℝ) := by
    calc
      _ ≤ (3*d.U)*(3*d.V) := mul_le_mul hUc hVc (Nat.cast_nonneg _) (by positivity)
      _ = 9*d.scale := by change _ = 9*(d.U*d.V); ring
      _ ≤ 9*(T*(N:ℝ)) := mul_le_mul_of_nonneg_left hTop (by norm_num)
      _ = _ := by ring
  exact ⟨hSa,hSb,hZ0,hEa,hEb,hUN,hVN,hUlo,hVlo,hProduct⟩

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
