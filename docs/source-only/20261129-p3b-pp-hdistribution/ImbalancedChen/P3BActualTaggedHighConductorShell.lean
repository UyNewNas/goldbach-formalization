import ImbalancedChen.P3BActualTaggedHighConductorFinite

/-! Four-term payment of the actual high-discrepancy pool. The beta
second moment contributes its explicit factor Z. All conductor shells
and physical moduli are those already present in the finite estimate. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001 AnalyticNumberTheory.LargeSieve
open P3BSubhalfHighGlobal
open scoped BigOperators
open private sqrt_ls_bound from ImbalancedChen.P3BSubhalfHighShellScalar

private theorem high_shell_energy_le_four_terms (d : MediumAtom)
    (N Q D U V : ℕ) (Z : ℝ) (hD : 2 ≤ D) (hDN : 2*D ≤ N)
    (hV : V ≤ N) (hQ : Q ≤ N) (hlog : 1 ≤ Real.log (N:ℝ)) (hZ : 0 ≤ Z)
    (hEa : (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2) ≤ (U:ℝ))
    (hEb : (∑ n ∈ d.betaCarrier, ‖d.beta n‖^2) ≤ Z^2*(V:ℝ)) :
    conductorHarmonicFactor Q^2 * ((2*((Nat.log2 V+1:ℕ):ℝ)/(D:ℝ)) *
      (Real.sqrt (largeSieveBound U (1/((2*D:ℕ):ℝ)^2) *
        (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2)) *
       Real.sqrt (largeSieveBound V (1/((2*D:ℕ):ℝ)^2) *
        (∑ n ∈ d.betaCarrier, ‖d.beta n‖^2)))) ≤
    2400*Z*Real.log (N:ℝ)^5 *
      ((U:ℝ)*(V:ℝ)/(D:ℝ)+(U:ℝ)*Real.sqrt (V:ℝ)+(V:ℝ)*Real.sqrt (U:ℝ)+
        (D:ℝ)*Real.sqrt ((U:ℝ)*(V:ℝ))) := by
  let L := Real.log (N:ℝ)
  have hL : 1 ≤ L := hlog
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hD0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hN : 2 ≤ N := by omega
  have hlogV : ((Nat.log2 V+1:ℕ):ℝ) ≤ 3*L := by
    have hmono : Nat.log2 V ≤ Nat.log2 N := by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hV
    have h := natLog2_cast_le_two_log hN
    have hmono' : (Nat.log2 V:ℝ) ≤ Nat.log2 N := by exact_mod_cast hmono
    push_cast
    linarith
  have hH : conductorHarmonicFactor Q ≤ 2*L := by
    by_cases hq : Q = 0
    · subst Q
      simp [conductorHarmonicFactor]
      linarith
    · have hQr : (0:ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hq
      have h := conductorHarmonicFactor_le Q
      have hl := Real.log_le_log hQr (show (Q:ℝ) ≤ (N:ℝ) by exact_mod_cast hQ)
      linarith
  have hHsq : conductorHarmonicFactor Q^2 ≤ 4*L^2 := by
    calc
      _ ≤ (2*L)^2 := pow_le_pow_left₀ (conductorHarmonicFactor_nonneg Q) hH _
      _ = _ := by ring
  have hleft : Real.sqrt (largeSieveBound U (1/((2*D:ℕ):ℝ)^2) *
      (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2)) ≤
      (U:ℝ)+10*L*(D:ℝ)*Real.sqrt (U:ℝ) := by
    apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEa
      (show 0 ≤ largeSieveBound U (1/((2*D:ℕ):ℝ)^2) by unfold largeSieveBound; positivity))).trans
    exact sqrt_ls_bound N U D (by omega) hDN hlog
  have hright : Real.sqrt (largeSieveBound V (1/((2*D:ℕ):ℝ)^2) *
      (∑ n ∈ d.betaCarrier, ‖d.beta n‖^2)) ≤
      Z*((V:ℝ)+10*L*(D:ℝ)*Real.sqrt (V:ℝ)) := by
    calc
      _ ≤ Real.sqrt (largeSieveBound V (1/((2*D:ℕ):ℝ)^2) * (Z^2*(V:ℝ))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEb (by unfold largeSieveBound; positivity))
      _ = Z*Real.sqrt (largeSieveBound V (1/((2*D:ℕ):ℝ)^2)*(V:ℝ)) := by
        rw [show largeSieveBound V (1/((2*D:ℕ):ℝ)^2)*(Z^2*(V:ℝ)) =
          Z^2*(largeSieveBound V (1/((2*D:ℕ):ℝ)^2)*(V:ℝ)) by ring,
          Real.sqrt_mul (sq_nonneg Z),Real.sqrt_sq_eq_abs,abs_of_nonneg hZ]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_ls_bound N V D (by omega) hDN hlog) hZ
  let X := (U:ℝ)
  let Y := (V:ℝ)
  let W := (D:ℝ)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hW : 0 < W := hD0
  have hscalar : 24*L^3*(X*Y/W+10*L*(X*Real.sqrt Y+Y*Real.sqrt X)+
      100*L^2*W*Real.sqrt (X*Y)) ≤
      2400*L^5*(X*Y/W+X*Real.sqrt Y+Y*Real.sqrt X+W*Real.sqrt (X*Y)) := by
    have ht1 : 24*L^3 ≤ 2400*L^5 := by
      have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
      calc
        _ ≤ 2400*L^3 := by gcongr; norm_num
        _ ≤ 2400*L^5 := by
          rw [show (5:ℕ)=3+2 by decide,pow_add]
          exact le_mul_of_one_le_right (by positivity) hL2 |>.trans_eq (by ring)
    have ht2 : 24*L^3*(10*L) ≤ 2400*L^5 := by
      have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ 240*L^4 by positivity)
      nlinarith only [h,show 0 ≤ 2160*L^5 by positivity]
    have ht3 : 24*L^3*(100*L^2) = 2400*L^5 := by ring
    have h1 := mul_le_mul_of_nonneg_right ht1 (show 0 ≤ X*Y/W by positivity)
    have h2 := mul_le_mul_of_nonneg_right ht2 (show 0 ≤ X*Real.sqrt Y+Y*Real.sqrt X by positivity)
    have h3 := congrArg (fun t:ℝ => t*(W*Real.sqrt (X*Y))) ht3
    linarith only [h1,h2,h3]
  calc
    _ ≤ (4*L^2)*((2*(3*L)/W)*
        ((X+10*L*W*Real.sqrt X)*(Z*(Y+10*L*W*Real.sqrt Y)))) := by
      apply mul_le_mul hHsq
      · apply mul_le_mul
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlogV (by norm_num)) hW.le
        · exact mul_le_mul hleft hright (Real.sqrt_nonneg _) (by positivity)
        · positivity
        · positivity
      · positivity
      · positivity
    _ = Z*(24*L^3*(X*Y/W+10*L*(X*Real.sqrt Y+Y*Real.sqrt X)+
        100*L^2*W*Real.sqrt (X*Y))) := by
      rw [Real.sqrt_mul hX]
      field_simp [hW.ne']; ring
    _ ≤ Z*(2400*L^5*(X*Y/W+X*Real.sqrt Y+Y*Real.sqrt X+W*Real.sqrt (X*Y))) :=
      mul_le_mul_of_nonneg_left hscalar hZ
    _ = _ := by ring

/-- Four-term bound for the existing high-discrepancy pool, using the
actual alpha energy and the explicit beta energy factor on every shell. -/
theorem highDiscrepancy_norm_sum_le_four_terms (N Q R U V : ℕ) (d : MediumAtom)
    (Z : ℝ) (hR : 2 ≤ R) (ha : d.alphaCarrier ⊆ Icc 1 U)
    (hb : d.betaCarrier ⊆ Icc 1 V) (hZ : 0 ≤ Z)
    (hEa : (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2) ≤ (U:ℝ))
    (hEb : (∑ n ∈ d.betaCarrier, ‖d.beta n‖^2) ≤ Z^2*(V:ℝ))
    (hDN : ∀ j ∈ shellBank Q R, 2*dyadic j ≤ N)
    (hV : V ≤ N) (hQ : Q ≤ N) (hlog : 1 ≤ Real.log (N:ℝ)) :
    (∑ q ∈ Icc 1 Q, ‖highDiscrepancy R N d q‖) ≤
    ∑ j ∈ shellBank Q R, 2400*Z*Real.log (N:ℝ)^5 *
      ((U:ℝ)*(V:ℝ)/(dyadic j:ℝ)+(U:ℝ)*Real.sqrt (V:ℝ)+
        (V:ℝ)*Real.sqrt (U:ℝ)+(dyadic j:ℝ)*Real.sqrt ((U:ℝ)*(V:ℝ))) := by
  apply (highDiscrepancy_norm_sum_le_shell_energy N Q R U V d hR ha hb).trans
  apply sum_le_sum
  intro j hj
  exact high_shell_energy_le_four_terms d N Q (dyadic j) U V Z
    (mem_filter.mp hj).2.1 (hDN j hj) hV hQ hlog hZ hEa hEb

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
