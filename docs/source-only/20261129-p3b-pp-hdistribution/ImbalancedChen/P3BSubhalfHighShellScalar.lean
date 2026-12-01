import ImbalancedChen.P3BActualPairRowInterval
import ImbalancedChen.PowerErrorBudget
import MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVPayload

/-! High-conductor arithmetic payment with the actual exponent 191/384.
The only input is the compiled row-interval large sieve; the four terms
are paid by one logarithmic cutoff and two strict power gaps. -/
namespace ImbalancedChen.P3BSubhalfHighShellScalar
noncomputable section
open Classical Finset Filter AnalyticNumberTheory.LargeSieve
open scoped BigOperators Topology
open P3BActualPairRowInterval

private theorem ls_bound (N U D : ℕ) (hD : 1 ≤ D)
    (hDN : 2*D ≤ N) (hlog : 1 ≤ Real.log (N:ℝ)) :
    largeSieveBound U (1/((2*D:ℕ):ℝ)^2) ≤ (U:ℝ)+88*(D:ℝ)^2*Real.log (N:ℝ) := by
  have hlog2 : (1/2:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog20 : 0 < Real.log 2 := by linarith
  have hd : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have h2d : 0<((2*D:ℕ):ℝ) := by positivity
  have hle : ((2*D:ℕ):ℝ) ≤ N := by exact_mod_cast hDN
  have hlogd : Real.log ((2*D:ℕ):ℝ) ≤ Real.log (N:ℝ) := Real.log_le_log h2d hle
  have harg : 0 ≤ Real.log (((2*D:ℕ):ℝ)^2)/Real.log 2 := by
    apply div_nonneg _ hlog20.le
    apply Real.log_nonneg
    have : (1:ℝ) ≤ ((2*D:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*D by omega)
    nlinarith
  have hceil := Nat.ceil_lt_add_one harg
  have hargle : Real.log (((2*D:ℕ):ℝ)^2)/Real.log 2 ≤ 4*Real.log (N:ℝ) := by
    apply (div_le_iff₀ hlog20).mpr
    rw [Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hlog2.le (show 0 ≤ 4*Real.log (N:ℝ) by linarith)
    push_cast at hlogd ⊢
    calc
      _ ≤ 2*Real.log (N:ℝ) := by exact mul_le_mul_of_nonneg_left hlogd (by norm_num)
      _ ≤ _ := by nlinarith only [hmul]
  have hC : 2*(⌈Real.log (((2*D:ℕ):ℝ)^2)/Real.log 2⌉₊:ℝ)+12 ≤ 22*Real.log (N:ℝ) := by linarith
  unfold largeSieveBound
  have hinv : (1:ℝ)/(1/((2*D:ℕ):ℝ)^2)=((2*D:ℕ):ℝ)^2 := by field_simp
  rw [hinv,div_eq_mul_inv,show (1/((2*D:ℕ):ℝ)^2:ℝ)⁻¹=((2*D:ℕ):ℝ)^2 by field_simp]
  calc
    _ ≤ (U:ℝ)+(22*Real.log (N:ℝ))*((2*D:ℕ):ℝ)^2 := by gcongr
    _ = _ := by push_cast; ring

private theorem sqrt_ls_bound (N U D : ℕ) (hD : 1 ≤ D)
    (hDN : 2*D ≤ N) (hlog : 1 ≤ Real.log (N:ℝ)) :
    Real.sqrt (largeSieveBound U (1/((2*D:ℕ):ℝ)^2)*(U:ℝ)) ≤ (U:ℝ)+10*Real.log (N:ℝ)*(D:ℝ)*Real.sqrt (U:ℝ) := by
  let L := Real.log (N:ℝ)
  have hL : 1 ≤ L := hlog
  have hU : (0:ℝ) ≤ U := by positivity
  have hDr : (0:ℝ) ≤ D := by positivity
  have hroot := Real.sq_sqrt hU
  have hs0 : 0 ≤ (U:ℝ)+10*L*(D:ℝ)*Real.sqrt (U:ℝ) := by positivity
  apply Real.sqrt_le_iff.mpr ⟨hs0,?_⟩
  have h := mul_le_mul_of_nonneg_right (ls_bound N U D hD hDN hlog) hU
  apply h.trans
  change ((U:ℝ)+88*(D:ℝ)^2*L)*(U:ℝ) ≤ ((U:ℝ)+10*L*(D:ℝ)*Real.sqrt (U:ℝ))^2
  have hcoef : 88*L ≤ 100*L^2 := by nlinarith
  have hpay := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (D:ℝ)^2*(U:ℝ) by positivity)
  have hcross : 0 ≤ (U:ℝ)*(10*L*(D:ℝ)*Real.sqrt (U:ℝ)) := by positivity
  calc
    _ = (U:ℝ)^2+88*L*((D:ℝ)^2*(U:ℝ)) := by ring
    _ ≤ (U:ℝ)^2+100*L^2*((D:ℝ)^2*(U:ℝ)) := by linarith only [hpay]
    _ = (U:ℝ)^2+(10*L*(D:ℝ)*Real.sqrt (U:ℝ))^2 := by
      rw [mul_pow,mul_pow,mul_pow,hroot]
      ring
    _ ≤ _ := by nlinarith only [hcross]

/-- Quantitative shell estimate after collecting every logarithmic factor.
All variables are actual integer side lengths or actual conductor scales. -/
theorem actual_shell_le_four_terms (b : ℝ) (hb : 0 ≤ b) (N : ℕ) (T : ℝ)
    (U V Q D : ℕ) (hD : 2 ≤ D) (hDN : 2*D ≤ N)
    (hV : V ≤ N) (hQ : Q ≤ N) (hlog : 1 ≤ Real.log (N:ℝ)) :
    (∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
      ∑ χ ∈ (nonprincipalCharacters q).filter (fun χ=>D ≤ χ.conductor ∧ χ.conductor ≤ 2*D),
        ‖∑ p ∈ pairBox b N T U V U V,χ ((p.1*p.2:ℕ):ZMod q)‖) ≤ 2400*Real.log (N:ℝ)^5*
        ((U:ℝ)*(V:ℝ)/(D:ℝ)+(U:ℝ)*Real.sqrt (V:ℝ)+(V:ℝ)*Real.sqrt (U:ℝ)+
          (D:ℝ)*Real.sqrt ((U:ℝ)*(V:ℝ))) := by
  let L := Real.log (N:ℝ)
  have hL : 1 ≤ L := hlog
  have hD0 : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hN : 2 ≤ N := by omega
  have hlogV : ((Nat.log2 V+1:ℕ):ℝ) ≤ 3*L := by
    have hmono : Nat.log2 V ≤ Nat.log2 N := by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hV
    have h := natLog2_cast_le_two_log hN
    have hmono' : (Nat.log2 V:ℝ) ≤ Nat.log2 N := by exact_mod_cast hmono
    push_cast
    linarith
  have hH : conductorHarmonicFactor Q ≤ 2*L := by
    by_cases hq : Q=0
    · subst Q
      simp [conductorHarmonicFactor]
      linarith
    · have hQr : (0:ℝ)<Q := by exact_mod_cast Nat.pos_of_ne_zero hq
      have h := conductorHarmonicFactor_le Q
      have hl := Real.log_le_log hQr (show (Q:ℝ) ≤ (N:ℝ) by exact_mod_cast hQ)
      linarith
  have hHsq : conductorHarmonicFactor Q^2 ≤ 4*L^2 := by
    calc
      _ ≤ (2*L)^2 := pow_le_pow_left₀ (conductorHarmonicFactor_nonneg Q) hH _
      _ = _ := by ring
  have hleft := sqrt_ls_bound N U D (by omega) hDN hlog
  have hright := sqrt_ls_bound N V D (by omega) hDN hlog
  have h :=
    actual_box_high_shell_le b hb N T U V U V Q D hD
  apply h.trans
  let X := (U:ℝ)
  let Y := (V:ℝ)
  let Z := (D:ℝ)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hZ : 0<Z := hD0
  have hL0 : 0 ≤ L := by linarith
  calc
    _ ≤ (4*L^2)*((2*(3*L)/Z)*
        ((X+10*L*Z*Real.sqrt X)*(Y+10*L*Z*Real.sqrt Y))) := by
      apply mul_le_mul hHsq
      · apply mul_le_mul
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogV (by norm_num)) hZ.le
        · exact mul_le_mul hleft hright (Real.sqrt_nonneg _) (by positivity)
        · positivity
        · positivity
      · positivity
      · positivity
    _ = 24*L^3*(X*Y/Z+10*L*(X*Real.sqrt Y+Y*Real.sqrt X)+
        100*L^2*Z*Real.sqrt (X*Y)) := by
      rw [Real.sqrt_mul hX]
      field_simp [hZ.ne'] <;> ring
    _ ≤ 2400*L^5*(X*Y/Z+X*Real.sqrt Y+Y*Real.sqrt X+Z*Real.sqrt (X*Y)) := by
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
      have ht3 : 24*L^3*(100*L^2)=2400*L^5 := by ring
      have h1 := mul_le_mul_of_nonneg_right ht1 (show 0 ≤ X*Y/Z by positivity)
      have h2 := mul_le_mul_of_nonneg_right ht2 (show 0 ≤ X*Real.sqrt Y+Y*Real.sqrt X by positivity)
      have h3 := congrArg (fun x:ℝ=>x*(Z*Real.sqrt (X*Y))) ht3
      linarith only [h1,h2,h3]

end
end ImbalancedChen.P3BSubhalfHighShellScalar
