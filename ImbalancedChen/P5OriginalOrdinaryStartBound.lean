import ImbalancedChen.P2ContinuousSieveRational
import ImbalancedChen.P5OriginalCoefficientArithmetic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
Original F089 ordinary-start endpoint, with its original three actual
normalized lower-sieve queries and its original saved lower budget.

The only new numerical step is a finite degree-24 polynomial comparison
for the actual coupled numerators L=s*fbar and H=s*Fbar at s=249/50.
The variable z=(s-4)/(s-2) places that endpoint at 49/149.
Both comparison polynomials are tied to the genuine existing DDE through
closed-interval continuity and open-interval derivatives. No table-soundness,
point-value, integral-value, or final-budget hypothesis is supplied.

The frozen independent ordinary interval is preserved. Its producer script
is not present in the compact source package; this proof instead reuses the
actual normalized DDE and proves the same saved lower endpoint directly.
Compilation and axiom inspection are required before accepting this source.
-/

namespace ImbalancedChen.P5OriginalOrdinaryStartBound

noncomputable section

open Set Polynomial
open scoped BigOperators
open OriginalU2CoupledRecurrenceSourceOnly
open P2ContinuousSieveRational (logLower logUpper log_bounds lower_rational_node_bounds)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def u (z : ℝ) : ℝ := (3-z)/(1-z)
private def actualA (z : ℝ) : ℝ := H (u z) - 1
private def actualC (z : ℝ) : ℝ := L (u z + 1) - Real.log (u z)

private theorem u_bounds {z : ℝ} (hz : z ∈ Icc (0:ℝ) (1/3)) :
    3 ≤ u z ∧ u z ≤ 4 := by
  have hd : 0 < 1-z := by linarith only [hz.2]
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith only [hz.1]
  · apply (div_le_iff₀ hd).mpr
    linarith only [hz.2]

private theorem continuousOn_u : ContinuousOn u (Icc (0:ℝ) (1/3)) := by
  unfold u
  apply (continuousOn_const.sub continuousOn_id).div
    (continuousOn_const.sub continuousOn_id)
  intro z hz
  change 1-z ≠ 0
  linarith only [hz.2]

private theorem continuousOn_actualA :
    ContinuousOn actualA (Icc (0:ℝ) (1/3)) := by
  apply (continuousOn_H.comp continuousOn_u ?_).sub continuousOn_const
  intro z hz
  exact (u_bounds hz).1

private theorem continuousOn_actualC :
    ContinuousOn actualC (Icc (0:ℝ) (1/3)) := by
  apply (continuousOn_L.comp
    (continuousOn_u.add continuousOn_const) ?_).sub
    (continuousOn_u.log ?_)
  · intro z hz
    have h := (u_bounds hz).1
    change 2 ≤ u z + 1
    linarith only [h]
  · intro z hz
    have h := (u_bounds hz).1
    linarith only [h]

private theorem hasDerivAt_u {z : ℝ} (hz : z < 1) :
    HasDerivAt u (2/(1-z)^2) z := by
  have hn : 1-z ≠ 0 := by linarith only [hz]
  have hd := ((hasDerivAt_const z (3:ℝ)).sub (hasDerivAt_id z)).fun_div
    ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)) hn
  change HasDerivAt (fun t : ℝ => (3-t)/(1-t)) (2/(1-z)^2) z
  apply hd.congr_deriv
  change (((0:ℝ)-1)*(1-z)-(3-z)*(0-1))/(1-z)^2 = 2/(1-z)^2
  ring

/-- The actual upper numerator supplies this derivative only for z>0.
No derivative at the original H(3) boundary is assumed. -/
private theorem hasDerivAt_actualA {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/3)) :
    HasDerivAt actualA (Real.log ((1+z)/(1-z))/(1-z)) z := by
  have hz1 : z < 1 := by linarith only [hz.2]
  have hd : 0 < 1-z := by linarith only [hz1]
  have hu := u_bounds ⟨hz.1.le, hz.2.le⟩
  have hu3 : 3 < u z := by
    apply (lt_div_iff₀ hd).mpr
    linarith only [hz.1]
  have h := ((hasDerivAt_H_tail hu3).comp z (hasDerivAt_u hz1)).sub_const 1
  apply h.congr_deriv
  rw [lower_eq_log (by linarith only [hu.1] : 2 ≤ u z - 1)
    (by linarith only [hu.2] : u z - 1 ≤ 4)]
  have harg : u z - 1 - 1 = (1+z)/(1-z) := by
    unfold u
    field_simp [hd.ne']
    ring
  have hden : u z - 1 = 2/(1-z) := by
    unfold u
    field_simp [hd.ne']
    ring
  rw [harg, hden]
  field_simp [hd.ne']

/-- The actual lower numerator uses the very same shifted H value. -/
private theorem hasDerivAt_actualC {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/3)) :
    HasDerivAt actualC (2*actualA z/((1-z)*(3-z))) z := by
  have hz1 : z < 1 := by linarith only [hz.2]
  have hd : 1-z ≠ 0 := by linarith only [hz1]
  have hd3 : 3-z ≠ 0 := by linarith only [hz1]
  have hu := u_bounds ⟨hz.1.le, hz.2.le⟩
  have hu0 : u z ≠ 0 := by linarith only [hu.1]
  have h := ((hasDerivAt_L
    (by linarith only [hu.1] : 2 < u z + 1)).comp z
      ((hasDerivAt_u hz1).add_const 1)).sub ((hasDerivAt_u hz1).log hu0)
  apply h.congr_deriv
  simp only [add_sub_cancel_right]
  dsimp [actualA, H, u]
  field_simp [hd, hd3]

private theorem actualA_zero : actualA 0 = 0 := by
  have h : H 3 = 1 := H_eq_one (by norm_num) (by norm_num)
  norm_num [actualA, u, h]

private theorem actualC_zero : actualC 0 = 0 := by
  have h : L 4 = Real.log 3 := by
    have h4 := L_eq_log (s := 4) (by norm_num) (by norm_num)
    norm_num at h4
    exact h4
  norm_num [actualC, u, h]

/-- a_j = (2/j) times the sum of reciprocal positive odd integers below j.
All coefficients are listed explicitly; the finite identities below verify
the needed differential relation without any infinite-series assumption. -/
private def polyA : Polynomial ℝ :=
    C (1/1:ℝ) * X^2 +
    C (2/3:ℝ) * X^3 +
    C (2/3:ℝ) * X^4 +
    C (8/15:ℝ) * X^5 +
    C (23/45:ℝ) * X^6 +
    C (46/105:ℝ) * X^7 +
    C (44/105:ℝ) * X^8 +
    C (352/945:ℝ) * X^9 +
    C (563/1575:ℝ) * X^10 +
    C (1126/3465:ℝ) * X^11 +
    C (3254/10395:ℝ) * X^12 +
    C (13016/45045:ℝ) * X^13 +
    C (88069/315315:ℝ) * X^14 +
    C (176138/675675:ℝ) * X^15 +
    C (11384/45045:ℝ) * X^16 +
    C (182144/765765:ℝ) * X^17 +
    C (1593269/6891885:ℝ) * X^18 +
    C (3186538/14549535:ℝ) * X^19 +
    C (15518938/72747675:ℝ) * X^20 +
    C (62075752/305540235:ℝ) * X^21 +
    C (31730711/160044885:ℝ) * X^22 +
    C (63461422/334639305:ℝ) * X^23 +
    C (186088972/1003917915:ℝ) * X^24

/-- The second polynomial is the exact degree-24 truncation coupled to
polyA by (1-z)(3-z)*C' = 2*A, with zero initial coefficient. -/
private def polyC : Polynomial ℝ :=
    C (2/9:ℝ) * X^3 +
    C (1/3:ℝ) * X^4 +
    C (2/5:ℝ) * X^5 +
    C (58/135:ℝ) * X^6 +
    C (4/9:ℝ) * X^7 +
    C (47/105:ℝ) * X^8 +
    C (3796/8505:ℝ) * X^9 +
    C (2084/4725:ℝ) * X^10 +
    C (22586/51975:ℝ) * X^11 +
    C (66527/155925:ℝ) * X^12 +
    C (40406/96525:ℝ) * X^13 +
    C (387962/945945:ℝ) * X^14 +
    C (28510936/70945875:ℝ) * X^15 +
    C (1861507/4729725:ℝ) * X^16 +
    C (10335128/26801775:ℝ) * X^17 +
    C (820143224/2170943775:ℝ) * X^18 +
    C (1697133346/4583103525:ℝ) * X^19 +
    C (1188383461/3273645375:ℝ) * X^20 +
    C (34269600082/96245174025:ℝ) * X^21 +
    C (320199806/916620705:ℝ) * X^22 +
    C (3341153524/9743909175:ℝ) * X^23 +
    C (1171148993093/3478575575475:ℝ) * X^24

private theorem polyA_residual (z : ℝ) :
    (1-z)*polyA.derivative.eval z =
      2 * (∑ i ∈ Finset.range 12, z^(2*i+1)/(2*i+1)) -
        (1488711776/334639305:ℝ)*z^24 := by
  norm_num [polyA, Polynomial.derivative_add,
    Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.sum_range_succ]
  ring

private theorem polyC_residual (z : ℝ) :
    (1-z)*(3-z)*polyC.derivative.eval z - 2*polyA.eval z =
      z^24 * (-(3:ℝ)*(9587298703036/1159525191825) +
        (9369191944744/1159525191825)*z) := by
  norm_num [polyA, polyC, Polynomial.derivative_add,
    Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

private theorem polyA_zero : polyA.eval 0 = 0 := by
  norm_num [polyA]

private theorem polyC_zero : polyC.eval 0 = 0 := by
  norm_num [polyC]

private theorem polyA_le_actualA {z : ℝ} (hz : z ∈ Icc (0:ℝ) (1/3)) :
    polyA.eval z ≤ actualA z := by
  have hmono : MonotoneOn (fun t : ℝ => actualA t - polyA.eval t)
      (Icc (0:ℝ) (1/3)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t : ℝ => Real.log ((1+t)/(1-t))/(1-t) - polyA.derivative.eval t)
      (convex_Icc _ _) (continuousOn_actualA.sub polyA.continuousOn)
    · intro t ht
      have ht' : t ∈ Ioo (0:ℝ) (1/3) := by simpa only [interior_Icc] using ht
      exact ((hasDerivAt_actualA ht').sub (polyA.hasDerivAt t)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo (0:ℝ) (1/3) := by simpa only [interior_Icc] using ht
      have ht0 : 0 ≤ t := ht'.1.le
      have ht1 : t < 1 := by linarith only [ht'.2]
      have hd : 0 < 1-t := by linarith only [ht1]
      have hl := Real.sum_range_le_log_div ht0 ht1 12
      have hr := polyA_residual t
      have hp : 0 ≤ (1488711776/334639305:ℝ)*t^24 := by positivity
      have hs : (1-t)*polyA.derivative.eval t ≤ Real.log ((1+t)/(1-t)) := by
        linarith only [hl, hr, hp]
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hd).mpr
      simpa only [mul_comm] using hs
  have h := hmono (by norm_num : (0:ℝ) ∈ Icc 0 (1/3)) hz hz.1
  dsimp only at h
  rw [actualA_zero, polyA_zero, sub_self] at h
  exact sub_nonneg.mp h

private theorem polyC_le_actualC {z : ℝ} (hz : z ∈ Icc (0:ℝ) (1/3)) :
    polyC.eval z ≤ actualC z := by
  have hmono : MonotoneOn (fun t : ℝ => actualC t - polyC.eval t)
      (Icc (0:ℝ) (1/3)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t : ℝ => 2*actualA t/((1-t)*(3-t)) - polyC.derivative.eval t)
      (convex_Icc _ _) (continuousOn_actualC.sub polyC.continuousOn)
    · intro t ht
      have ht' : t ∈ Ioo (0:ℝ) (1/3) := by simpa only [interior_Icc] using ht
      exact ((hasDerivAt_actualC ht').sub (polyC.hasDerivAt t)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo (0:ℝ) (1/3) := by simpa only [interior_Icc] using ht
      have ht0 : 0 ≤ t := ht'.1.le
      have ht1 : t ≤ 1 := by linarith only [ht'.2]
      have hd : 0 < (1-t)*(3-t) := by
        apply mul_pos <;> linarith only [ht'.2]
      have hp : -(3:ℝ)*(9587298703036/1159525191825) +
          (9369191944744/1159525191825)*t ≤ 0 := by
        linarith only [ht1]
      have hr0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht0 24) hp
      have hr := polyC_residual t
      have ha := polyA_le_actualA ⟨ht'.1.le, ht'.2.le⟩
      have hs : ((1-t)*(3-t))*polyC.derivative.eval t ≤ 2*actualA t := by
        linarith only [hr0, hr, ha]
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hd).mpr
      simpa only [mul_comm] using hs
  have h := hmono (by norm_num : (0:ℝ) ∈ Icc 0 (1/3)) hz hz.1
  dsimp only at h
  rw [actualC_zero, polyC_zero, sub_self] at h
  exact sub_nonneg.mp h

/-- A downward rounding of the finite polynomial endpoint. Its comparison
is exact rational arithmetic; this is an intermediate bound, not a changed
ordinaryStartChange budget. -/
private theorem polyC_endpoint :
    (14159957795647:ℝ)/10^15 ≤ polyC.eval (49/149:ℝ) := by
  norm_num [polyC]

private theorem actual_lower_249_over_50 :
    (Real.log (199/50:ℝ) + (14159957795647:ℝ)/10^15)/(249/50:ℝ) ≤
      lower (249/50:ℝ) := by
  have h := polyC_endpoint.trans
    (polyC_le_actualC (z := (49/149:ℝ)) (by norm_num))
  norm_num [actualC, u] at h
  rw [L] at h
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 249/50)).mpr
  linarith only [h]

private def ordinaryLowerQ : ℚ :=
  (1792/249)*logLower 32 (31125/8512) -
  8*logUpper 32 (72/19) +
  (200/249)*(logLower 32 (249/50) + 14159957795647/10^15)

private theorem ordinaryLowerQ_pays :
    P5OriginalCoefficientArithmetic.ordinaryStartChange ≤ (ordinaryLowerQ:ℝ) := by
  have hq :
      (-(141178561378510030798830300751831 /
        2596148429267413814265248164610048):ℚ) ≤ ordinaryLowerQ := by
    decide_cbv
  unfold P5OriginalCoefficientArithmetic.ordinaryStartChange
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] at hr
  exact hr

/-- The actual original B_ord, with nu=249/448 and h=19/125, pays the
unchanged F089 ordinary-start lower endpoint. The three real lower-sieve
queries, the negative middle term and all normalization factors are literal. -/
theorem original_ordinaryStartChange_le_Bord :
    P5OriginalCoefficientArithmetic.ordinaryStartChange ≤
      (4/(19/125:ℝ))*thirdTailLowerFactor ((249/448:ℝ)/(19/125:ℝ)) -
        4 * ((1/(19/125:ℝ)+1)*
          thirdTailLowerFactor ((1+(19/125:ℝ))/(2*(19/125:ℝ))) -
          thirdTailLowerFactor (249/50:ℝ)) := by
  have h1 := (lower_rational_node_bounds 32 (31125/8512)
    (by norm_num) (by norm_num)).1
  have h2 := (lower_rational_node_bounds 32 (72/19)
    (by norm_num) (by norm_num)).2
  have hlog3 : (logLower 32 (249/50):ℝ) ≤ Real.log (199/50:ℝ) := by
    have h := (log_bounds 32 (249/50) (by norm_num)).1
    convert h using 1
    norm_num
  have h3 :
      ((logLower 32 (249/50):ℝ)+(14159957795647:ℝ)/10^15)/(249/50:ℝ) ≤
        lower (249/50:ℝ) := by
    apply le_trans ?_ actual_lower_249_over_50
    exact div_le_div_of_nonneg_right (add_le_add hlog3 le_rfl)
      (by norm_num : (0:ℝ) ≤ 249/50)
  have hbound : (ordinaryLowerQ:ℝ) ≤
      (500/19:ℝ)*lower (31125/8512:ℝ) -
        (576/19:ℝ)*lower (72/19:ℝ) + 4*lower (249/50:ℝ) := by
    dsimp [ordinaryLowerQ]
    push_cast at h1 h2 ⊢
    nlinarith only [h1, h2, h3]
  calc
    P5OriginalCoefficientArithmetic.ordinaryStartChange ≤
        (500/19:ℝ)*lower (31125/8512:ℝ) -
          (576/19:ℝ)*lower (72/19:ℝ) + 4*lower (249/50:ℝ) :=
      ordinaryLowerQ_pays.trans hbound
    _ = _ := by
      norm_num [lower]
      ring

end
end ImbalancedChen.P5OriginalOrdinaryStartBound

