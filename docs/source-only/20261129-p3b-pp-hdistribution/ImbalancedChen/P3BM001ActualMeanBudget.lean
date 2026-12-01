import ImbalancedChen.P3BM001ActualMean
import ImbalancedChen.P3BM001CauchyMultiplier
import ImbalancedChen.Part3E1MediumCaps

/-!
# Divisor moments for the original M-001 mean error

The two reciprocal totients and the scalar coprime counting error give
the moments 3, 5, 3, 3 on the actual q, d, r, s carriers. The two rough
labels are independent and may coincide. No character estimate enters the
payment of these scalar errors.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private abbrev meanTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => meanTau

private theorem mean_tau_mul (m n : ℕ) : τ (m * n) ≤ τ m * τ n := by
  have h : (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  exact_mod_cast h

private theorem mean_one_div_totient_le {n : ℕ} (hn : 0 < n) :
    1 / (n.totient : ℝ) ≤ τ n / (n : ℝ) := by
  have hphi : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr hn
  have h : (n : ℝ) ≤ (n.totient : ℝ) * τ n := by
    have h := le_totient_mul_fouvryTau_two n
    rw [fouvryTau_two] at h
    exact_mod_cast h
  exact (div_le_div_iff₀ hphi (Nat.cast_pos.mpr hn)).mpr
    (by simpa only [one_mul, mul_one, mul_comm] using h)

private theorem mean_alphaMass_norm_le (a : MediumAtom) (hU : 1 ≤ a.U)
    (ha : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1) (ell r : ℕ) :
    ‖mass a.alphaCarrier a.alpha ell r‖ ≤ 2 * a.U := by
  have hsub : a.alphaCarrier ⊆ factorCarrier a.U := filter_subset _ _
  calc
    _ ≤ ∑ n ∈ a.alphaCarrier,
        ‖if Nat.Coprime n (ell * r) then a.alpha n else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ a.alphaCarrier, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      split_ifs
      · exact ha n hn
      · rw [norm_zero]
        exact zero_le_one
    _ = (a.alphaCarrier.card : ℝ) := by simp
    _ ≤ ((factorCarrier a.U).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    _ ≤ _ := factorCarrier_card_le_two_mul hU

theorem actualLambda_alphaMass_div_totient_norm_le
    (a : MediumAtom) (j k q d r : ℕ)
    (hU : 1 ≤ a.U) (hQ : 1 ≤ a.Q1)
    (ha : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1)
    (h2 : ∀ n ∈ factorCarrier a.Q2, ‖a.gamma2 n‖ ≤ 1)
    (h3 : ∀ n ∈ factorCarrier a.Q3, ‖a.gamma3 n‖ ≤ 1)
    (hq : q ∈ primitiveSmoothMajorantCarrier a)
    (hd : d ∈ dyadicCarrier j) (hr : r ∈ dyadicCarrier k) :
    ‖(actualDispersionLambda a d r * mass a.alphaCarrier a.alpha (q * d) r) /
      (Nat.totient (q * d * r) : ℂ)‖ ≤
      (4 * a.U / ((a.Q1 * (2 : ℝ)^j) * (2 : ℝ)^k)) *
        τ q * τ d ^ 2 * τ r ^ 2 := by
  let Y : ℝ := a.Q1 * (2 : ℝ)^j
  let T : ℝ := (2 : ℝ)^k
  have hQpos := zero_lt_one.trans_le hQ
  have hY : 0 < Y := by
    dsimp only [Y]
    positivity
  have hT : 0 < T := by dsimp only [T]; positivity
  have hq' := (mem_filter.mp hq).1
  have hn : 0 < q * d * r :=
    Nat.mul_pos (Nat.mul_pos (smoothMajorantCarrier_pos hQ hq') (dyadicCarrier_pos hd))
      (dyadicCarrier_pos hr)
  have hgeom : Y * T / 2 ≤ ((q * d * r : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    calc
      _ = (Y / 2) * T := by ring
      _ ≤ _ := mul_le_mul (smoothMajorant_dyadic_product_bounds hQ hq' hd).1
        (dyadicCarrier_real_bounds hr).1 hT.le (by positivity)
  have htau : τ (q * d * r) ≤ τ q * τ d * τ r :=
    (mean_tau_mul (q * d) r).trans
      (mul_le_mul_of_nonneg_right (mean_tau_mul q d) (Nat.cast_nonneg _))
  have hrecip : 1 / ((q * d * r).totient : ℝ) ≤ (τ q * τ d * τ r) / (Y * T / 2) := by
    calc
      _ ≤ τ (q * d * r) / ((q * d * r : ℕ) : ℝ) := mean_one_div_totient_le hn
      _ ≤ (τ q * τ d * τ r) / ((q * d * r : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right htau (Nat.cast_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hgeom
  have hcoeff : ‖actualDispersionLambda a d r‖ ≤ τ d * τ r := by
    exact literalLambda_norm_le a h2 h3 _ _ _ _ d r
  have hlhs :
      ‖(actualDispersionLambda a d r * mass a.alphaCarrier a.alpha (q * d) r) /
        (Nat.totient (q * d * r) : ℂ)‖ =
      ‖actualDispersionLambda a d r‖ * ‖mass a.alphaCarrier a.alpha (q * d) r‖ *
        (1 / ((q * d * r).totient : ℝ)) := by
    rw [norm_div, norm_mul, Complex.norm_natCast, div_eq_mul_inv, one_div]
  rw [hlhs]
  change _ ≤ (4 * a.U / (Y * T)) * τ q * τ d ^ 2 * τ r ^ 2
  calc
    _ ≤ ((τ d * τ r) * (2 * a.U)) * ((τ q * τ d * τ r) / (Y * T / 2)) :=
      mul_le_mul (mul_le_mul hcoeff (mean_alphaMass_norm_le a hU ha (q * d) r)
        (norm_nonneg _) (by positivity)) hrecip (by positivity) (by positivity)
    _ = _ := by
      field_simp [hY.ne', hT.ne']
      ring

private theorem actual_mean_weight_pointwise
    (a : MediumAtom) (j k q d r s : ℕ)
    (hU : 1 ≤ a.U) (hQ : 1 ≤ a.Q1)
    (ha : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1)
    (h2 : ∀ n ∈ factorCarrier a.Q2, ‖a.gamma2 n‖ ≤ 1)
    (h3 : ∀ n ∈ factorCarrier a.Q3, ‖a.gamma3 n‖ ≤ 1)
    (hq : q ∈ primitiveSmoothMajorantCarrier a)
    (hd : d ∈ dyadicCarrier j) (hr : r ∈ dyadicCarrier k) (hs : s ∈ dyadicCarrier k) :
    ‖meanPairCoefficient a (actualDispersionLambda a) q d r s‖ * τ (q * d * r * s) ≤
      (16 * a.U^2 / ((a.Q1 * (2 : ℝ)^j)^2 * ((2 : ℝ)^k)^2)) *
        (τ q ^ 3 * (τ d ^ 5 * (τ r ^ 3 * τ s ^ 3))) := by
  let Y : ℝ := a.Q1 * (2 : ℝ)^j
  let T : ℝ := (2 : ℝ)^k
  let K : ℝ := 4 * a.U / (Y * T)
  have hQpos := zero_lt_one.trans_le hQ
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hT : 0 < T := by dsimp only [T]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have htau : τ (q * d * r * s) ≤ τ q * τ d * τ r * τ s := by
    exact (mean_tau_mul (q * d * r) s).trans (mul_le_mul_of_nonneg_right
      ((mean_tau_mul (q * d) r).trans
        (mul_le_mul_of_nonneg_right (mean_tau_mul q d) (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _))
  have hnr := actualLambda_alphaMass_div_totient_norm_le a j k q d r hU hQ ha h2 h3 hq hd hr
  have hns := actualLambda_alphaMass_div_totient_norm_le a j k q d s hU hQ ha h2 h3 hq hd hs
  rw [meanPairCoefficient, norm_mul, norm_star]
  change _ ≤ (16 * a.U^2 / (Y^2 * T^2)) * _
  calc
    _ ≤ ((K * τ q * τ d ^ 2 * τ r ^ 2) * (K * τ q * τ d ^ 2 * τ s ^ 2)) *
        (τ q * τ d * τ r * τ s) :=
      mul_le_mul (mul_le_mul hnr hns (norm_nonneg _) (by positivity)) htau
        (by positivity) (by positivity)
    _ = _ := by
      dsimp only [K]
      field_simp [hY.ne', hT.ne']
      ring

/-- The literal weighted divisor sum on the original primitive q carrier.
The logarithms come from averaging each of the four divisor weights. -/
theorem actualMeanWeightedDivisorSum_le
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hpsi : ∀ t, |psi t| ≤ 1) :
    (∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
      ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
        |psi ((q : ℝ) / a.Q1)| * ‖meanPairCoefficient a (actualDispersionLambda a) q d r s‖ *
          τ (q * d * r * s)) ≤
      320 * a.U^2 / (a.Q1 * (2 : ℝ)^j) *
        (1 + Real.log (5 * a.Q1 / 2))^7 *
        (1 + Real.log (2 * (2 : ℝ)^j))^31 *
        (1 + Real.log (2 * (2 : ℝ)^k))^14 := by
  obtain ⟨hU, _, hQ, _, _, _, _, _, _, _, _, _, ha, _, _, _, h2, h3⟩ := hAdm
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let R := dyadicCarrier k
  let Y : ℝ := a.Q1 * (2 : ℝ)^j
  let T : ℝ := (2 : ℝ)^k
  let K : ℝ := 16 * a.U^2 / (Y^2 * T^2)
  let LQ : ℝ := 1 + Real.log (5 * a.Q1 / 2)
  let LD : ℝ := 1 + Real.log (2 * (2 : ℝ)^j)
  let LR : ℝ := 1 + Real.log (2 * T)
  have hQpos := zero_lt_one.trans_le hQ
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hT : 0 < T := by dsimp only [T]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hQsum : (∑ q ∈ Q, τ q ^ 3) ≤ (5 * a.Q1 / 2) * LQ^7 := by
    have hsub : Q ⊆ Icc 1 (Nat.floor (2 * (5 * a.Q1 / 4))) := by
      intro q hq
      have hq' : q ∈ smoothMajorantCarrier a.Q1 := (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨smoothMajorantCarrier_pos hQ hq', Nat.le_floor
        (by linarith only [(smoothMajorantCarrier_bounds hQ hq').2])⟩
    have hm := principalVariance_rough_divisor_mean Q (by linarith : 1 ≤ 5 * a.Q1 / 4) hsub 3
    have heq : 2 * (5 * a.Q1 / 4) = 5 * a.Q1 / 2 := by ring
    simpa only [heq, LQ, Nat.reducePow, Nat.reduceSub] using hm
  have hDsum : (∑ d ∈ D, τ d ^ 5) ≤ (2 * (2 : ℝ)^j) * LD^31 := by
    simpa only [D, LD, Nat.reducePow, Nat.reduceSub] using
      principalVariance_rough_divisor_mean (dyadicCarrier j)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (dyadicCarrier_subset j) 5
  have hRsum : (∑ r ∈ R, τ r ^ 3) ≤ (2 * T) * LR^7 := by
    simpa only [R, T, LR, Nat.reducePow, Nat.reduceSub] using
      principalVariance_rough_divisor_mean (dyadicCarrier k)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (dyadicCarrier_subset k) 3
  have hQnonneg : 0 ≤ ∑ q ∈ Q, τ q ^ 3 := sum_nonneg fun _ _ => by positivity
  have hDnonneg : 0 ≤ ∑ d ∈ D, τ d ^ 5 := sum_nonneg fun _ _ => by positivity
  have hRnonneg : 0 ≤ ∑ r ∈ R, τ r ^ 3 := sum_nonneg fun _ _ => by positivity
  change (∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R, _) ≤
    320 * a.U^2 / Y * LQ^7 * LD^31 * LR^14
  calc
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R,
        K * (τ q ^ 3 * (τ d ^ 5 * (τ r ^ 3 * τ s ^ 3))) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro s hs
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
        (norm_nonneg _) (hpsi _)) (Nat.cast_nonneg _)).trans ?_
      exact actual_mean_weight_pointwise a j k q d r s hU hQ ha
        (fun n hn => (h2 n hn).1) (fun n hn => (h3 n hn).1) hq hd hr hs
    _ = K * ((∑ q ∈ Q, τ q ^ 3) * ((∑ d ∈ D, τ d ^ 5) *
        ((∑ r ∈ R, τ r ^ 3) * (∑ s ∈ R, τ s ^ 3)))) := by
      symm
      rw [Finset.sum_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro q _
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro d _
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro r _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ K * (((5 * a.Q1 / 2) * LQ^7) * (((2 * (2 : ℝ)^j) * LD^31) *
        (((2 * T) * LR^7) * ((2 * T) * LR^7)))) := by
      apply mul_le_mul_of_nonneg_left _ hK
      have hhR := mul_le_mul hRsum hRsum hRnonneg (hRnonneg.trans hRsum)
      have hhD := mul_le_mul hDsum hhR (mul_nonneg hRnonneg hRnonneg) (hDnonneg.trans hDsum)
      exact mul_le_mul hQsum hhD (mul_nonneg hDnonneg (mul_nonneg hRnonneg hRnonneg))
        (hQnonneg.trans hQsum)
    _ = (K * ((5 * a.Q1 / 2) * (2 * (2 : ℝ)^j) * (2 * T) * (2 * T))) *
        LQ^7 * LD^31 * LR^14 := by
      have hpow : LR^14 = LR^7 * LR^7 := by
        rw [← pow_add]
      rw [hpow]
      ac_rfl
    _ = _ := by
      have hfront : K * ((5 * a.Q1 / 2) * (2 * (2 : ℝ)^j) * (2 * T) * (2 * T)) =
          320 * a.U^2 / Y := by
        dsimp only [K]
        field_simp [hY.ne', hT.ne']
        dsimp only [Y]
        ring
      rw [hfront]

theorem one_add_log_le_of_le_eight_scale_sq {x A : ℝ} (hx : Real.exp 1 ≤ x)
    (hA : 1 ≤ A) (hAx : A ≤ 8 * x^2) :
    1 + Real.log A ≤ (3 + Real.log 8) * Real.log x := by
  have hx0 := (Real.exp_pos 1).trans_le hx
  have hxlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hlog8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hA) hAx
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (pow_ne_zero 2 hx0.ne'),
    Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  calc
    _ ≤ (1 + Real.log 8) + 2 * Real.log x := by linarith
    _ ≤ (1 + Real.log 8) * Real.log x + 2 * Real.log x :=
      add_le_add (le_mul_of_one_le_right (by linarith : 0 ≤ 1 + Real.log (8 : ℝ)) hxlog) le_rfl
    _ = _ := by ring

/-- A fixed logarithmic exponent pays the original S1 coefficient weights
uniformly over all dyadic blocks. The coefficients vanish on unoccupied
blocks, so only occupied blocks need polynomial scale caps. -/
theorem actualMeanWeightedDivisorSum_log_le
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hsigma : 0 ≤ sigma)
    (hAdm : MediumAdmissible B sigma kappa c0 a) (hpsi : ∀ t, |psi t| ≤ 1) :
    (∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
      ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
        |psi ((q : ℝ) / a.Q1)| * ‖meanPairCoefficient a (actualDispersionLambda a) q d r s‖ *
          τ (q * d * r * s)) ≤
      (320 * (3 + Real.log 8)^52) * a.U^2 * (Real.log a.scale)^52 /
        (a.Q1 * (2 : ℝ)^j) := by
  let x := a.scale
  let z := x ^ (1 / (Real.log (Real.log x)) ^ 3)
  let y := x ^ (1 / Real.log (Real.log x))
  let L := (3 + Real.log 8) * Real.log x
  have hQ1 : 1 ≤ a.Q1 := hAdm.2.2.1
  have hQ1pos := zero_lt_one.trans_le hQ1
  have hQ2 : 1 ≤ a.Q2 := hAdm.2.2.2.1
  have hQ3 : 1 ≤ a.Q3 := hAdm.2.2.2.2.1
  have hx : Real.exp (Real.exp 1) < x := hAdm.2.2.2.2.2.1
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hxe : Real.exp 1 ≤ x := (Real.exp_le_exp.mpr he1).trans hx.le
  have hx1 := he1.trans hxe
  have hx0 := zero_lt_one.trans_le hx1
  have hlogx : Real.exp 1 < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos (Real.exp 1)) hx
  have hloglogx : 1 < Real.log (Real.log x) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlogx
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact mul_nonneg (add_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg hx1)
  by_cases hocc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0
  · obtain ⟨hD, hT⟩ := actualBlock_scale_bounds a z y j k hQ2 hQ3 hocc
    obtain ⟨hQx, hQ23x⟩ := medium_e1_factorLengths_le_scale hsigma hx1 hAdm
    have hyx : y ≤ x := by
      dsimp only [y]
      calc
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1
          ((div_le_one (zero_lt_one.trans hloglogx)).2 hloglogx.le)
        _ = x := Real.rpow_one x
    have hDcap : (2 : ℝ)^j ≤ x^2 := hD.trans
      (pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hyx 2)
    have hTcap : (2 : ℝ)^k ≤ 4 * x := by
      calc
        _ ≤ 4 * a.Q2 * a.Q3 := hT
        _ = 4 * (a.Q2 * a.Q3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ23x (by norm_num)
    have hx2 : x ≤ x^2 := by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx1)]
    have hD1 : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    have hT1 : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
    have hQarg : 1 ≤ 5 * a.Q1 / 2 := by linarith
    have hDarg : 1 ≤ 2 * (2 : ℝ)^j := by linarith
    have hTarg : 1 ≤ 2 * (2 : ℝ)^k := by linarith
    have hQlog : 1 + Real.log (5 * a.Q1 / 2) ≤ L :=
      one_add_log_le_of_le_eight_scale_sq hxe hQarg (by linarith only [hQx, hx2, hx0])
    have hDlog : 1 + Real.log (2 * (2 : ℝ)^j) ≤ L :=
      one_add_log_le_of_le_eight_scale_sq hxe hDarg (by linarith only [hDcap, sq_nonneg x])
    have hTlog : 1 + Real.log (2 * (2 : ℝ)^k) ≤ L :=
      one_add_log_le_of_le_eight_scale_sq hxe hTarg (by linarith only [hTcap, hx2])
    have hQlog0 := add_nonneg zero_le_one (Real.log_nonneg hQarg)
    have hDlog0 := add_nonneg zero_le_one (Real.log_nonneg hDarg)
    have hTlog0 := add_nonneg zero_le_one (Real.log_nonneg hTarg)
    refine (actualMeanWeightedDivisorSum_le a j k psi hAdm hpsi).trans ?_
    calc
      _ ≤ (320 * a.U^2 / (a.Q1 * (2 : ℝ)^j)) * L^7 * L^31 * L^14 := by
        exact mul_le_mul
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQlog0 hQlog 7) (by positivity))
            (pow_le_pow_left₀ hDlog0 hDlog 31) (by positivity) (by positivity))
          (pow_le_pow_left₀ hTlog0 hTlog 14) (by positivity) (by positivity)
      _ = _ := by
        have hpow : L^7 * L^31 * L^14 = L^52 := by rw [← pow_add, ← pow_add]
        calc
          _ = (320 * a.U^2 / (a.Q1 * (2 : ℝ)^j)) * (L^7 * L^31 * L^14) := by ac_rfl
          _ = (320 * a.U^2 / (a.Q1 * (2 : ℝ)^j)) * L^52 := by rw [hpow]
          _ = _ := by
            dsimp only [L, x]
            rw [mul_pow]
            simp only [div_eq_mul_inv]
            ac_rfl
  · have hzero (d : ℕ) (hd : d ∈ dyadicCarrier j)
        (r : ℕ) (hr : r ∈ dyadicCarrier k) : actualDispersionLambda a d r = 0 :=
      not_not.mp (fun hn => hocc ⟨d, hd, r, hr, hn⟩)
    have hz : (∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
        ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
          |psi ((q : ℝ) / a.Q1)| * ‖meanPairCoefficient a (actualDispersionLambda a) q d r s‖ *
            τ (q * d * r * s)) = 0 := by
      apply sum_eq_zero
      intro q _
      apply sum_eq_zero
      intro d hd
      apply sum_eq_zero
      intro r hr
      apply sum_eq_zero
      intro s _
      simp only [meanPairCoefficient, hzero d hd r hr, zero_mul, zero_div,
        norm_zero, mul_zero]
    rw [hz]
    positivity

private theorem actualDyadicDispersionS1_sub_main_norm_le_weighted
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) (mainMass C : ℝ)
    (hQ : 1 ≤ a.Q1)
    (hScalar : ∀ N : ℕ, 0 < N →
      |meanCoprimeRemainder (smoothMajorantCarrier a.V)
        (fun m => psi ((m : ℝ) / a.V)) mainMass N| ≤ C * τ N) :
    ‖(actualDyadicDispersionS1 a j k psi : ℂ) -
        (mainMass : ℂ) * mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
          (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a)
          (fun q => psi ((q : ℝ) / a.Q1))‖ ≤
      C * (∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
        ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
          |psi ((q : ℝ) / a.Q1)| *
            ‖meanPairCoefficient a (actualDispersionLambda a) q d r s‖ *
            τ (q * d * r * s)) := by
  rw [actualDyadicDispersionS1_sub_main_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
        ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
          C * (|psi ((q : ℝ) / a.Q1)| *
            ‖meanPairCoefficient a (actualDispersionLambda a) q d r s‖ * τ (q * d * r * s)) := by
      refine sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun d hd => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun r hr => (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro s hs
      have hN := Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (smoothMajorantCarrier_pos hQ (mem_filter.mp hq).1)
          (dyadicCarrier_pos hd)) (dyadicCarrier_pos hr)) (dyadicCarrier_pos hs)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hScalar _ hN) (by positivity)).trans_eq (by ac_rfl)
    _ = _ := by simp only [← Finset.mul_sum]

/-- Payment of a scalar coprime-count estimate on the very carrier in
the original S1. The final estimation of the scalar counting error is
separate from the four divisor moments paid here. -/
theorem actualDyadicDispersionS1_sub_main_norm_le_of_scalar
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) (mainMass C : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hpsi : ∀ t, |psi t| ≤ 1) (hC : 0 ≤ C)
    (hScalar : ∀ N : ℕ, 0 < N →
      |meanCoprimeRemainder (smoothMajorantCarrier a.V)
        (fun m => psi ((m : ℝ) / a.V)) mainMass N| ≤ C * τ N) :
    ‖(actualDyadicDispersionS1 a j k psi : ℂ) -
        (mainMass : ℂ) * mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
          (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a)
          (fun q => psi ((q : ℝ) / a.Q1))‖ ≤
      C * (320 * a.U^2 / (a.Q1 * (2 : ℝ)^j) *
        (1 + Real.log (5 * a.Q1 / 2))^7 *
        (1 + Real.log (2 * (2 : ℝ)^j))^31 *
        (1 + Real.log (2 * (2 : ℝ)^k))^14) := by
  exact (actualDyadicDispersionS1_sub_main_norm_le_weighted a j k psi mainMass C
    hAdm.2.2.1 hScalar).trans
    (mul_le_mul_of_nonneg_left (actualMeanWeightedDivisorSum_le a j k psi hAdm hpsi) hC)

/-- The original S1 remainder at the manuscript's logarithmic scale,
after supplying the scalar coprime-count error for the chosen profile. -/
theorem actualDyadicDispersionS1_sub_main_norm_log_le_of_scalar
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) (mainMass C : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hsigma : 0 ≤ sigma)
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hpsi : ∀ t, |psi t| ≤ 1) (hC : 0 ≤ C)
    (hScalar : ∀ N : ℕ, 0 < N →
      |meanCoprimeRemainder (smoothMajorantCarrier a.V)
        (fun m => psi ((m : ℝ) / a.V)) mainMass N| ≤ C * τ N) :
    ‖(actualDyadicDispersionS1 a j k psi : ℂ) -
        (mainMass : ℂ) * mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
          (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a)
          (fun q => psi ((q : ℝ) / a.Q1))‖ ≤
      C * ((320 * (3 + Real.log 8)^52) * a.U^2 * (Real.log a.scale)^52 /
        (a.Q1 * (2 : ℝ)^j)) := by
  exact (actualDyadicDispersionS1_sub_main_norm_le_weighted a j k psi mainMass C
    hAdm.2.2.1 hScalar).trans
    (mul_le_mul_of_nonneg_left
      (actualMeanWeightedDivisorSum_log_le a j k psi hsigma hAdm hpsi) hC)

end
end ImbalancedChen.Part3.M001
