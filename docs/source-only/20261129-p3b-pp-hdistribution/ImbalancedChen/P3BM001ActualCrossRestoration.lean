import ImbalancedChen.P3BM001ActualCross
import ImbalancedChen.P3BM001ActualMeanBudget
import ImbalancedChen.P3BM001ResidueSubpower
import ImbalancedChen.Part3GevreyCutoff

/-!
# The exact-product restoration cost in the original S2' cross term

The signed equality stays on the full smooth m carrier. Its pair support
injects into the divisor antidiagonal of the nonzero absolute residue.
The remaining labelled weights use divisor moments one, three, one, and two.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Classical Finset Filter Asymptotics
open scoped BigOperators Topology

private abbrev crossTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => crossTau

/-- The equality correction subtracted from the restored progression
in `actualDyadicDispersionS2_eq_restored_sub_rejected_sub_exact`. -/
def actualCrossExactRestoration (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) : ℂ :=
  actualDyadicCrossSum a j k psi (fun ell r _ n m =>
    n.Coprime (ell * r) ∧ ((n * m : ℕ) : ℤ) = a.residue)

private theorem cross_exact_pair_mass_norm_le (a : MediumAtom) (N : ℕ)
    (psi : ℝ → ℝ) (hpsi : ∀ t, |psi t| ≤ 1) (hres : a.residue ≠ 0)
    (ha : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1) :
    ‖∑ n ∈ a.alphaCarrier, a.alpha n *
      ∑ m ∈ smoothMajorantCarrier a.V, if n.Coprime N ∧ ((n * m : ℕ) : ℤ) = a.residue
        then (psi ((m : ℝ) / a.V) : ℂ) else 0‖ ≤ τ a.residue.natAbs := by
  let P := (a.alphaCarrier ×ˢ smoothMajorantCarrier a.V).filter fun p =>
    p.1.Coprime N ∧ ((p.1 * p.2 : ℕ) : ℤ) = a.residue
  have hsum : (∑ n ∈ a.alphaCarrier, a.alpha n *
      ∑ m ∈ smoothMajorantCarrier a.V, if n.Coprime N ∧ ((n * m : ℕ) : ℤ) = a.residue
        then (psi ((m : ℝ) / a.V) : ℂ) else 0) =
      ∑ p ∈ P, a.alpha p.1 * (psi ((p.2 : ℝ) / a.V) : ℂ) := by
    unfold P
    rw [sum_filter, sum_product]
    simp only [mul_sum]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    split_ifs <;> simp
  have hsub : P ⊆ a.residue.natAbs.divisorsAntidiagonal := by
    intro p hp
    have he := (mem_filter.mp hp).2.2
    have hprod : p.1 * p.2 = a.residue.natAbs := by
      simpa only [Int.natAbs_natCast] using congrArg Int.natAbs he
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨hprod, Int.natAbs_ne_zero.mpr hres⟩
  have hcard : P.card ≤ a.residue.natAbs.divisors.card := by
    calc
      _ ≤ a.residue.natAbs.divisorsAntidiagonal.card := card_le_card hsub
      _ = _ := by rw [← Nat.map_div_right_divisors]; exact card_map _
  rw [hsum]
  calc
    _ ≤ ∑ p ∈ P, ‖a.alpha p.1 * (psi ((p.2 : ℝ) / a.V) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hn := (mem_product.mp (mem_filter.mp hp).1).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (ha _ hn) (hpsi _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (P.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard

private theorem cross_exact_row_norm_le (a : MediumAtom) (j k q d r s : ℕ)
    (psi : ℝ → ℝ) (hpsi : ∀ t, |psi t| ≤ 1)
    (hres : a.residue ≠ 0) (hU : 1 ≤ a.U) (hQ : 1 ≤ a.Q1)
    (ha : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1)
    (h2 : ∀ n ∈ factorCarrier a.Q2, ‖a.gamma2 n‖ ≤ 1)
    (h3 : ∀ n ∈ factorCarrier a.Q3, ‖a.gamma3 n‖ ≤ 1)
    (hq : q ∈ primitiveSmoothMajorantCarrier a) (hd : d ∈ dyadicCarrier j)
    (hs : s ∈ dyadicCarrier k) :
    ‖∑ n ∈ a.alphaCarrier,
      crossWeight a (actualDispersionLambda a) (fun q => psi ((q : ℝ) / a.Q1)) q d r s n *
        ∑ m ∈ smoothMajorantCarrier a.V,
          if n.Coprime (q * d * r) ∧ ((n * m : ℕ) : ℤ) = a.residue
            then (psi ((m : ℝ) / a.V) : ℂ) else 0‖ ≤
      (4 * a.U / ((a.Q1 * (2 : ℝ)^j) * (2 : ℝ)^k) * τ a.residue.natAbs) *
        (τ q * (τ d ^ 3 * (τ r * τ s ^ 2))) := by
  let K := 4 * a.U / ((a.Q1 * (2 : ℝ)^j) * (2 : ℝ)^k)
  let L := actualDispersionLambda a d s * mass a.alphaCarrier a.alpha (q * d) s /
    (Nat.totient (q * d * s) : ℂ)
  let W := (psi ((q : ℝ) / a.Q1) : ℂ) * actualDispersionLambda a d r * star L
  let M (n : ℕ) := ∑ m ∈ smoothMajorantCarrier a.V,
    if n.Coprime (q * d * r) ∧ ((n * m : ℕ) : ℤ) = a.residue
      then (psi ((m : ℝ) / a.V) : ℂ) else 0
  have hrow : (∑ n ∈ a.alphaCarrier,
      crossWeight a (actualDispersionLambda a) (fun q => psi ((q : ℝ) / a.Q1)) q d r s n * M n) =
      W * ∑ n ∈ a.alphaCarrier, a.alpha n * M n := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [crossWeight, W, L, mul_div_assoc]
    ring
  change ‖∑ n ∈ a.alphaCarrier,
      crossWeight a (actualDispersionLambda a) (fun q => psi ((q : ℝ) / a.Q1)) q d r s n * M n‖ ≤ _
  rw [hrow, norm_mul]
  have hL : ‖L‖ ≤ K * τ q * τ d ^ 2 * τ s ^ 2 :=
    actualLambda_alphaMass_div_totient_norm_le a j k q d s hU hQ ha h2 h3 hq hd hs
  have hr : ‖actualDispersionLambda a d r‖ ≤ τ d * τ r :=
    literalLambda_norm_le a h2 h3 _ _ _ _ d r
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hW : ‖W‖ ≤ (τ d * τ r) * (K * τ q * τ d ^ 2 * τ s ^ 2) := by
    dsimp only [W]
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul
      ((mul_le_mul_of_nonneg_right (hpsi _) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hr)) hL (norm_nonneg _) (by positivity)
  calc
    _ ≤ ((τ d * τ r) * (K * τ q * τ d ^ 2 * τ s ^ 2)) * τ a.residue.natAbs :=
      mul_le_mul hW (cross_exact_pair_mass_norm_le a (q * d * r) psi hpsi hres ha)
        (norm_nonneg _) (by positivity)
    _ = _ := by change _ = (K * τ a.residue.natAbs) * _; ring

/-- Explicit dyadic estimate for the full equality correction, including
the conjugated second mass and both smooth weights. -/
theorem actualCrossExactRestoration_norm_le (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hres : a.residue ≠ 0) (hpsi : ∀ t, |psi t| ≤ 1) :
    ‖actualCrossExactRestoration a j k psi‖ ≤
      80 * a.U * (2 : ℝ)^k * τ a.residue.natAbs *
        (1 + Real.log (5 * a.Q1 / 2)) *
        (1 + Real.log (2 * (2 : ℝ)^j))^7 *
        (1 + Real.log (2 * (2 : ℝ)^k))^4 := by
  obtain ⟨hU, _, hQ, _, _, _, _, _, _, _, _, _, ha, _, _, _, h2, h3⟩ := hAdm
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let R := dyadicCarrier k
  let Y := a.Q1 * (2 : ℝ)^j
  let T := (2 : ℝ)^k
  let K := 4 * a.U / (Y * T) * τ a.residue.natAbs
  let LQ := 1 + Real.log (5 * a.Q1 / 2)
  let LD := 1 + Real.log (2 * (2 : ℝ)^j)
  let LR := 1 + Real.log (2 * T)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hQsum : (∑ q ∈ Q, τ q) ≤ (5 * a.Q1 / 2) * LQ := by
    have hsub : Q ⊆ Icc 1 (Nat.floor (2 * (5 * a.Q1 / 4))) := by
      intro q hq
      have hq' : q ∈ smoothMajorantCarrier a.Q1 := (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨smoothMajorantCarrier_pos hQ hq', Nat.le_floor
        (by linarith only [(smoothMajorantCarrier_bounds hQ hq').2])⟩
    have h := principalVariance_rough_divisor_mean Q (by linarith : 1 ≤ 5 * a.Q1 / 4) hsub 1
    have heq : 2 * (5 * a.Q1 / 4) = 5 * a.Q1 / 2 := by ring
    simpa only [heq, LQ, Nat.reducePow, Nat.reduceSub, pow_one] using h
  have hDsum : (∑ d ∈ D, τ d ^ 3) ≤ (2 * (2 : ℝ)^j) * LD^7 := by
    simpa only [D, LD, Nat.reducePow, Nat.reduceSub] using
      principalVariance_rough_divisor_mean (dyadicCarrier j)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (dyadicCarrier_subset j) 3
  have hRsum : (∑ r ∈ R, τ r) ≤ (2 * T) * LR := by
    simpa only [R, T, LR, Nat.reducePow, Nat.reduceSub, pow_one] using
      principalVariance_rough_divisor_mean (dyadicCarrier k)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (dyadicCarrier_subset k) 1
  have hSsum : (∑ s ∈ R, τ s ^ 2) ≤ (2 * T) * LR^3 := by
    simpa only [R, T, LR, Nat.reducePow, Nat.reduceSub] using
      principalVariance_rough_divisor_mean (dyadicCarrier k)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (dyadicCarrier_subset k) 2
  have hQ0 : 0 ≤ ∑ q ∈ Q, τ q := sum_nonneg fun _ _ => by positivity
  have hD0 : 0 ≤ ∑ d ∈ D, τ d ^ 3 := sum_nonneg fun _ _ => by positivity
  have hR0 : 0 ≤ ∑ r ∈ R, τ r := sum_nonneg fun _ _ => by positivity
  have hS0 : 0 ≤ ∑ s ∈ R, τ s ^ 2 := sum_nonneg fun _ _ => by positivity
  unfold actualCrossExactRestoration actualDyadicCrossSum crossSum
  calc
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R, K * (τ q * (τ d ^ 3 * (τ r * τ s ^ 2))) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      have hite (n m : ℕ) :
          @ite ℂ (n.Coprime (q * d * r) ∧ ((n * m : ℕ) : ℤ) = a.residue)
            (Classical.propDecidable _) (psi ((m : ℝ) / a.V) : ℂ) 0 =
          (if n.Coprime (q * d * r) ∧ ((n * m : ℕ) : ℤ) = a.residue
            then (psi ((m : ℝ) / a.V) : ℂ) else 0) := by
        by_cases hh : n.Coprime (q * d * r) ∧ ((n * m : ℕ) : ℤ) = a.residue
        · simp only [if_pos hh]
        · simp only [if_neg hh]
      refine (le_of_eq (congrArg norm ?_)).trans
        (cross_exact_row_norm_le a j k q d r s psi hpsi hres hU hQ ha
          (fun n hn => (h2 n hn).1) (fun n hn => (h3 n hn).1) hq hd hs)
      apply sum_congr rfl
      intro n _
      congr 1
      exact sum_congr rfl (fun m _ => hite n m)
    _ = K * ((∑ q ∈ Q, τ q) * ((∑ d ∈ D, τ d ^ 3) *
        ((∑ r ∈ R, τ r) * (∑ s ∈ R, τ s ^ 2)))) := by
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
    _ ≤ K * (((5 * a.Q1 / 2) * LQ) * (((2 * (2 : ℝ)^j) * LD^7) *
        (((2 * T) * LR) * ((2 * T) * LR^3)))) := by
      apply mul_le_mul_of_nonneg_left _ hK
      have hRS := mul_le_mul hRsum hSsum hS0 (hR0.trans hRsum)
      have hDRS := mul_le_mul hDsum hRS (mul_nonneg hR0 hS0) (hD0.trans hDsum)
      exact mul_le_mul hQsum hDRS (mul_nonneg hD0 (mul_nonneg hR0 hS0)) (hQ0.trans hQsum)
    _ = _ := by
      have hfront : K * ((5 * a.Q1 / 2) * (2 * (2 : ℝ)^j) * (2 * T) * (2 * T)) =
          80 * a.U * T * τ a.residue.natAbs := by
        dsimp only [K]
        field_simp [hY.ne', hT.ne']
        dsimp only [Y]
        ring
      calc
        _ = (K * ((5 * a.Q1 / 2) * (2 * (2 : ℝ)^j) * (2 * T) * (2 * T))) *
            LQ * LD^7 * (LR * LR^3) := by ac_rfl
        _ = _ := by rw [hfront, ← pow_succ' LR 3]

/-- The true restoration has one residue divisor factor and logarithmic
exponent twelve on the actual dyadic blocks. -/
theorem actualCrossExactRestoration_norm_log_le
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hsigma : 0 ≤ sigma)
    (hAdm : MediumAdmissible B sigma kappa c0 a) (hc0 : 0 < c0)
    (hpsi : ∀ t, |psi t| ≤ 1) :
    ‖actualCrossExactRestoration a j k psi‖ ≤
      (80 * (3 + Real.log 8)^12) * a.U * (2 : ℝ)^k *
        τ a.residue.natAbs * (Real.log a.scale)^12 := by
  let x := a.scale
  let z := x ^ (1 / (Real.log (Real.log x)) ^ 3)
  let y := x ^ (1 / Real.log (Real.log x))
  let L := (3 + Real.log 8) * Real.log x
  have hQ1 : 1 ≤ a.Q1 := hAdm.2.2.1
  have hQ2 : 1 ≤ a.Q2 := hAdm.2.2.2.1
  have hQ3 : 1 ≤ a.Q3 := hAdm.2.2.2.2.1
  have hx : Real.exp (Real.exp 1) < x := hAdm.2.2.2.2.2.1
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hxe : Real.exp 1 ≤ x := (Real.exp_le_exp.mpr he1).trans hx.le
  have hx1 := he1.trans hxe
  have hx0 := zero_lt_one.trans_le hx1
  have hU : 1 ≤ a.U := hAdm.1
  have hlog8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogx : Real.exp 1 < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos (Real.exp 1)) hx
  have hloglogx : 1 < Real.log (Real.log x) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlogx
  have hL : 0 ≤ L := mul_nonneg (by linarith) (Real.log_nonneg hx1)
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
    have hDlog0 := add_nonneg zero_le_one (Real.log_nonneg hDarg)
    have hTlog0 := add_nonneg zero_le_one (Real.log_nonneg hTarg)
    refine (actualCrossExactRestoration_norm_le a j k psi hAdm
      (mediumAdmissible_residue_ne_zero a hAdm hc0) hpsi).trans ?_
    calc
      _ ≤ (80 * a.U * (2 : ℝ)^k * τ a.residue.natAbs) * L * L^7 * L^4 := by
        exact mul_le_mul
          (mul_le_mul
            (mul_le_mul_of_nonneg_left hQlog (by positivity))
            (pow_le_pow_left₀ hDlog0 hDlog 7) (by positivity) (by positivity))
          (pow_le_pow_left₀ hTlog0 hTlog 4) (by positivity) (by positivity)
      _ = _ := by
        have hp : L * L^7 * L^4 = L^12 := by ring
        calc
          _ = (80 * a.U * (2 : ℝ)^k * τ a.residue.natAbs) * (L * L^7 * L^4) := by ring
          _ = _ := by rw [hp]; dsimp only [L, x]; ring
  · have hzero (d : ℕ) (hd : d ∈ dyadicCarrier j)
        (r : ℕ) (hr : r ∈ dyadicCarrier k) : actualDispersionLambda a d r = 0 :=
      not_not.mp (fun hn => hocc ⟨d, hd, r, hr, hn⟩)
    have hz : actualCrossExactRestoration a j k psi = 0 := by
      unfold actualCrossExactRestoration actualDyadicCrossSum crossSum
      apply sum_eq_zero
      intro q _
      apply sum_eq_zero
      intro d hd
      apply sum_eq_zero
      intro r hr
      simp only [crossWeight, hzero d hd r hr, mul_zero, zero_mul, sum_const_zero]
    rw [hz, norm_zero]
    positivity

/-- For the actual Gevrey profile the equality restoration in the original
cross term is O(U R x^ε), using only the original admissibility conditions. -/
theorem actualCrossExactRestoration_fixedCutoff_subpower (B : ℕ) (kappa : ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ (sigma c0 : ℝ) (a : MediumAtom), 0 ≤ sigma → 0 < c0 →
        MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale → ∀ j k : ℕ,
        ‖actualCrossExactRestoration a j k GevreyCutoff.cutoff‖ ≤
          C * a.U * (2 : ℝ)^k * a.scale ^ epsilon := by
  let δ := epsilon / 2
  have hδ : 0 < δ := half_pos hepsilon
  obtain ⟨C, hC, hres⟩ := residue_divisor_pow_subpower B kappa hδ
  have hs : (fun x : ℝ => Real.log x ^ (12 : ℕ)) =o[atTop] (fun x => x ^ δ) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (12 : ℕ) hδ
  have hb := hs.bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hb
  have hlog8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  let K := 80 * (3 + Real.log 8)^12
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K * C, mul_pos hK hC, max x0 2, by linarith [le_max_right x0 2], ?_⟩
  intro sigma c0 a hsigma hc0 hAdm hx j k
  have hscale1 : 1 ≤ a.scale := by linarith [le_max_right x0 2]
  have hscale0 := zero_lt_one.trans_le hscale1
  have hlog := Real.log_nonneg hscale1
  have hU : 1 ≤ a.U := hAdm.1
  have hp : ∀ t, |GevreyCutoff.cutoff t| ≤ 1 := by
    intro t
    have ht := GevreyCutoff.cutoff_mem_Icc t
    simpa only [abs_of_nonneg ht.1] using ht.2
  have hpowlog : (Real.log a.scale)^12 ≤ a.scale ^ δ := by
    have h := hx0 _ ((le_max_left x0 2).trans hx)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog 12),
      abs_of_nonneg (Real.rpow_nonneg hscale0.le _), one_mul] using h
  have htau1 : 1 ≤ τ a.residue.natAbs := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr
      (Int.natAbs_ne_zero.mpr (mediumAdmissible_residue_ne_zero a hAdm hc0))⟩)
  have htau : τ a.residue.natAbs ≤ C * a.scale ^ δ := by
    have h := pow_le_pow_right₀ htau1 (by omega : 1 ≤ B + 1)
    exact (by simpa only [pow_one] using h :
      τ a.residue.natAbs ≤ τ a.residue.natAbs ^ (B + 1)).trans (hres sigma c0 a hc0 hAdm)
  refine (actualCrossExactRestoration_norm_log_le a j k _ hsigma hAdm hc0 hp).trans ?_
  calc
    _ ≤ (K * a.U * (2 : ℝ)^k) * (C * a.scale ^ δ) * a.scale ^ δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left htau (by positivity)) hpowlog
        (pow_nonneg hlog _) (by positivity)
    _ = _ := by
      have hδ2 : δ + δ = epsilon := by dsimp [δ]; ring
      calc
        _ = (K * C * a.U * (2 : ℝ)^k) * (a.scale ^ δ * a.scale ^ δ) := by ring
        _ = _ := by rw [← Real.rpow_add hscale0, hδ2]

end
end ImbalancedChen.Part3.M001
