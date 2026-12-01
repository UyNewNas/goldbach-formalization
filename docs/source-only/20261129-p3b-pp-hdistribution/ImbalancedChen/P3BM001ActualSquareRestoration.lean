import ImbalancedChen.P3BM001ActualSquareCRT
import ImbalancedChen.P3BM001ActualSquareRestorationCount
import ImbalancedChen.P3BM001ResidueSubpower
import ImbalancedChen.P3BM001LiteralLambdaSharp
import ImbalancedChen.P3BM001CauchyMultiplier
import ImbalancedChen.Part3E1MediumCaps

/-!
# The cost of restoring one signed equality in the original S3'

The clean predicate and both primitive progressions stay on the original
carriers. A nonzero Lambda row supplies the common class modulo q*d;
separation makes the other shifted product nonzero. The finite divisor
count pays the equality on either side with the same bound.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology

/-- The equality term subtracted after restoring the clean S3' pair. -/
def actualDyadicSquareRestoration (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) (T : ℝ) : ℂ :=
  actualDyadicSquareSum a j k psi (fun ell r s n₁ n₂ m =>
    squarePrimitivePair a ell r s n₁ n₂ m ∧ squareCleanMask T ell r s n₁ n₂ ∧
      (((n₁ * m : ℕ) : ℤ) = a.residue ∨ ((n₂ * m : ℕ) : ℤ) = a.residue))

private theorem square_restore_indicator_nonneg (P : Prop) :
    0 ≤ (if P then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

private theorem square_restore_weight_norm_le (a : MediumAtom) (q d r s n₁ n₂ m : ℕ)
    (psi : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hpsi : ∀ t, |psi t| ≤ 1)
    (hr : ‖actualDispersionLambda a d r‖ ≤ B) (hs : ‖actualDispersionLambda a d s‖ ≤ B)
    (hn₁ : ‖a.alpha n₁‖ ≤ 1) (hn₂ : ‖a.alpha n₂‖ ≤ 1) :
    ‖squareWeight a q d r s n₁ n₂ psi * (psi ((m : ℝ) / a.V) : ℂ)‖ ≤ B^2 := by
  have hl : |psi ((q : ℝ) / a.Q1)| * ‖actualDispersionLambda a d r‖ * ‖a.alpha n₁‖ ≤ B := by
    simpa only [one_mul, mul_one] using (mul_le_mul
      (mul_le_mul (hpsi _) hr (norm_nonneg _) zero_le_one)
      hn₁ (norm_nonneg _) (mul_nonneg zero_le_one hB))
  have hh : ‖actualDispersionLambda a d s‖ * ‖a.alpha n₂‖ ≤ B := by
    simpa only [mul_one] using mul_le_mul hs hn₂ (norm_nonneg _) hB
  simp only [squareWeight, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  simpa only [mul_one, pow_two] using mul_le_mul
    (mul_le_mul hl hh (by positivity) hB) (hpsi _) (abs_nonneg _) (by positivity)

private theorem square_restore_gate_dvd {a : MediumAtom} {ell s n m : ℕ}
    (h : squarePrimitiveProgression a ell s n m) :
    (s : ℤ) ∣ (((n * m : ℕ) : ℤ) - a.residue) := by
  have hd : (s : ℤ) ∣ ((ell * s : ℕ) : ℤ) := by
    exact_mod_cast dvd_mul_left s ell
  exact hd.trans (by simpa only [Nat.cast_mul, mul_comm (m : ℤ)] using h.2.symm.dvd)

private theorem square_restore_summand_norm_le (a : MediumAtom)
    (q d r s n₁ n₂ m : ℕ) (psi : ℝ → ℝ) {T HLambda : ℝ}
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hT : 0 < T) (hHLambda : 0 ≤ HLambda) (hpsi : ∀ t, |psi t| ≤ 1)
    (hq : q ∈ primitiveSmoothMajorantCarrier a)
    (hn₁ : n₁ ∈ a.alphaCarrier) (hn₂ : n₂ ∈ a.alphaCarrier)
    (hLambdar : ‖actualDispersionLambda a d r‖ ≤ HLambda)
    (hLambdas : ‖actualDispersionLambda a d s‖ ≤ HLambda) :
    ‖squareWeight a q d r s n₁ n₂ psi *
      (@ite ℂ
        (squarePrimitivePair a (q * d) r s n₁ n₂ m ∧ squareCleanMask T (q * d) r s n₁ n₂ ∧
          (((n₁ * m : ℕ) : ℤ) = a.residue ∨ ((n₂ * m : ℕ) : ℤ) = a.residue))
        (Classical.propDecidable _) (psi ((m : ℝ) / a.V) : ℂ) 0)‖ ≤
      HLambda^2 * ((if squareRestorationLeftGate a (q * d) r s n₁ n₂ m then (1 : ℝ) else 0) +
        (if squareRestorationLeftGate a (q * d) s r n₂ n₁ m then (1 : ℝ) else 0)) := by
  have hRHS : 0 ≤ HLambda^2 *
      ((if squareRestorationLeftGate a (q * d) r s n₁ n₂ m then (1 : ℝ) else 0) +
        (if squareRestorationLeftGate a (q * d) s r n₂ n₁ m then (1 : ℝ) else 0)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (square_restore_indicator_nonneg _) (square_restore_indicator_nonneg _))
  by_cases hr : actualDispersionLambda a d r = 0
  · simpa only [squareWeight, hr, mul_zero, zero_mul, norm_zero] using hRHS
  have hqres : q.Coprime a.residue.natAbs := (mem_filter.mp hq).2
  have hdr : (d * r).Coprime a.residue.natAbs :=
    mediumAdmissible_literalLambda_coprime hAdm _ _ _ _ d r hr
  have hres : (q * d).Coprime a.residue.natAbs :=
    hqres.mul_left (hdr.of_dvd_left (dvd_mul_right d r))
  by_cases hG : squarePrimitivePair a (q * d) r s n₁ n₂ m ∧ squareCleanMask T (q * d) r s n₁ n₂ ∧
      (((n₁ * m : ℕ) : ℤ) = a.residue ∨ ((n₂ * m : ℕ) : ℤ) = a.residue)
  · rw [if_pos hG]
    have hclass := ((squarePrimitivePair_clean_iff_crt hres).mp ⟨hG.1, hG.2.1⟩).1.2.2.2
    have hsep : n₁ ≠ n₂ := by
      intro he
      exact hG.2.1.2.2 (by simpa only [nearBad, he, sub_self, abs_zero] using hT)
    have halpha : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hh, _⟩ := hAdm
      exact hh
    refine (square_restore_weight_norm_le a q d r s n₁ n₂ m psi hHLambda hpsi hLambdar hLambdas
      (halpha _ hn₁) (halpha _ hn₂)).trans ?_
    rcases hG.2.2 with he | he
    · have hleft : squareRestorationLeftGate a (q * d) r s n₁ n₂ m :=
        ⟨hclass, hsep, he, square_restore_gate_dvd hG.1.2⟩
      rw [if_pos hleft]
      have hle : (1 : ℝ) ≤ 1 +
          (if squareRestorationLeftGate a (q * d) s r n₂ n₁ m then (1 : ℝ) else 0) :=
        le_add_of_nonneg_right (square_restore_indicator_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (sq_nonneg HLambda)
    · have hright : squareRestorationLeftGate a (q * d) s r n₂ n₁ m :=
        ⟨hclass.symm, hsep.symm, he, square_restore_gate_dvd hG.1.1⟩
      rw [if_pos hright]
      have hle : (1 : ℝ) ≤
          (if squareRestorationLeftGate a (q * d) r s n₁ n₂ m then (1 : ℝ) else 0) + 1 :=
        le_add_of_nonneg_left (square_restore_indicator_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (sq_nonneg HLambda)
  · simpa only [if_neg hG, mul_zero, norm_zero] using hRHS

private theorem square_restore_count_swap (a : MediumAtom) (ell k : ℕ) :
    (∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
      ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier,
        ∑ m ∈ smoothMajorantCarrier a.V,
          if squareRestorationLeftGate a ell s r n₂ n₁ m then (1 : ℝ) else 0) =
    (∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
      ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier,
        ∑ m ∈ smoothMajorantCarrier a.V,
          if squareRestorationLeftGate a ell r s n₁ n₂ m then (1 : ℝ) else 0) := by
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  exact sum_comm

/-- Finite payment of the single-equality restoration on the actual
carriers, with explicit bounds for the two Lambda coefficients and the
divisors of the other, nonzero, signed shift. -/
theorem actualDyadicSquareRestoration_norm_le (a : MediumAtom)
    (j k : ℕ) (psi : ℝ → ℝ) {T HLambda H : ℝ}
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hT : 0 < T) (hres : a.residue ≠ 0) (hpsi : ∀ t, |psi t| ≤ 1)
    (hHLambda : 0 ≤ HLambda) (hH : 0 ≤ H)
    (hLambda : ∀ d ∈ dyadicCarrier j, ∀ r ∈ dyadicCarrier k, ‖actualDispersionLambda a d r‖ ≤ HLambda)
    (hshift : ∀ n ∈ a.alphaCarrier, ∀ m ∈ smoothMajorantCarrier a.V,
      (((n * m : ℕ) : ℤ) - a.residue) ≠ 0 →
        ((((n * m : ℕ) : ℤ) - a.residue).natAbs.divisors.card : ℝ) ≤ H) :
    ‖actualDyadicSquareRestoration a j k psi T‖ ≤
      5 * (4 * a.U + a.Q1 * (2 : ℝ)^j) * (2 : ℝ)^k * HLambda^2 *
        (a.residue.natAbs.divisors.card : ℝ) * H := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let R := dyadicCarrier k
  let Y := a.Q1 * (2 : ℝ)^j
  let tau := (a.residue.natAbs.divisors.card : ℝ)
  let leftCount (ell : ℕ) : ℝ :=
    ∑ r ∈ R, ∑ s ∈ R, ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier,
      ∑ m ∈ smoothMajorantCarrier a.V,
        if squareRestorationLeftGate a ell r s n₁ n₂ m then (1 : ℝ) else 0
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hC (q d : ℕ) (hq : q ∈ Q) (hd : d ∈ D) :
      leftCount (q * d) ≤ (R.card : ℝ) * tau * (4 * a.U / Y + 1) * H := by
    have hq' := (mem_filter.mp hq).1
    have hell : 0 < q * d :=
      Nat.mul_pos (smoothMajorantCarrier_pos hQ hq') (dyadicCarrier_pos hd)
    have hgeom : Y / 2 ≤ ((q * d : ℕ) : ℝ) :=
      (smoothMajorant_dyadic_product_bounds hQ hq' hd).1
    have hfrac : 2 * a.U / ((q * d : ℕ) : ℝ) ≤ 4 * a.U / Y := by
      calc
        _ ≤ 2 * a.U / (Y / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hgeom
        _ = _ := by field_simp [hY.ne']; ring
    exact (squareRestorationLeft_count_le a (q * d) k hU hV hell hres hH hshift).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hfrac (le_refl (1 : ℝ))) (by positivity)) hH)
  have hQcard : (Q.card : ℝ) ≤ 5 * a.Q1 / 2 := by
    have hsub : Q ⊆ Icc 1 (Nat.floor (5 * a.Q1 / 2)) := by
      intro q hq
      have hq' := (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨smoothMajorantCarrier_pos hQ hq',
        Nat.le_floor (smoothMajorantCarrier_bounds hQ hq').2⟩
    calc
      _ ≤ ((Icc 1 (Nat.floor (5 * a.Q1 / 2))).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ _ := by simp only [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  unfold actualDyadicSquareRestoration actualDyadicSquareSum
  simp only [mul_sum]
  calc
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R, ∑ n₁ ∈ a.alphaCarrier,
        ∑ n₂ ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
          HLambda^2 * ((if squareRestorationLeftGate a (q * d) r s n₁ n₂ m then (1 : ℝ) else 0) +
            (if squareRestorationLeftGate a (q * d) s r n₂ n₁ m then (1 : ℝ) else 0)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ hn₂ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
      exact square_restore_summand_norm_le a q d r s n₁ n₂ m psi hAdm hT hHLambda hpsi
        hq hn₁ hn₂ (hLambda d hd r hr) (hLambda d hd s hs)
    _ ≤ ∑ _q ∈ Q, ∑ _d ∈ D, 2 * HLambda^2 * (R.card : ℝ) * tau * (4 * a.U / Y + 1) * H := by
      refine sum_le_sum fun q hq => sum_le_sum fun d hd => ?_
      calc
        _ = HLambda^2 * (leftCount (q * d) + leftCount (q * d)) := by
          simp only [← mul_sum, sum_add_distrib, leftCount, R, square_restore_count_swap]
        _ ≤ HLambda^2 * ((R.card : ℝ) * tau * (4 * a.U / Y + 1) * H +
            (R.card : ℝ) * tau * (4 * a.U / Y + 1) * H) :=
          mul_le_mul_of_nonneg_left (add_le_add (hC q d hq hd) (hC q d hq hd)) (sq_nonneg _)
        _ = _ := by ring
    _ = (Q.card : ℝ) * ((2 : ℝ)^j * (2 * HLambda^2 * (2 : ℝ)^k * tau * (4 * a.U / Y + 1) * H)) := by
      simp only [sum_const, nsmul_eq_mul, D, R, dyadicCarrier_card_eq, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (5 * a.Q1 / 2) * ((2 : ℝ)^j * (2 * HLambda^2 * (2 : ℝ)^k * tau * (4 * a.U / Y + 1) * H)) :=
      mul_le_mul_of_nonneg_right hQcard (by positivity)
    _ = _ := by
      field_simp [hY.ne']
      dsimp only [Y, tau]
      ring

private theorem square_restore_lambda_subpower (a : MediumAtom) (d r : ℕ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hsigma : 0 ≤ sigma)
    (hAdm : MediumAdmissible B sigma kappa c0 a) (hx : 1 ≤ a.scale)
    (hd : 0 < d) (hr : 0 < r)
    {C delta : ℝ} (hC : 0 < C) (hdelta : 0 < delta)
    (hdiv : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^delta) :
    ‖actualDispersionLambda a d r‖ ≤ (C * (4 : ℝ)^delta) * a.scale^delta := by
  by_cases hzero : actualDispersionLambda a d r = 0
  · rw [hzero, norm_zero]
    positivity
  have hQ₂ : 1 ≤ a.Q2 := hAdm.2.2.2.1
  have hQ₃ : 1 ≤ a.Q3 := hAdm.2.2.2.2.1
  have ⟨hcoeff, hcoeff'⟩ : (∀ q ∈ factorCarrier a.Q2, ‖a.gamma2 q‖ ≤ 1) ∧
      (∀ q ∈ factorCarrier a.Q3, ‖a.gamma3 q‖ ≤ 1) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hg₂, hg₃⟩ := hAdm
    exact ⟨fun q hq => (hg₂ q hq).1, fun q hq => (hg₃ q hq).1⟩
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  obtain ⟨p, hp, w, hw, _, _, _, _, h₂, h₃⟩ :=
    literalLambda_nonzero_factors a _ _ _ _ d r hzero
  have hprod : (w.1 * p.1) * (w.2 * p.2) = d * r := by
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, ← (Nat.mem_divisorsAntidiagonal.mp hw).1]
    ac_rfl
  have h₂le := (e1FactorCarrier_bounds (zero_le_one.trans hQ₂) h₂).2
  have h₃le := (e1FactorCarrier_bounds (zero_le_one.trans hQ₃) h₃).2
  have hQR : a.Q2 * a.Q3 ≤ a.scale := (medium_e1_factorLengths_le_scale hsigma hx hAdm).2
  have hdr : ((d * r : ℕ) : ℝ) ≤ 4 * a.scale := by
    calc
      _ = ((w.1 * p.1 : ℕ) : ℝ) * ((w.2 * p.2 : ℕ) : ℝ) := by exact_mod_cast hprod.symm
      _ ≤ (2 * a.Q2) * (2 * a.Q3) := mul_le_mul h₂le h₃le (by positivity) (by positivity)
      _ = 4 * (a.Q2 * a.Q3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQR (by norm_num)
  have hsharp : ‖actualDispersionLambda a d r‖ ≤ ((d * r).divisors.card : ℝ) :=
    literalLambda_norm_le_tau_product a z _ _ _ _ d r hQ₂ hQ₃
      (fun _ hn => actualSmoothSupport_isSmooth z y a.Q2 hn)
      (fun _ hn => actualSmoothSupport_isSmooth z y a.Q3 hn)
      (fun _ hn => actualRoughSupport_isRough z a.Q2 hn)
      (fun _ hn => actualRoughSupport_isRough z a.Q3 hn) hcoeff hcoeff'
  calc
    _ ≤ ((d * r).divisors.card : ℝ) := hsharp
    _ ≤ C * ((d * r : ℕ) : ℝ)^delta := hdiv _ (Nat.mul_pos hd hr)
    _ ≤ C * (4 * a.scale)^delta :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdr hdelta.le) hC.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ a.scale)]; ring

private theorem square_restore_shift_abs_le (a : MediumAtom) (n m : ℕ)
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V)
    (hn : n ∈ a.alphaCarrier) (hm : m ∈ smoothMajorantCarrier a.V)
    {K : ℝ} (hK : 1 ≤ K) (hx : 1 ≤ a.scale)
    (hres : (a.residue.natAbs : ℝ) ≤ a.scale^K) :
    ((((n * m : ℕ) : ℤ) - a.residue).natAbs : ℝ) ≤ 6 * a.scale^K := by
  have hn' : n ∈ factorCarrier a.U := (mem_filter.mp hn).1
  have huid : (n : ℝ) ≤ 2 * a.U :=
    (Nat.cast_le.mpr (mem_Icc.mp hn').2).trans (Nat.floor_le (by positivity))
  have hvid := (smoothMajorantCarrier_bounds hV hm).2
  have hprod : (n : ℝ) * m ≤ 5 * a.scale := by
    calc
      _ ≤ (2 * a.U) * (5 * a.V / 2) :=
        mul_le_mul huid hvid (Nat.cast_nonneg m) (by positivity)
      _ = _ := by unfold MediumAtom.scale; ring
  have hxK : a.scale ≤ a.scale^K := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hK
  have htri := abs_sub_le ((n : ℝ) * m) 0 (a.residue : ℝ)
  simp only [sub_zero, zero_sub, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * m)] at htri
  have ha : |(a.residue : ℝ)| ≤ a.scale^K := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hres
  calc
    _ = |(n : ℝ) * m - (a.residue : ℝ)| := by
      simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    _ ≤ (n : ℝ) * m + |(a.residue : ℝ)| := htri
    _ ≤ 6 * a.scale^K := by linarith only [hprod, ha, hxK]

/-- The original clean S3' equality restoration costs O(U R x^ε) on
the fixed Gevrey cutoff. Positive separation is the manuscript clean
gate; the constant and threshold are uniform in that separation. -/
theorem actualDyadicSquareRestoration_fixedCutoff_subpower (B : ℕ) (sigma kappa : ℝ)
    (hsigma : 0 < sigma) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
      ∀ (c0 : ℝ) (a : MediumAtom), 0 < c0 →
        MediumAdmissible B sigma kappa c0 a → x₀ ≤ a.scale →
        ∀ (j k : ℕ) (T : ℝ), 0 < T →
          ‖actualDyadicSquareRestoration a j k GevreyCutoff.cutoff T‖ ≤
            C * a.U * (2 : ℝ)^k * a.scale^epsilon := by
  let K := max 1 (1 + kappa)
  have hK : 1 ≤ K := le_max_left _ _
  have hden : 0 < 2 + 2 * K := by linarith
  let delta := epsilon / (2 + 2 * K)
  have hdelta : 0 < delta := div_pos hepsilon hden
  obtain ⟨Cτ, hCτ, hτ'⟩ := divisor_pow_subpower 1 hdelta
  have hτ (n : ℕ) (hn : 0 < n) : (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ)^delta := by
    simpa only [pow_one] using hτ' n hn
  let CLambda := Cτ * (4 : ℝ)^delta
  let Cs := Cτ * (6 : ℝ)^delta
  have hCLambda : 0 < CLambda := by dsimp only [CLambda]; positivity
  have hCs : 0 < Cs := by dsimp only [Cs]; positivity
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (eventually_e1SplitScale_reserve hsigma)
  refine ⟨25 * CLambda^2 * Cτ * Cs, by positivity, max x₀ 2,
    by linarith [le_max_right x₀ (2 : ℝ)], ?_⟩
  intro c0 a hc0 hAdm hx j k T hT
  let x := a.scale
  let z := x ^ (1 / (Real.log (Real.log x))^3)
  let y := x ^ (1 / Real.log (Real.log x))
  let Y := a.Q1 * (2 : ℝ)^j
  let HLambda := CLambda * x^delta
  let H := Cs * x^(K * delta)
  have hx1 : 1 ≤ x := by linarith [le_max_right x₀ (2 : ℝ)]
  have hxpos := zero_lt_one.trans_le hx1
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ2 : 1 ≤ a.Q2 := hAdm.2.2.2.1
  have hQ3 : 1 ≤ a.Q3 := hAdm.2.2.2.2.1
  have hresnz := mediumAdmissible_residue_ne_zero a hAdm hc0
  have hres : (a.residue.natAbs : ℝ) ≤ x^K := by
    obtain ⟨_, _, _, _, _, _, _, hres', _⟩ := hAdm
    exact hres'.trans (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right 1 (1 + kappa)))
  have hresτ : (a.residue.natAbs.divisors.card : ℝ) ≤ Cτ * x^(K * delta) := by
    calc
      _ ≤ Cτ * (a.residue.natAbs : ℝ)^delta :=
        hτ _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hresnz))
      _ ≤ Cτ * (x^K)^delta :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hres hdelta.le) hCτ.le
      _ = _ := by rw [← Real.rpow_mul hxpos.le]
  have hshift (n : ℕ) (hn : n ∈ a.alphaCarrier) (m : ℕ)
      (hm : m ∈ smoothMajorantCarrier a.V)
      (hne : (((n * m : ℕ) : ℤ) - a.residue) ≠ 0) :
      ((((n * m : ℕ) : ℤ) - a.residue).natAbs.divisors.card : ℝ) ≤ H := by
    let w := (((n * m : ℕ) : ℤ) - a.residue).natAbs
    have hw : 0 < w := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
    change (w.divisors.card : ℝ) ≤ H
    calc
      _ ≤ Cτ * (w : ℝ)^delta := hτ w hw
      _ ≤ Cτ * (6 * x^K)^delta := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (square_restore_shift_abs_le a n m hU hV hn hm hK hx1 hres)
          hdelta.le) hCτ.le
      _ = _ := by
        dsimp only [H, Cs]
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hxpos.le _), ← Real.rpow_mul hxpos.le, mul_assoc]
  have hpsi (t : ℝ) : |GevreyCutoff.cutoff t| ≤ 1 := by
    have ht := GevreyCutoff.cutoff_mem_Icc t
    simpa only [abs_of_nonneg ht.1] using ht.2
  by_cases hocc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0
  · have hD : (2 : ℝ)^j ≤ y^2 := (actualBlock_scale_bounds a z y j k hQ2 hQ3 hocc).1
    have hDy : y^2 ≤ x^(sigma / 2) := (hx₀ x ((le_max_left _ _).trans hx)).1
    have hQ : a.Q1 < a.U * x^(-sigma) := by
      obtain ⟨_, _, _, _, _, _, _, _, hQ', _⟩ := hAdm
      exact hQ'
    have hY : Y ≤ a.U := by
      dsimp only [Y]
      calc
        _ ≤ (a.U * x^(-sigma)) * x^(sigma / 2) :=
          mul_le_mul hQ.le (hD.trans hDy) (by positivity) (by positivity)
        _ = a.U * x^(-sigma / 2) := by
          rw [mul_assoc, ← Real.rpow_add hxpos]
          congr 2
          ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))
    have hHLambda : 0 ≤ HLambda := by dsimp only [HLambda]; positivity
    have hH : 0 ≤ H := by dsimp only [H]; positivity
    have hraw := actualDyadicSquareRestoration_norm_le a j k GevreyCutoff.cutoff
      (T := T) (HLambda := HLambda) (H := H) hAdm hT hresnz hpsi hHLambda hH
      (fun d hd r hr => square_restore_lambda_subpower a d r hsigma.le hAdm hx1
        (dyadicCarrier_pos hd) (dyadicCarrier_pos hr) hCτ hdelta hτ) hshift
    refine hraw.trans ?_
    calc
      _ ≤ 25 * a.U * (2 : ℝ)^k * HLambda^2 * (Cτ * x^(K * delta)) * H := by
        have hfront : 5 * (4 * a.U + Y) ≤ 25 * a.U := by linarith
        change 5 * (4 * a.U + Y) * _ * _ * _ * _ ≤ _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfront (by positivity)) (sq_nonneg HLambda))
            hresτ (Nat.cast_nonneg _) (by positivity)) hH
      _ = _ := by
        have hpexp : delta + delta + K * delta + K * delta = epsilon := by
          dsimp only [delta]
          field_simp [hden.ne']
          ring
        have hpow : (x^delta)^2 * x^(K * delta) * x^(K * delta) = x^epsilon := by
          rw [pow_two, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
            ← Real.rpow_add hxpos, hpexp]
        calc
          _ = (25 * CLambda^2 * Cτ * Cs) * a.U * (2 : ℝ)^k *
              ((x^delta)^2 * x^(K * delta) * x^(K * delta)) := by
            dsimp only [HLambda, H]
            ring
          _ = _ := by rw [hpow]
  · have hzero (d : ℕ) (hd : d ∈ dyadicCarrier j) (r : ℕ) (hr : r ∈ dyadicCarrier k) :
        actualDispersionLambda a d r = 0 :=
      not_not.mp (fun h => hocc ⟨d, hd, r, hr, h⟩)
    have he : actualDyadicSquareRestoration a j k GevreyCutoff.cutoff T = 0 := by
      unfold actualDyadicSquareRestoration actualDyadicSquareSum
      refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr => ?_
      simp only [squareWeight, hzero d hd r hr, mul_zero, zero_mul, sum_const_zero]
    rw [he, norm_zero]
    positivity

end
end ImbalancedChen.Part3.M001
