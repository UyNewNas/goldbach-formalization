import ImbalancedChen.P2OriginalLowerWRoundedMonomials
import ImbalancedChen.P5OriginalStartsCommonBetaCount

/-!
The original W packet works at A=U*x^(-zeta). Restoring U and attaching
the actual common beta level costs precisely the powers below. The full
rough packet at zeta supplies the strict medium-size conditions on the
same endpoints, while keeping the actual target factor N^(7/32).
-/

namespace ImbalancedChen.P2OriginalLowerWMediumGeometry

noncomputable section

open P2OriginalLowerWRoundedMonomials (LocalFactorBounds)
open P5OriginalStartsCommonBetaCount (ordinaryNu rootLevel commonBetaLevel)
open Part3.ActualCompactInitialSupport (physical_power_eq_local)

/-- Restoring the original medium length and attaching the actual beta
level uses the three exact logarithmic charges. These bounds concern the
fixed endpoints of the unchanged W packet. -/
theorem W_beta_medium_exact_charges {N : ℕ} (hN : 1 < (N : ℝ))
    {x epsilon zeta A a b c : ℝ} (hx : 1 < x)
    (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpacket : LocalFactorBounds (N : ℝ) x zeta A a b c) :
    let E := (Real.log (N : ℝ) / Real.log x) * (ordinaryNu * epsilon)
    let U := A * x ^ zeta
    let Q3 := commonBetaLevel epsilon N * c
    U ^ 2 * b * Q3 ^ 2 ≤ x ^ (1 - 2 * zeta + 2 * E) ∧
      (N : ℝ) ^ (7 / 32 : ℝ) * U * a * b ^ 5 * Q3 ^ 2 ≤ x ^ (2 - 3 * zeta + 2 * E) ∧
      U ^ (1 + 2 * (7 / 32 : ℝ)) * a * b ^ (5 - 2 * (7 / 32 : ℝ)) *
        Q3 ^ (2 + 2 * (7 / 32 : ℝ)) ≤ x ^ (2 - 55 * zeta / 16 + 39 * E / 16) := by
  let E := (Real.log (N : ℝ) / Real.log x) * (ordinaryNu * epsilon)
  let U := A * x ^ zeta
  let L := commonBetaLevel epsilon N
  let Q3 := L * c
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hL : L = x ^ E := by
    unfold L commonBetaLevel rootLevel E
    rw [← Real.rpow_mul hNpos.le, physical_power_eq_local hNpos hx]
  have hLpos : 0 < L := hL.symm ▸ Real.rpow_pos_of_pos hxpos _
  have hUpos : 0 < U := mul_pos hA (Real.rpow_pos_of_pos hxpos _)
  have hQpos : 0 < Q3 := mul_pos hLpos hc
  have hUlog : Real.log U = Real.log A + zeta * Real.log x := by
    unfold U
    rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hxpos zeta).ne', Real.log_rpow hxpos]
  have hQlog : Real.log Q3 = E * Real.log x + Real.log c := by
    unfold Q3
    rw [Real.log_mul hLpos.ne' hc.ne', hL, Real.log_rpow hxpos]
  have hl₁ := (Real.le_rpow_iff_log_le (show 0 < A ^ 2 * b * c ^ 2 by positivity) hxpos).mp hpacket.1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hb.ne'] at hl₁
  simp only [Real.log_pow, Nat.cast_ofNat] at hl₁
  have hl₂ := (Real.le_rpow_iff_log_le (show 0 < (N : ℝ) ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2
    by positivity) hxpos).mp hpacket.2.1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) ha.ne', Real.log_mul (by positivity) hA.ne', Real.log_rpow hNpos] at hl₂
  simp only [Real.log_pow, Nat.cast_ofNat] at hl₂
  have hl₃ := (Real.le_rpow_iff_log_le (show 0 <
    (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 by positivity) hxpos).mp hpacket.2.2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) ha.ne', Real.log_mul (by positivity) hA.ne',
    Real.log_rpow (div_pos (mul_pos hA hc) hb),
    Real.log_div (mul_ne_zero hA.ne' hc.ne') hb.ne', Real.log_mul hA.ne' hc.ne'] at hl₃
  simp only [Real.log_pow, Nat.cast_ofNat] at hl₃
  change U ^ 2 * b * Q3 ^ 2 ≤ _ ∧
    (N : ℝ) ^ (7 / 32 : ℝ) * U * a * b ^ 5 * Q3 ^ 2 ≤ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · apply Real.le_rpow_of_log_le hxpos
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hb.ne']
    simp only [Real.log_pow, Nat.cast_ofNat, hUlog, hQlog]
    nlinarith only [hl₁]
  · apply Real.le_rpow_of_log_le hxpos
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) ha.ne', Real.log_mul (by positivity) hUpos.ne', Real.log_rpow hNpos]
    simp only [Real.log_pow, Nat.cast_ofNat, hUlog, hQlog]
    nlinarith only [hl₂]
  · change U ^ (1 + 2 * (7 / 32 : ℝ)) * a * b ^ (5 - 2 * (7 / 32 : ℝ)) *
      Q3 ^ (2 + 2 * (7 / 32 : ℝ)) ≤ _
    apply Real.le_rpow_of_log_le hxpos
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) ha.ne', Real.log_rpow hUpos, Real.log_rpow hb, Real.log_rpow hQpos,
      hUlog, hQlog]
    nlinarith only [hl₃]

/-- The four original strict `MediumAdmissible` size inequalities for
the W endpoints follow from the manuscript's saving parameter and the
stated common-beta exponent budget. -/
theorem W_beta_medium_strict_sizes {N : ℕ} (hN : 1 < (N : ℝ))
    {x epsilon zeta sigma A a b c : ℝ} (hx : 1 < x)
    (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (haA : a ≤ A)
    (hsigma : 0 < sigma) (hreserve : 15 * sigma < (7 / 16 : ℝ) * zeta)
    (hbeta : (Real.log (N : ℝ) / Real.log x) * (ordinaryNu * epsilon) ≤ zeta / 2)
    (hpacket : LocalFactorBounds (N : ℝ) x zeta A a b c) :
    let U := A * x ^ zeta
    let Q3 := commonBetaLevel epsilon N * c
    a < U * x ^ (-sigma) ∧ U ^ 2 * b * Q3 ^ 2 < x ^ (1 - 8 * sigma) ∧
      (N : ℝ) ^ (7 / 32 : ℝ) * U * a * b ^ 5 * Q3 ^ 2 < x ^ (2 - 15 * sigma) ∧
      U ^ (1 + 2 * (7 / 32 : ℝ)) * a * b ^ (5 - 2 * (7 / 32 : ℝ)) *
        Q3 ^ (2 + 2 * (7 / 32 : ℝ)) < x ^ (2 - 15 * sigma) := by
  let E := (Real.log (N : ℝ) / Real.log x) * (ordinaryNu * epsilon)
  have hE : E ≤ zeta / 2 := hbeta
  have hxpos := zero_lt_one.trans hx
  obtain ⟨h₁, h₂, h₃⟩ := W_beta_medium_exact_charges hN hx hA ha hb hc hpacket
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff : 0 < zeta - sigma := by linarith
    calc
      a ≤ A := haA
      _ < A * x ^ (zeta - sigma) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.one_lt_rpow hx hdiff) hA
      _ = A * x ^ zeta * x ^ (-sigma) := by
        rw [mul_assoc, ← Real.rpow_add hxpos]
        rfl
  · exact h₁.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx (by change 1 - 2 * zeta + 2 * E < _; linarith))
  · exact h₂.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx (by change 2 - 3 * zeta + 2 * E < _; linarith))
  · exact h₃.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx (by change 2 - 55 * zeta / 16 + 39 * E / 16 < _; linarith))

end

end ImbalancedChen.P2OriginalLowerWMediumGeometry
