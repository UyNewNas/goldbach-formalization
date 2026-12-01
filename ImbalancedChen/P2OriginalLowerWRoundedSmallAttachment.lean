import ImbalancedChen.P2OriginalLowerWRoundedMonomials
import ImbalancedChen.P5OriginalStartsCommonBetaCount

/-!
The active small factor of the existing rounded lower coefficient keeps
its original sign-sensitive beta weight and attaches to the third frozen
W group. The original common beta level pays its size at the complete
local scale. The three bounds retain the original target power.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedSmallAttachment

noncomputable section

open scoped Classical
open P2LowerFiniteCellRounding (coefficient «universe» universe_squarefree universe_rough)
open P2LowerFiniteCellBetaCompiler (rho rho_at_product)
open P5OriginalStartsCommonBetaCount (ordinaryNu rootLevel commonCap commonPresieve commonBetaLevel)
open P2OriginalLowerWRoundedMonomials (LocalFactorBounds)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open Part3.ActualWThreeCapacityRun (wp)
open Part3.ActualCompactInitialSupport (physical_power_eq_local)

/-- An active actual rounded coefficient uses the full Möbius sign,
and the selected literal beta weight places its small factor below L. -/
theorem active_rounded_rho_small_and_sign (retain : List ℕ → Bool) (N cap : ℕ)
    (w z tau L : ℝ) {small d : ℕ} (hs : small ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ «universe» N cap w z) (hactive : rho retain N cap w z tau L (small * d) ≠ 0) :
    (small : ℝ) < L ∧ rho retain N cap w z tau L (small * d) =
      (ArithmeticFunction.moebius (small * d) : ℝ) := by
  let rough := coefficient retain N cap w z tau d
  let beta := if 0 ≤ rough then actualSmallRosserMinus N cap w L small
    else actualSmallRosserPlus N cap w L small
  have hvalue : rho retain N cap w z tau L (small * d) = rough * beta :=
    rho_at_product retain N cap w z tau L hs hd
  rw [hvalue] at hactive
  obtain ⟨hr, hb⟩ := mul_ne_zero_iff.mp hactive
  have hrough : rough = (ArithmeticFunction.moebius d : ℝ) := by
    dsimp only [rough] at hr ⊢
    unfold coefficient at hr ⊢
    rw [if_pos hd] at hr ⊢
    split_ifs at hr ⊢ <;> simp_all
  have hsf := actualSmallRosserSupport_squarefree N cap w hs
  have hcard : ArithmeticFunction.cardFactors small = small.primeFactors.card := by
    change small.primeFactorsList.length = small.primeFactors.card
    rw [← Nat.toFinset_factors]
    exact (List.toFinset_card_of_nodup hsf.nodup_primeFactorsList).symm
  have hsign : (ArithmeticFunction.moebius small : ℝ) = (-1 : ℝ) ^ small.primeFactors.card := by
    have hi : ArithmeticFunction.moebius small = (-1 : ℤ) ^ small.primeFactors.card := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, hcard]
    exact_mod_cast hi
  have hbeta : (small : ℝ) < L ∧ beta = (ArithmeticFunction.moebius small : ℝ) := by
    by_cases hnonneg : 0 ≤ rough
    · have hb' : actualSmallRosserMinus N cap w L small ≠ 0 := by
        simpa only [beta, if_pos hnonneg] using hb
      refine ⟨(actualSmallRosserMinus_active hb').2.1, ?_⟩
      have ha := MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.lowerWeight_active hb'
      simp only [beta, if_pos hnonneg, hsign]
      change MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.lowerWeight
        (actualSmallPrimeProduct N cap w) L small = _
      rw [MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.lowerWeight_apply, if_pos ha]
    · have hb' : actualSmallRosserPlus N cap w L small ≠ 0 := by
        simpa only [beta, if_neg hnonneg] using hb
      refine ⟨(actualSmallRosserPlus_active hb').2.1, ?_⟩
      have ha := MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.upperWeight_active hb'
      simp only [beta, if_neg hnonneg, hsign]
      change MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.upperWeight
        (actualSmallPrimeProduct N cap w) L small = _
      rw [MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.upperWeight_apply, if_pos ha]
  have hcop := smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
    (actualSmallRosserSupport_smallPrimeSupportedAt N cap w hs) (universe_rough N cap w z hd)
  have hmu : (ArithmeticFunction.moebius (small * d) : ℝ) =
      (ArithmeticFunction.moebius small : ℝ) * (ArithmeticFunction.moebius d : ℝ) := by
    simpa only [Int.cast_mul] using congrArg (fun n : ℤ => (n : ℝ))
      (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop)
  refine ⟨hbeta.1, ?_⟩
  rw [hvalue, hrough, hbeta.2, hmu, mul_comm]

private theorem attach_at_third {N x zeta A a b c small : ℝ}
    (hN : 0 < N) (hx : 1 < x) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsmall : 0 < small) (hsize : small ≤ x ^ zeta)
    (hmono : LocalFactorBounds N x zeta A a b c) :
    LocalFactorBounds N x (zeta / 2) A a b (small * c) := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hsquare : small ^ 2 ≤ x ^ (2 * zeta) := by
    calc
      _ ≤ (x ^ zeta) ^ 2 := pow_le_pow_left₀ hsmall.le hsize 2
      _ = _ := by
        rw [← Real.rpow_mul_natCast hxpos.le]
        congr 1
        norm_num [mul_comm]
  have hpow : small ^ (39 / 16 : ℝ) ≤ x ^ ((39 / 16 : ℝ) * zeta) := by
    calc
      _ ≤ (x ^ zeta) ^ (39 / 16 : ℝ) := Real.rpow_le_rpow hsmall.le hsize (by norm_num)
      _ = _ := by
        rw [← Real.rpow_mul hxpos.le]
        congr 1
        ring
  have hpowSplit : small ^ (7 / 16 : ℝ) * small ^ 2 = small ^ (39 / 16 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hsmall]
    congr 1
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · calc
      A ^ 2 * b * (small * c) ^ 2 = small ^ 2 * (A ^ 2 * b * c ^ 2) := by ring
      _ ≤ x ^ (2 * zeta) * x ^ (1 - 4 * zeta) :=
        mul_le_mul hsquare hmono.1 (by positivity) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 - 4 * (zeta / 2)) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
  · calc
      N ^ (7 / 32 : ℝ) * A * a * b ^ 5 * (small * c) ^ 2 =
          small ^ 2 * (N ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2) := by ring
      _ ≤ x ^ (2 * zeta) * x ^ (2 - 4 * zeta) :=
        mul_le_mul hsquare hmono.2.1 (by positivity) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (2 - 4 * (zeta / 2)) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
  · calc
      (A * (small * c) / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * (small * c) ^ 2 =
          (small ^ (7 / 16 : ℝ) * small ^ 2) *
            ((A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2) := by
        rw [show A * (small * c) / b = small * (A * c / b) by ring,
          Real.mul_rpow hsmall.le (by positivity)]
        ring
      _ = small ^ (39 / 16 : ℝ) * ((A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2) := by rw [hpowSplit]
      _ ≤ x ^ ((39 / 16 : ℝ) * zeta) * x ^ (2 - 39 * zeta / 8) :=
        mul_le_mul hpow hmono.2.2 (by positivity) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (2 - 39 * (zeta / 2) / 8) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring

/-- Attach the actual active small factor to group three of the fixed
rounded W packet. The endpoint packet uses the original common beta
level, and the displayed natural factors multiply to the exact physical
modulus tested by the same compiled coefficient. -/
theorem original_rounded_W_small_attached
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau x zeta A B C : ℝ) (hx : 1 < x) (hA : 1 ≤ A)
    (hbudget : (Real.log (N : ℝ) / Real.log x) * (ordinaryNu * epsilon) ≤ zeta)
    {small d : ℕ}
    (hs : small ∈ actualSmallRosserSupport N (commonCap N) (commonPresieve epsilon N))
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hactive : rho retain N (commonCap N) (commonPresieve epsilon N) z tau
      (commonBetaLevel epsilon N) (small * d) ≠ 0)
    (hpacket :
      let g := roundedWBins N tau A B C d
      let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
      LocalFactorBounds (N : ℝ) x zeta A (wp key g.left) (wp key g.middle) (wp key g.right) ∧
        ∃ left middle right,
          left ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left ∧
          middle ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle ∧
          right ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right ∧
          left.prod * middle.prod * right.prod = d ∧
          LocalFactorBounds (N : ℝ) x zeta A (left.prod : ℝ) (middle.prod : ℝ) (right.prod : ℝ)) :
    let g := roundedWBins N tau A B C d
    let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
    LocalFactorBounds (N : ℝ) x (zeta / 2) A (wp key g.left) (wp key g.middle)
      (commonBetaLevel epsilon N * wp key g.right) ∧
      rho retain N (commonCap N) (commonPresieve epsilon N) z tau
        (commonBetaLevel epsilon N) (small * d) = (ArithmeticFunction.moebius (small * d) : ℝ) ∧
      ∃ left middle right,
        left ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left ∧
        middle ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle ∧
        right ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right ∧
        left.prod * middle.prod * (small * right.prod) = small * d ∧
        LocalFactorBounds (N : ℝ) x (zeta / 2) A (left.prod : ℝ) (middle.prod : ℝ)
          ((small : ℝ) * right.prod) := by
  let g := roundedWBins N tau A B C d
  let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
  obtain ⟨hkeys, left, middle, right, hl, hm, hr, hprod, hmono⟩ := hpacket
  obtain ⟨hsmallLt, hsign⟩ := active_rounded_rho_small_and_sign retain N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) hs hd hactive
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN
  have hL : commonBetaLevel epsilon N ≤ x ^ zeta := by
    unfold commonBetaLevel rootLevel
    rw [← Real.rpow_mul hNpos.le, physical_power_eq_local hNpos hx]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hbudget
  have hsmallPos : (0 : ℝ) < small := by
    exact_mod_cast Nat.pos_of_ne_zero (actualSmallRosserSupport_squarefree N (commonCap N)
      (commonPresieve epsilon N) hs).ne_zero
  have hpos (word primes : List ℕ)
      (hbox : primes ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word) :
      (0 : ℝ) < primes.prod ∧ (primes.prod : ℝ) ≤ wp key word := by
    have hp := actualPrimeSlotBox_prime (actualPrimeFineLabelFinset N tau) word
      (fun _ _ q hq => (mem_actualPrimeFineLabelFinset.mp hq).1) primes hbox
    have hb := actualPrimeSlotBox_prod_le_upper (actualPrimeFineLabelFinset N tau)
      (actualPrimeFineLabelIntegerUpper N tau) word
      (fun _ _ _ hq => actualPrimeFineLabelFinset_le_integerUpper hq) primes hbox
    have hb' : (primes.prod : ℝ) ≤ ((word.map (actualPrimeFineLabelIntegerUpper N tau)).prod : ℝ) := by
      exact_mod_cast hb
    exact ⟨by exact_mod_cast List.prod_pos (fun p hp' => (hp p hp').pos),
      by simpa only [wp, ← actualNatList_cast_prod, List.map_map, Function.comp_def] using hb'⟩
  obtain ⟨hlpos, hlbound⟩ := hpos g.left left hl
  obtain ⟨hmpos, hmbound⟩ := hpos g.middle middle hm
  obtain ⟨hrpos, hrbound⟩ := hpos g.right right hr
  have hApos := zero_lt_one.trans_le hA
  refine ⟨attach_at_third hNpos hx hApos (hlpos.trans_le hlbound) (hmpos.trans_le hmbound)
    (hrpos.trans_le hrbound) (hsmallPos.trans hsmallLt) hL hkeys, hsign,
    left, middle, right, hl, hm, hr, ?_,
    attach_at_third hNpos hx hApos hlpos hmpos hrpos hsmallPos (hsmallLt.le.trans hL) hmono⟩
  calc
    _ = small * (left.prod * middle.prod * right.prod) := by ring
    _ = small * d := by rw [hprod]

end

end ImbalancedChen.P2OriginalLowerWRoundedSmallAttachment
