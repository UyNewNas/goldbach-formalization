import ImbalancedChen.P3BSharpTwoLongCompletion
import Batteries.Tactic.OpenPrivate

/-! SOURCE ONLY, uncompiled.
The actual reciprocal prefix after the common-denominator change in the
modulus second moment. Reuse the original sharp Fourier and Weil suppliers.
Keep the exact zero term, even for intervals longer than the modulus. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open private intervalResidues sharpCoeff sharpMode centeredSharp
  sharpCoeff_eq_sum intervalResidues_eq_centered_add divisorWeight
  sum_sharpCoeff_norm_mul_divisorWeight_le
  from ImbalancedChen.P3BSharpTwoLongCompletion
open private longResidueMass from ImbalancedChen.Part3TwoLongSmooth
open private norm_completeKloosterman_le_divisor_weight
  from ImbalancedChen.Part3CompletedReciprocalWeil

/-- Sharp reciprocal completion on the literal right-closed modulus prefix.
The zero frequency is retained with its actual gcd. -/
theorem norm_reciprocal_Ioc_le
    (q : ℕ) [NeZero q] (hq : 2 ≤ q) (a : ℤ) (l u : ℕ) :
    ‖∑ n ∈ Ioc l u, reciprocalPhase q a (n : ZMod q)‖ ≤
      2 * (q.divisors.card : ℝ)^2 * Real.sqrt q * (1 + Real.log q) +
      (((u-l : ℕ) : ℝ)/q) * (q.gcd a.natAbs : ℝ) := by
  classical
  let P (z : ZMod q) := reciprocalPhase q a z
  let c (r : ZMod q) := sharpCoeff q l u r
  let V := (univ : Finset (ZMod q)).erase 0
  have hgroup :
      (∑ n ∈ Ioc l u, P (n : ZMod q)) =
        ∑ z : ZMod q, intervalResidues q l u z * P z := by
    symm
    unfold intervalResidues longResidueMass
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_eq_single (n : ZMod q)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  have hterm (r : ZMod q) :
      (∑ z : ZMod q, (c r * sharpMode r z) * P z) =
        c r * completeKloosterman q r a := by
    rw [completeKloosterman, mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [sharpMode, P, mul_assoc]
  have hzero :
      c 0 = (((u-l : ℕ) : ℂ) / (q : ℂ)) := by
    dsimp only [c]
    rw [sharpCoeff_eq_sum]
    simp only [neg_zero, sharpMode, zero_mul, AddChar.map_zero_eq_one,
      sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    rw [div_eq_mul_inv, mul_comm]
  have hexp :
      (∑ n ∈ Ioc l u, P (n : ZMod q)) =
        (∑ r ∈ V, c r * completeKloosterman q r a) +
        c 0 * completeKloosterman q 0 a := by
    rw [hgroup]
    simp_rw [intervalResidues_eq_centered_add, add_mul, sum_add_distrib]
    congr 1
    · simp only [centeredSharp, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun r _ => hterm r)
    · simp only [completeKloosterman, zero_mul, AddChar.map_zero_eq_one,
        one_mul, mul_sum, c, P]
  have hNZ :
      ‖∑ r ∈ V, c r * completeKloosterman q r a‖ ≤
        2 * (q.divisors.card : ℝ)^2 * Real.sqrt q * (1+Real.log q) := by
    calc
      _ ≤ ∑ r ∈ V, ‖c r‖ *
          ((q.divisors.card : ℝ)*Real.sqrt q*divisorWeight q r.val) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [Int.cast_natCast, ZMod.natCast_zmod_val,
          Int.natCast_dvd_natCast, divisorWeight] using
            norm_completeKloosterman_le_divisor_weight q (r.val : ℤ) a
      _ = ((q.divisors.card : ℝ)*Real.sqrt q) *
          ∑ r ∈ V, ‖c r‖ * divisorWeight q r.val := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ ((q.divisors.card : ℝ)*Real.sqrt q) *
          ((q.divisors.card : ℝ)*(2*(1+Real.log q))) :=
        mul_le_mul_of_nonneg_left
          (sum_sharpCoeff_norm_mul_divisorWeight_le hq l u) (by positivity)
      _ = _ := by ring
  have hZ : ‖c 0 * completeKloosterman q 0 a‖ ≤
      (((u-l : ℕ) : ℝ)/q) * (q.gcd a.natAbs : ℝ) := by
    rw [hzero, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (completeKloosterman_zero_left_norm_le_gcd q a)
      (by positivity)
  change ‖∑ n ∈ Ioc l u, P (n : ZMod q)‖ ≤ _
  rw [hexp]
  exact (norm_add_le _ _).trans (add_le_add hNZ hZ)

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.norm_reciprocal_Ioc_le
