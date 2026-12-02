import ImbalancedChen.Part3PhysicalSmoothReciprocalPoisson
import Mathlib.Tactic

/-!
Conjugation and positivity-of-sign symmetry of the literal complete
Kloosterman sum used by the physical reciprocal-square Poisson source.
-/

namespace ImbalancedChen.Part3.KloostermanConjugation

open OriginalSmoothPoissonTail
open scoped ComplexConjugate

variable {c : ℕ} [NeZero c]

private theorem star_stdAddChar (x : ZMod c) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hn : ‖ZMod.stdAddChar x‖ = 1 := by
    simpa only [ZMod.stdAddChar_apply] using Circle.norm_coe (ZMod.toCircle x)
  have hneg : ZMod.stdAddChar (-x) * ZMod.stdAddChar x = 1 := by
    rw [← ZMod.stdAddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hstar : star (ZMod.stdAddChar x) * ZMod.stdAddChar x = 1 := by
    rw [mul_comm]
    change ZMod.stdAddChar x * conj (ZMod.stdAddChar x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow,
      Complex.ofReal_one]
  exact (eq_inv_of_mul_eq_one_left hstar).trans
    (eq_inv_of_mul_eq_one_left hneg).symm

/-- Conjugating the actual finite sum negates both integer frequencies. -/
theorem star_kloosterman (m n : ℤ) :
    star (kloosterman c m n) = kloosterman c (-m) (-n) := by
  rw [OriginalSmoothPoissonTail.Physical.kloosterman_eq_zmod (c := c),
    OriginalSmoothPoissonTail.Physical.kloosterman_eq_zmod (c := c)]
  simp only [star_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : IsUnit u
  · simp only [if_pos hu, star_stdAddChar, Int.cast_neg]
    congr 1
    ring
  · simp only [if_neg hu, star_zero]

private theorem kloosterman_both_negative {c : ℕ} [NeZero c] (m n : ℤ) :
    kloosterman c (-m) (-n) = kloosterman c m n := by
  rw [OriginalSmoothPoissonTail.Physical.kloosterman_eq_zmod (c := c),
    OriginalSmoothPoissonTail.Physical.kloosterman_eq_zmod (c := c)]
  have hbij : Function.Bijective (fun u : ZMod c => -u) :=
    ⟨fun u v h => neg_injective h, fun u => ⟨-u,neg_neg u⟩⟩
  apply Fintype.sum_bijective (fun u : ZMod c => -u) hbij
  intro u
  by_cases hu : IsUnit u
  · have hnu : IsUnit (-u) := hu.neg
    have hi : (-u)⁻¹ = -u⁻¹ := ZMod.inv_eq_of_mul_eq_one c (-u) (-u⁻¹)
      (by simpa only [neg_mul_neg] using ZMod.mul_inv_of_unit u hu)
    simp only [if_pos hu, if_pos hnu, Int.cast_neg, hi]
    congr 1
    ring
  · have hnu : ¬IsUnit (-u) := fun h => hu (by simpa only [neg_neg] using h.neg)
    simp only [if_neg hu, if_neg hnu]

/-- The actual positive-sign classical Kloosterman sum is real. -/
theorem star_kloosterman_eq (m n : ℤ) :
    star (kloosterman c m n) = kloosterman c m n := by
  rw [star_kloosterman]
  exact kloosterman_both_negative m n

end ImbalancedChen.Part3.KloostermanConjugation
