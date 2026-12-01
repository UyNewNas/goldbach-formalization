import ImbalancedChen.P3BM001ActualSquareCRT
import ImbalancedChen.P3BM001ActualSquareRoughShiftCount
import ImbalancedChen.P3BM001ActualCrossRejection
import Batteries.Tactic.OpenPrivate

/-!
# The two rough modulus exclusions in the physical S3' row

A common prime comes from the original active right rough coefficient.
A prime already in the common modulus gives a square divisibility of
the shifted product. Otherwise the two primitive physical progressions
give one strengthened alpha congruence.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Finset

open private activeRightPrime_gt from ImbalancedChen.P3BM001ActualCrossRejection
open private square_primitive_pair_common_class from ImbalancedChen.P3BM001ActualSquareCRT

/-- A rejected actual modulus pair supplies a large prime in the right
rough slot. The original two deleted-product gates apply throughout. -/
theorem actualSquareRoughGate_prime_witness
    {a : MediumAtom} {B : ℕ} {sigma kappa c0 : ℝ}
    {q d r s n₁ n₂ m : ℕ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hq : q ∈ primitiveSmoothMajorantCarrier a)
    (hr : actualDispersionLambda a d r ≠ 0) (hs : actualDispersionLambda a d s ≠ 0)
    (hpair : squareDeletedPair a (q * d) r s n₁ n₂ m)
    (hbad : ¬ (q * d * r).Coprime s) :
    ∃ p : ℕ, p.Prime ∧ a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3) < (p : ℝ) ∧
      p ∣ s ∧
      ((p ∣ q * d ∧ ((p ^ 2 : ℕ) : ℤ) ∣ a.residue - ((n₂ * m : ℕ) : ℤ)) ∨
        (¬ p ∣ q * d ∧ p ∣ r ∧ Nat.ModEq (q * d * p) n₁ n₂)) := by
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show (q * d * r).gcd s ≠ 1 from hbad)
  have hpqdr := hpg.trans (Nat.gcd_dvd_left (q * d * r) s)
  have hps := hpg.trans (Nat.gcd_dvd_right (q * d * r) s)
  refine ⟨p, hp, activeRightPrime_gt a d s p hs hp hps, hps, ?_⟩
  by_cases hpell : p ∣ q * d
  · exact Or.inl ⟨hpell, (squareDeletedPair_right_square_dvd_shift hpair hpell hps).1⟩
  · have hpr := (hp.dvd_mul.mp hpqdr).resolve_left hpell
    have hqres : q.Coprime a.residue.natAbs := (mem_filter.mp hq).2
    have hdr : (d * r).Coprime a.residue.natAbs :=
      mediumAdmissible_literalLambda_coprime hAdm _ _ _ _ d r hr
    have hleftRes : (q * d * r).Coprime a.residue.natAbs := by
      simpa only [Nat.mul_assoc] using hqres.mul_left hdr
    have hpRes := hleftRes.of_dvd_left hpqdr
    have hpResInt : Int.gcd a.residue (p : ℤ) = 1 := by
      simpa only [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] using hpRes.gcd_eq_one
    have hmod₁ : Int.ModEq (p : ℤ) ((m : ℤ) * n₁) a.residue :=
      hpair.1.1.2.of_dvd (by exact_mod_cast hpqdr)
    have hmod₂ : Int.ModEq (p : ℤ) ((m : ℤ) * n₂) a.residue :=
      hpair.2.1.2.of_dvd (by exact_mod_cast hps.trans (dvd_mul_left s (q * d)))
    have hg : Int.gcd ((m : ℤ) * n₁) (p : ℤ) = 1 := by
      rw [← Int.gcd_emod ((m : ℤ) * n₁) p, hmod₁.eq, Int.gcd_emod, hpResInt]
    have hm : m.Coprime p :=
      (Nat.coprime_mul_iff_left.mp (by
        simpa only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast] using hg :
          (m * n₁).Coprime p)).1
    have hmul : Nat.ModEq p (m * n₁) (m * n₂) := by
      apply Int.natCast_modEq_iff.mp
      simpa only [Nat.cast_mul] using hmod₁.trans hmod₂.symm
    have hclassp : Nat.ModEq p n₁ n₂ :=
      Nat.ModEq.cancel_left_of_coprime hm.symm.gcd_eq_one hmul
    have hellRes : (q * d).Coprime a.residue.natAbs :=
      hleftRes.of_dvd_left (dvd_mul_right (q * d) r)
    have hclassell := square_primitive_pair_common_class hellRes ⟨hpair.1.1, hpair.2.1⟩
    have hcop : (q * d).Coprime p := (hp.coprime_iff_not_dvd.mpr hpell).symm
    refine Or.inr ⟨hpell, hpr, ?_⟩
    apply Int.natCast_modEq_iff.mp
    simpa only [Int.lcm, Int.natAbs_natCast, hcop.lcm_eq_mul] using
      (Int.modEq_and_modEq_iff_modEq_lcm (a := (n₁ : ℤ)) (b := (n₂ : ℤ))
        (m := ((q * d : ℕ) : ℤ)) (n := (p : ℤ))).mp
        ⟨Int.natCast_modEq_iff.mpr hclassell, Int.natCast_modEq_iff.mpr hclassp⟩

end

end ImbalancedChen.Part3.M001
