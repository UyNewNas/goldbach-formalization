import ImbalancedChen.P3BM001ActualSquare
import ImbalancedChen.RoughSquareException
import Mathlib.Data.Int.CardIntervalMod

/-!
# Shifted square exceptions in the physical S3' cleaning

The product window stays positive and the shift stays signed. Each
possible square divisor contributes a single residue class in that
window, with the exact one-point allowance for an incomplete period.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Classical Finset
open scoped BigOperators

private def squareShiftFibre (a : ℤ) (N d : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun v => (d : ℤ) ∣ a - (v : ℤ))

/-- Positive products up to N for which a square with lower and upper
witness cuts divides the signed shift. -/
def squareShiftExceptions (a : ℤ) (N L P : ℕ) : Finset ℕ :=
  (Icc L P).biUnion (fun p => squareShiftFibre a N (p ^ 2))

theorem mem_squareShiftExceptions {a : ℤ} {N L P v : ℕ} :
    v ∈ squareShiftExceptions a N L P ↔
      1 ≤ v ∧ v ≤ N ∧ ∃ p : ℕ, L ≤ p ∧ p ≤ P ∧
        ((p ^ 2 : ℕ) : ℤ) ∣ a - (v : ℤ) := by
  simp only [squareShiftExceptions, squareShiftFibre, mem_biUnion, mem_Icc, mem_filter]
  constructor
  · rintro ⟨p, ⟨hpL, hpP⟩, ⟨⟨hv1, hvN⟩, hd⟩⟩
    exact ⟨hv1, hvN, p, hpL, hpP, hd⟩
  · rintro ⟨hv1, hvN, p, hpL, hpP, hd⟩
    exact ⟨p, ⟨hpL, hpP⟩, ⟨⟨hv1, hvN⟩, hd⟩⟩

private theorem squareShiftFibre_card_le (a : ℤ) (N d : ℕ) (hd : 0 < d) :
    (squareShiftFibre a N d).card ≤ N / d + 1 := by
  let b : ℕ := ((a - 1) % (d : ℤ)).toNat
  have hdI : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hbCast : (b : ℤ) = (a - 1) % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hdI)
  have hb : Int.ModEq (d : ℤ) (a - 1) (b : ℤ) := by
    change (a - 1) % (d : ℤ) = (b : ℤ) % (d : ℤ)
    rw [hbCast, Int.emod_emod]
  calc
    (squareShiftFibre a N d).card ≤ ((range N).filter (fun v => Nat.ModEq d v b)).card := by
      apply card_le_card_of_injOn (fun v : ℕ => v - 1)
      · intro v hv
        obtain ⟨hvI, hdiv⟩ := mem_filter.mp hv
        obtain ⟨hv1, hvN⟩ := mem_Icc.mp hvI
        refine mem_filter.mpr ⟨mem_range.mpr (show v - 1 < N by omega), ?_⟩
        have hvCast : ((v - 1 : ℕ) : ℤ) + 1 = (v : ℤ) := by
          exact_mod_cast (Nat.sub_add_cancel hv1)
        have hclass : Int.ModEq (d : ℤ) ((v - 1 : ℕ) : ℤ) (a - 1) :=
          Int.modEq_iff_dvd.mpr (by
            convert hdiv using 1
            omega)
        exact Int.natCast_modEq_iff.mp (hclass.trans hb)
      · intro v hv w hw he
        have hv1 : 1 ≤ v := (mem_Icc.mp (mem_filter.mp hv).1).1
        have hw1 : 1 ≤ w := (mem_Icc.mp (mem_filter.mp hw).1).1
        change v - 1 = w - 1 at he
        omega
    _ ≤ N / d + 1 := by
      rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd b]
      split_ifs <;> omega

private theorem squareShiftFibre_card_cast_le (a : ℤ) (N d : ℕ) (hd : 0 < d) :
    ((squareShiftFibre a N d).card : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := by
  refine (show ((squareShiftFibre a N d).card : ℝ) ≤
      ((N / d : ℕ) : ℝ) + 1 by exact_mod_cast squareShiftFibre_card_le a N d hd).trans ?_
  have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
  exact add_le_add hdiv le_rfl

/-- A square congruence has at most one incomplete-period point per
witness. The remaining counts are paid by the reciprocal-square tail. -/
theorem squareShiftExceptions_card_le (a : ℤ) (N L P : ℕ) (hL : 2 ≤ L) :
    ((squareShiftExceptions a N L P).card : ℝ) ≤
      (N : ℝ) / ((L : ℝ) - 1) + (P : ℝ) := by
  have hcard : (squareShiftExceptions a N L P).card ≤
      ∑ p ∈ Icc L P, (squareShiftFibre a N (p ^ 2)).card :=
    card_biUnion_le
  have hP : ((Icc L P).card : ℝ) ≤ (P : ℝ) := by
    have hsub : Icc L P ⊆ Icc 1 P := by
      intro p hp
      exact mem_Icc.mpr ⟨(by omega : 1 ≤ L).trans (mem_Icc.mp hp).1, (mem_Icc.mp hp).2⟩
    have hnat : (Icc L P).card ≤ P := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
    exact_mod_cast hnat
  calc
    _ ≤ ∑ p ∈ Icc L P, ((squareShiftFibre a N (p ^ 2)).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ p ∈ Icc L P, ((N : ℝ) / (p : ℝ) ^ 2 + 1) := by
      refine sum_le_sum fun p hp => ?_
      have hp0 : 0 < p := (by omega : 0 < L).trans_le (mem_Icc.mp hp).1
      simpa only [Nat.cast_pow] using squareShiftFibre_card_cast_le a N (p ^ 2) (pow_pos hp0 2)
    _ = (N : ℝ) * (∑ p ∈ Icc L P, 1 / (p : ℝ)^2) + ((Icc L P).card : ℝ) := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl (fun p _ => by ring)
      · simp
    _ ≤ (N : ℝ) * (1 / ((L : ℝ) - 1)) + (P : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (reciprocalSquare_Icc_tail_le P hL)
        (Nat.cast_nonneg N)) hP
    _ = _ := by ring

/-- The right-hand original deleted congruence forces the square
condition when p divides both the common and the right modulus. -/
theorem squareDeletedPair_right_square_dvd_shift {a : MediumAtom}
    {ell r s n₁ n₂ m p : ℕ} (h : squareDeletedPair a ell r s n₁ n₂ m)
    (hpell : p ∣ ell) (hps : p ∣ s) :
    (((p ^ 2 : ℕ) : ℤ) ∣ a.residue - ((n₂ * m : ℕ) : ℤ)) ∧
      ((n₂ * m : ℕ) : ℤ) ≠ a.residue := by
  have hpsq : p ^ 2 ∣ ell * s := by
    simpa only [pow_two] using Nat.mul_dvd_mul hpell hps
  have hshift : ((ell * s : ℕ) : ℤ) ∣ a.residue - (m : ℤ) * n₂ :=
    Int.modEq_iff_dvd.mp h.2.1.2
  exact ⟨by simpa only [Nat.cast_mul, mul_comm] using (Int.natCast_dvd.mpr hpsq).trans hshift,
    h.2.2⟩

end

end ImbalancedChen.Part3.M001
