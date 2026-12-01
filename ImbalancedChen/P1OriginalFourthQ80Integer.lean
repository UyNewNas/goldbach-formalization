import ImbalancedChen.P1OriginalFourthQ80LogBounds
import Mathlib.Data.Rat.Floor
import ImbalancedChen.P1OriginalFourthRawTableMetadata

/-!
Integer quotients for the exact lower and upper logarithm brackets in the
original fourth-prefix derivative table. The kernel can evaluate each floor
and ceiling without normalizing a rational number first.
-/

namespace ImbalancedChen.P1OriginalFourthQ80Integer

open P1OriginalFourthQ80LogBounds
open scoped BigOperators

def oddNumerator (j k : ℕ) : ℤ :=
  (2 * scale * j ^ (2 * k + 1) : ℕ)

def oddDenominator (j k : ℕ) : ℕ :=
  (2 * k + 1) * (8192 + j) ^ (2 * k + 1)

def tailNumerator (j : ℕ) : ℤ :=
  (2 * scale * j ^ 49 : ℕ)

def tailDenominator (j : ℕ) : ℕ :=
  49 * (8192 + j) ^ 47 * (8192 * (8192 + 2 * j))

def lowerUnits (j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range 24, oddNumerator j k / (oddDenominator j k : ℤ)

def upperUnits (j : ℕ) : ℤ :=
  if j = 0 then 0 else
    lowerUnits j + 24 - (-tailNumerator j / (tailDenominator j : ℤ))

def stepUnits (j : ℕ) : ℤ :=
  lowerUnits j / ((8192 + j : ℕ) : ℤ)

def penaltyUnits (j : ℕ) : ℤ :=
  -(-(((12288 + j : ℕ) : ℤ) * upperUnits j) / ((8192 + j : ℕ) : ℤ))

private theorem term_eq_quotient (j k : ℕ) :
    term j k = (oddNumerator j k : ℚ) / (oddDenominator j k : ℚ) := by
  unfold term z oddNumerator oddDenominator
  push_cast
  rw [div_pow]
  have hb : (8192 + (j : ℚ)) ≠ 0 := by positivity
  have hk : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hb, hk]

private theorem tail_eq_quotient (j : ℕ) :
    tail j = (tailNumerator j : ℚ) / (tailDenominator j : ℚ) := by
  unfold tail z tailNumerator tailDenominator
  push_cast
  let b : ℚ := 8192 + (j : ℚ)
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hdiff : b ^ 2 - (j : ℚ) ^ 2 = 8192 * (8192 + 2 * (j : ℚ)) := by
    dsimp [b]
    ring
  have hdiff0 : b ^ 2 - (j : ℚ) ^ 2 ≠ 0 := by rw [hdiff]; positivity
  change ((scale : ℚ) * 2 * ((j : ℚ) / b) ^ 49) /
      (49 * (1 - ((j : ℚ) / b) ^ 2)) =
    2 * (scale : ℚ) * (j : ℚ) ^ 49 /
      (49 * b ^ 47 * (8192 * (8192 + 2 * (j : ℚ))))
  rw [← hdiff, div_pow, div_pow]
  have hsub : (1 - (j : ℚ) ^ 2 / b ^ 2) =
      (b ^ 2 - (j : ℚ) ^ 2) / b ^ 2 := by
    field_simp [hb]
  rw [hsub]
  field_simp [hb, hdiff0]

theorem lowerUnits_eq (j : ℕ) : lowerUnits j = lo j := by
  simp only [lowerUnits, lo, term_eq_quotient, Rat.floor_intCast_div_natCast]

theorem upperUnits_eq (j : ℕ) : upperUnits j = hi j := by
  simp only [upperUnits, hi, lowerUnits_eq, tail_eq_quotient,
    Rat.ceil_intCast_div_natCast, sub_eq_add_neg]

theorem stepUnits_eq (j : ℕ) : stepUnits j = leftStep j := by
  rw [stepUnits, lowerUnits_eq, leftStep]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    (Rat.floor_intCast_div_natCast (lo j) (8192 + j)).symm

theorem penaltyUnits_eq (j : ℕ) : penaltyUnits j = penalty j := by
  rw [penaltyUnits, upperUnits_eq, penalty]
  have h : ratio j * (hi j : ℚ) =
      ((((12288 + j : ℕ) : ℤ) * hi j : ℤ) : ℚ) / ((8192 + j : ℕ) : ℚ) := by
    unfold ratio
    push_cast
    ring
  rw [h, Rat.ceil_intCast_div_natCast]

/-- Recompute the table-side credit after checking exact consecutive rows. -/
def verifyRows : List ℕ → ℕ → ℤ → Option ℤ
  | [], _, credit => some credit
  | value :: rest, j, credit =>
      if (value : ℤ) + penaltyUnits j = credit then
        verifyRows rest (j + 1) (credit + stepUnits j)
      else none

/-- A checked prefix passes its exact terminal credit to the next block. -/
theorem verifyRows_append (xs ys : List ℕ) (j : ℕ) (credit : ℤ) :
    verifyRows (xs ++ ys) j credit =
      (verifyRows xs j credit).bind (verifyRows ys (j + xs.length)) := by
  induction xs generalizing j credit with
  | nil => rfl
  | cons value xs ih =>
      simp only [List.cons_append, List.length_cons, verifyRows]
      by_cases h : (value : ℤ) + penaltyUnits j = credit
      · simp only [if_pos h]
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (j + 1) (credit + stepUnits j)
      · simp only [if_neg h, Option.bind_none]

open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem original_first1024_links :
    verifyRows (derivativeLowerUnits.take 1024) 0 (scale : ℤ) =
      some 1225076794416159249727097 := by
  decide +kernel

end ImbalancedChen.P1OriginalFourthQ80Integer
