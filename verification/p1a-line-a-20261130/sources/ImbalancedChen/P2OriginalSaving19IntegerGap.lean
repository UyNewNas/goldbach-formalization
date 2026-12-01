import ImbalancedChen.P2OriginalSaving19RowCertificate

/-! Original G19 Q80 gap evaluator with one exact integer denominator.
The five moment corrections and rounding convention are unchanged. -/
namespace ImbalancedChen.P2OriginalSaving19IntegerGap
open P2OriginalSaving19FastMoment P2Winner9HomogeneousRecurrence
open P2OriginalLogMomentQ96CheckerSourceOnly
open scoped BigOperators

def momentNum (w z : Fin 9 → ℕ) (k : ℕ) : ℕ :=
  ∑ j : Fin (k+1), ((prefixCoefficients 6 9 z)[k-j.val]?.getD 0) *
      ∑ i : Fin 9, w i * z i ^ j.val

def weightSum (w : Fin 9 → ℕ) : ℕ := ∑ i, w i

theorem fastMoment_eq_num (w z : Fin 9 → ℕ) (d k : ℕ) :
    fastMoment w z d k = (momentNum w z k : ℚ) /
      ((weightSum w : ℚ) * ((9+k).choose k : ℚ) * (d : ℚ)^k) := by
  simp only [fastMoment, momentNum, weightSum, Nat.cast_sum]

/-- The lcm of k*choose(9+k,k) for k=2,...,6 is 60060.
A common denominator is 60060*(10*W*d)^6. -/
def gapNum (a : ℕ → ℕ) (W d : ℕ) : ℤ :=
  let t : ℤ := 10 * (W : ℤ) * (d : ℤ)
  let z : ℤ := d
  let A : ℤ := a 1
  (W : ℤ)^5 * 1000000 *
    (546 * (a 2 : ℤ) * z^4 + 91 * (a 3 : ℤ) * z^3 +
     21 * (a 4 : ℤ) * z^2 + 6 * (a 5 : ℤ) * z + 2 * (a 6 : ℤ)) -
    (30030 * A^2 * t^4 + 20020 * A^3 * t^3 +
     15015 * A^4 * t^2 + 12012 * A^5 * t + 10010 * A^6)

def gapDen (W d : ℕ) : ℕ := 60060 * (10 * W * d)^6

theorem gapDen_pos (W d : ℕ) (hw : 0 < W) (hd : 0 < d) : 0 < gapDen W d := by
  unfold gapDen
  positivity

theorem gap_identity (a : ℕ → ℕ) (W d : ℕ)
    (hw : 0 < W) (hd : 0 < d) :
    gapEvaluator (fun k => (a k : ℚ) /
      ((W : ℚ) * ((9+k).choose k : ℚ) * (d : ℚ)^k)) =
    (gapNum a W d : ℚ) / (gapDen W d : ℚ) := by
  have hW : (W : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have hD : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [gapEvaluator, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose, gapNum, gapDen]
  push_cast
  field_simp [hW,hD] <;> ring

theorem gap_fast_ratio (w z : Fin 9 → ℕ) (d : ℕ)
    (hw : 0 < weightSum w) (hd : 0 < d) :
    gapEvaluator (fastMoment w z d) =
    (gapNum (momentNum w z) (weightSum w) d : ℚ) /
      (gapDen (weightSum w) d : ℚ) := by
  have h : fastMoment w z d = fun k => (momentNum w z k : ℚ) /
      ((weightSum w : ℚ) * ((9+k).choose k : ℚ) * (d : ℚ)^k) := by
    funext k
    exact fastMoment_eq_num w z d k
  rw [h]
  exact gap_identity _ _ _ hw hd

/-- Check the original exact Q80 floor using only integer inequalities.
No floating point computation or change to the original floor is used. -/
def IntegerFloorCheck (w z : Fin 9 → ℕ) (d : ℕ) (q : ℤ) : Prop :=
  let W := weightSum w
  let N := gapNum (momentNum w z) W d
  let D := (gapDen W d : ℤ)
  0 < W ∧ 0 < d ∧ q * D ≤ N * (2 : ℤ)^80 ∧ N * (2 : ℤ)^80 < (q+1)*D

instance (w z : Fin 9 → ℕ) (d : ℕ) (q : ℤ) : Decidable (IntegerFloorCheck w z d q) := by
  unfold IntegerFloorCheck
  infer_instance

theorem integer_floor_sound (w z : Fin 9 → ℕ) (d : ℕ) (q : ℤ)
    (h : IntegerFloorCheck w z d q) :
    q = factorFloorQ80 (fastMoment w z d) := by
  rcases h with ⟨hw,hd,hlo,hhi⟩
  have hp : (0 : ℝ) < gapDen (weightSum w) d := by
    exact_mod_cast gapDen_pos _ _ hw hd
  unfold factorFloorQ80
  rw [fixedNumerator_eq_floor, gap_fast_ratio w z d hw hd]
  symm
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).2
    exact_mod_cast hlo
  · rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hp).2
    exact_mod_cast hhi

#print axioms gap_identity
#print axioms gap_fast_ratio
#print axioms integer_floor_sound
end ImbalancedChen.P2OriginalSaving19IntegerGap
