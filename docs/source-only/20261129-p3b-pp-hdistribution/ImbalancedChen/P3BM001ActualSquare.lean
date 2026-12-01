import ImbalancedChen.P3BM001CauchyVariance
import ImbalancedChen.P3BM001GramRestoration

/-!
# The original S3' double progression and its clean partition

Both signed exact-product exclusions remain in the modulus, alpha, and
separation deletions. Only the clean term is restored for CRT and Poisson.
The weights and every dyadic carrier are those of the literal Cauchy square.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- The physical progression with its original primitive alpha gate. -/
def squarePrimitiveProgression (a : MediumAtom) (ell r n m : ℕ) : Prop :=
  n.Coprime (ell * r) ∧ Int.ModEq (ell * r : ℕ) ((m : ℤ) * n) a.residue

/-- The signed exact product is deleted inside each factor of the square. -/
def squareDeletedProgression (a : MediumAtom) (ell r n m : ℕ) : Prop :=
  squarePrimitiveProgression a ell r n m ∧ ((n * m : ℕ) : ℤ) ≠ a.residue

def squarePrimitivePair (a : MediumAtom) (ell r s n₁ n₂ m : ℕ) : Prop :=
  squarePrimitiveProgression a ell r n₁ m ∧ squarePrimitiveProgression a ell s n₂ m

def squareDeletedPair (a : MediumAtom) (ell r s n₁ n₂ m : ℕ) : Prop :=
  squareDeletedProgression a ell r n₁ m ∧ squareDeletedProgression a ell s n₂ m

/-- The three sequential deletions in the physical S3' clean set. -/
def squareCleanMask (T : ℝ) (ell r s n₁ n₂ : ℕ) : Prop :=
  (ell * r).Coprime s ∧ n₁.Coprime n₂ ∧ ¬ nearBad T n₁ n₂

def squareWeight (a : MediumAtom) (q d r s n₁ n₂ : ℕ) (psi : ℝ → ℝ) : ℂ :=
  (psi ((q : ℝ) / a.Q1) : ℂ) * actualDispersionLambda a d r * a.alpha n₁ *
    star (actualDispersionLambda a d s * a.alpha n₂)

/-- Both rough labels and both original alpha labels stay inside the
same q, d, m block. The m progression is summed innermost. -/
def actualDyadicSquareSum (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    (keep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : ℂ :=
  ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
    ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
      ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier,
        squareWeight a q d r s n₁ n₂ psi *
          ∑ m ∈ smoothMajorantCarrier a.V,
            if keep (q * d) r s n₁ n₂ m then (psi ((m : ℝ) / a.V) : ℂ) else 0

private theorem square_deletedX_eq (a : MediumAtom) (ell r m : ℕ) :
    deletedX a ell r m =
      ∑ n ∈ a.alphaCarrier, if squareDeletedProgression a ell r n m then a.alpha n else 0 := by
  unfold deletedX
  apply sum_congr rfl
  intro n _
  have hc : Int.ModEq (ell * r : ℕ) ((m : ℤ) * n) a.residue ↔
      ((n * m : ℕ) : ℤ) % ((ell * r : ℕ) : ℤ) =
        a.residue % ((ell * r : ℕ) : ℤ) := by
    simp only [Int.ModEq, Nat.cast_mul, mul_comm (m : ℤ)]
  by_cases hn : n.Coprime (ell * r)
  · by_cases he : ((n * m : ℕ) : ℤ) = a.residue
    · simp [squareDeletedProgression, squarePrimitiveProgression, he]
    · by_cases hm : Int.ModEq (ell * r : ℕ) ((m : ℤ) * n) a.residue
      · have hk : squareDeletedProgression a ell r n m := ⟨⟨hn, hm⟩, he⟩
        simp only [if_pos hn, if_pos (hc.mp hm), if_neg he, if_pos hk, sub_zero, mul_one]
      · have hk : ¬ squareDeletedProgression a ell r n m := fun h => hm h.1.2
        simp only [if_pos hn, if_neg (fun h => hm (hc.mpr h)), if_neg he,
          if_neg hk, sub_zero, mul_zero]
  · simp [squareDeletedProgression, squarePrimitiveProgression, hn]

private theorem square_row_eq (a : MediumAtom) (k q d m : ℕ) (psi : ℝ → ℝ) :
    ((psi ((q : ℝ) / a.Q1) * psi ((m : ℝ) / a.V) : ℝ) : ℂ) *
      ((‖deletedXRow a (dyadicCarrier k) (actualDispersionLambda a) q d m‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
        ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier,
          squareWeight a q d r s n₁ n₂ psi *
            (if squareDeletedPair a (q * d) r s n₁ n₂ m
              then (psi ((m : ℝ) / a.V) : ℂ) else 0) := by
  rw [deletedXRow, complex_norm_sq_sum_eq_double_star]
  simp only [mul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  simp only [square_deletedX_eq, mul_sum, star_sum, sum_mul]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  by_cases h₁ : squareDeletedProgression a (q * d) r n₁ m <;>
    by_cases h₂ : squareDeletedProgression a (q * d) s n₂ m <;>
    simp only [squareDeletedPair, h₁, h₂, true_and, false_and, and_false,
      if_true, if_false, star_zero, mul_zero, zero_mul, squareWeight, Complex.ofReal_mul]
  all_goals ring

/-- The original real S3' embeds as the exact signed double progression,
with both deleted equalities and both primitive restrictions. -/
theorem actualDyadicDispersionS3_eq_squareSum (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) :
    (actualDyadicDispersionS3 a j k psi : ℂ) =
      actualDyadicSquareSum a j k psi (squareDeletedPair a) := by
  unfold actualDyadicDispersionS3 dispersionS3 actualDyadicSquareSum
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  let F (m r s n₁ n₂ : ℕ) := squareWeight a q d r s n₁ n₂ psi *
    (if squareDeletedPair a (q * d) r s n₁ n₂ m
      then (psi ((m : ℝ) / a.V) : ℂ) else 0)
  have hrow (m : ℕ) :
      (psi ((q : ℝ) / a.Q1) : ℂ) * (psi ((m : ℝ) / a.V) : ℂ) *
        ((‖deletedXRow a (dyadicCarrier k) (actualDispersionLambda a) q d m‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k, ∑ n₁ ∈ a.alphaCarrier,
        ∑ n₂ ∈ a.alphaCarrier, F m r s n₁ n₂ := by
    simpa only [Complex.ofReal_mul, F] using square_row_eq a k q d m psi
  simp only [hrow, mul_sum]
  change (∑ m ∈ smoothMajorantCarrier a.V, ∑ r ∈ dyadicCarrier k,
    ∑ s ∈ dyadicCarrier k, ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier, F m r s n₁ n₂) =
    ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k, ∑ n₁ ∈ a.alphaCarrier,
      ∑ n₂ ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V, F m r s n₁ n₂
  rw [sum_comm (s := smoothMajorantCarrier a.V) (t := dyadicCarrier k)]
  apply sum_congr rfl
  intro r _
  rw [sum_comm (s := smoothMajorantCarrier a.V) (t := dyadicCarrier k)]
  apply sum_congr rfl
  intro s _
  rw [sum_comm (s := smoothMajorantCarrier a.V) (t := a.alphaCarrier)]
  apply sum_congr rfl
  intro n₁ _
  exact sum_comm

private theorem square_deletedPair_iff (a : MediumAtom) (ell r s n₁ n₂ m : ℕ) :
    squareDeletedPair a ell r s n₁ n₂ m ↔
      squarePrimitivePair a ell r s n₁ n₂ m ∧
        ¬ (((n₁ * m : ℕ) : ℤ) = a.residue ∨ ((n₂ * m : ℕ) : ℤ) = a.residue) := by
  unfold squareDeletedPair squareDeletedProgression squarePrimitivePair
  tauto

/-- First reject the three successive bad masks while both equalities
are still deleted. Only then restore the equalities inside the clean sum. -/
theorem actualDyadicDispersionS3_eq_clean_restored_add_rejected_sub_exact
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) (T : ℝ) :
    (actualDyadicDispersionS3 a j k psi : ℂ) =
      actualDyadicSquareSum a j k psi (fun ell r s n₁ n₂ m =>
        squarePrimitivePair a ell r s n₁ n₂ m ∧ squareCleanMask T ell r s n₁ n₂) +
      actualDyadicSquareSum a j k psi (fun ell r s n₁ n₂ m =>
        squareDeletedPair a ell r s n₁ n₂ m ∧ ¬ (ell * r).Coprime s) +
      actualDyadicSquareSum a j k psi (fun ell r s n₁ n₂ m =>
        squareDeletedPair a ell r s n₁ n₂ m ∧
          (ell * r).Coprime s ∧ ¬ n₁.Coprime n₂) +
      actualDyadicSquareSum a j k psi (fun ell r s n₁ n₂ m =>
        squareDeletedPair a ell r s n₁ n₂ m ∧
          (ell * r).Coprime s ∧ n₁.Coprime n₂ ∧ nearBad T n₁ n₂) -
      actualDyadicSquareSum a j k psi (fun ell r s n₁ n₂ m =>
        squarePrimitivePair a ell r s n₁ n₂ m ∧ squareCleanMask T ell r s n₁ n₂ ∧
          (((n₁ * m : ℕ) : ℤ) = a.residue ∨ ((n₂ * m : ℕ) : ℤ) = a.residue)) := by
  rw [actualDyadicDispersionS3_eq_squareSum]
  unfold actualDyadicSquareSum
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  apply sum_congr rfl
  intro m _
  rw [← mul_add, ← mul_add, ← mul_add, ← mul_sub]
  congr 1
  by_cases hp : squarePrimitivePair a (q * d) r s n₁ n₂ m <;>
    by_cases hm : (q * d * r).Coprime s <;>
    by_cases ha : n₁.Coprime n₂ <;>
    by_cases hs : nearBad T n₁ n₂ <;>
    by_cases he : ((n₁ * m : ℕ) : ℤ) = a.residue ∨ ((n₂ * m : ℕ) : ℤ) = a.residue <;>
    simp_all only [square_deletedPair_iff, squareCleanMask, not_true_eq_false, not_false_eq_true,
      true_and, and_true, false_and, and_false, if_true, if_false, add_zero, zero_add, sub_zero, sub_self]
  all_goals
    split_ifs <;> (try simp only [add_zero, zero_add]) <;> (exfalso; tauto)

/-- For a clean, separated row on the actual m carrier, the two
restored exact-product equalities are mutually exclusive. -/
theorem squareCleanMask_not_both_exact (a : MediumAtom) (ell r s n₁ n₂ m : ℕ) {T : ℝ}
    (hT : 0 < T) (hV : 1 ≤ a.V) (hm : m ∈ smoothMajorantCarrier a.V)
    (hc : squareCleanMask T ell r s n₁ n₂) :
    ¬ (((n₁ * m : ℕ) : ℤ) = a.residue ∧ ((n₂ * m : ℕ) : ℤ) = a.residue) := by
  intro h
  have hprod : n₁ * m = n₂ * m := by exact_mod_cast h.1.trans h.2.symm
  have he : n₁ = n₂ := Nat.eq_of_mul_eq_mul_right (smoothMajorantCarrier_pos hV hm) hprod
  exact hc.2.2 (by simpa only [nearBad, he, sub_self, abs_zero] using hT)

end
end ImbalancedChen.Part3.M001
