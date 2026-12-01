import ImbalancedChen.P3BM001ActualSquare

/-!
# Finite counting for one restored equality in the actual S3 square

On the literal alpha and smooth m carriers, the exact signed equality
selects a divisor-antidiagonal pair. The other alpha label stays in one
residue class. Since the two alpha labels are distinct and m is positive,
the other modulus divides a nonzero signed shifted product.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- The one-side counting mask on the original labels. The rough label r
from the exact side needs no divisibility restriction. -/
def squareRestorationLeftGate (a : MediumAtom) (ell _r s n₁ n₂ m : ℕ) : Prop :=
  Nat.ModEq ell n₁ n₂ ∧ n₁ ≠ n₂ ∧
    ((n₁ * m : ℕ) : ℤ) = a.residue ∧
    (s : ℤ) ∣ (((n₂ * m : ℕ) : ℤ) - a.residue)

private theorem square_restoration_class_card_le (a : MediumAtom) (ell n : ℕ)
    (hU : 1 ≤ a.U) (hell : 0 < ell) :
    (((a.alphaCarrier).filter (fun n' => Nat.ModEq ell n n')).card : ℝ) ≤
      2 * a.U / (ell : ℝ) + 1 := by
  let F := a.alphaCarrier.filter (fun n' => Nat.ModEq ell n n')
  let M := Nat.floor (2 * a.U)
  have hcard : F.card ≤ M / ell + 1 := by
    rw [← card_range (M / ell + 1)]
    apply card_le_card_of_injOn (fun v : ℕ => v / ell)
    · intro v hv
      have hv' := (mem_filter.mp hv).1
      have hle : v ≤ M := (mem_Icc.mp (mem_filter.mp hv').1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
    · intro v hv w hw he
      have hv' : v % ell = n % ell := (mem_filter.mp hv).2.symm
      have hw' : w % ell = n % ell := (mem_filter.mp hw).2.symm
      change v / ell = w / ell at he
      calc
        v = v % ell + ell * (v / ell) := (Nat.mod_add_div v ell).symm
        _ = w % ell + ell * (w / ell) := by rw [hv', hw', he]
        _ = w := Nat.mod_add_div w ell
  have hMF : (M : ℝ) ≤ 2 * a.U := Nat.floor_le (by linarith)
  change (F.card : ℝ) ≤ _
  calc
    _ ≤ ((M / ell : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ (M : ℝ) / (ell : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hMF (Nat.cast_pos.mpr hell).le) le_rfl

/-- The literal finite one-side restoration count. The second alpha label
costs a single residue class and the other rough label costs a divisor of
the nonzero shifted product. -/
theorem squareRestorationLeft_count_le (a : MediumAtom) (ell k : ℕ) {H : ℝ}
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V) (hell : 0 < ell) (hres : a.residue ≠ 0)
    (hH0 : 0 ≤ H)
    (hH : ∀ n₂ ∈ a.alphaCarrier, ∀ m ∈ smoothMajorantCarrier a.V,
      (((n₂ * m : ℕ) : ℤ) - a.residue) ≠ 0 →
        ((((n₂ * m : ℕ) : ℤ) - a.residue).natAbs.divisors.card : ℝ) ≤ H) :
    (∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
      ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
        if squareRestorationLeftGate a ell r s n₁ n₂ m then (1 : ℝ) else 0) ≤
      ((dyadicCarrier k).card : ℝ) * (a.residue.natAbs.divisors.card : ℝ) *
        (2 * a.U / (ell : ℝ) + 1) * H := by
  let A := a.alphaCarrier
  let M := smoothMajorantCarrier a.V
  let R := dyadicCarrier k
  let P := (A ×ˢ M).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) = a.residue)
  let F (s n₁ n₂ m : ℕ) : ℝ :=
    if squareRestorationLeftGate a ell 0 s n₁ n₂ m then 1 else 0
  let L : ℝ := 2 * a.U / (ell : ℝ) + 1
  let G (p : ℕ × ℕ) (n₂ s : ℕ) : ℝ :=
    if Nat.ModEq ell p.1 n₂ ∧ p.1 ≠ n₂ ∧
        (s : ℤ) ∣ (((n₂ * p.2 : ℕ) : ℤ) - a.residue) then 1 else 0
  have hP : P.card ≤ a.residue.natAbs.divisors.card := by
    have hs : P ⊆ a.residue.natAbs.divisorsAntidiagonal := by
      intro p hp
      have he := congrArg Int.natAbs (mem_filter.mp hp).2
      exact Nat.mem_divisorsAntidiagonal.mpr
        ⟨by simpa only [Int.natAbs_natCast] using he, Int.natAbs_ne_zero.mpr hres⟩
    calc
      _ ≤ a.residue.natAbs.divisorsAntidiagonal.card := card_le_card hs
      _ = _ := by rw [← Nat.map_div_right_divisors]; exact card_map _
  have hrow (p : ℕ × ℕ) (hp : p ∈ P) :
      (∑ n₂ ∈ A, ∑ s ∈ R, G p n₂ s) ≤ L * H := by
    have hpM : p.2 ∈ M := (mem_product.mp (mem_filter.mp hp).1).2
    let N := A.filter (fun n₂ => Nat.ModEq ell p.1 n₂ ∧ p.1 ≠ n₂)
    have hN : N ⊆ A.filter (fun n₂ => Nat.ModEq ell p.1 n₂) := by
      intro n₂ hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
    have hcardN : (N.card : ℝ) ≤ L :=
      (by exact_mod_cast card_le_card hN :
        (N.card : ℝ) ≤ ((A.filter (fun n₂ => Nat.ModEq ell p.1 n₂)).card : ℝ)).trans
        (square_restoration_class_card_le a ell p.1 hU hell)
    calc
      _ = ∑ n₂ ∈ N, R.sum (fun s : ℕ =>
          if (s : ℤ) ∣ (((n₂ * p.2 : ℕ) : ℤ) - a.residue) then (1 : ℝ) else 0) := by
        rw [sum_filter]
        refine sum_congr rfl fun n₂ _ => ?_
        by_cases hn : Nat.ModEq ell p.1 n₂ ∧ p.1 ≠ n₂
        · rw [if_pos hn]
          refine sum_congr rfl fun s _ => ?_
          by_cases hs : (s : ℤ) ∣ (((n₂ * p.2 : ℕ) : ℤ) - a.residue)
          · exact (if_pos ⟨hn.1, hn.2, hs⟩).trans (if_pos hs).symm
          · exact (if_neg (fun hg => hs hg.2.2)).trans (if_neg hs).symm
        · rw [if_neg hn]
          refine sum_eq_zero fun s _ => ?_
          exact if_neg (fun h => hn ⟨h.1, h.2.1⟩)
      _ ≤ ∑ _n₂ ∈ N, H := by
        refine sum_le_sum fun n₂ hn => ?_
        let z := (((n₂ * p.2 : ℕ) : ℤ) - a.residue)
        have hz : z ≠ 0 := by
          intro hzero
          have hpEq : ((p.1 * p.2 : ℕ) : ℤ) = a.residue := (mem_filter.mp hp).2
          have hh : p.1 * p.2 = n₂ * p.2 := by
            exact_mod_cast hpEq.trans (sub_eq_zero.mp hzero).symm
          exact (mem_filter.mp hn).2.2
            (Nat.eq_of_mul_eq_mul_right (smoothMajorantCarrier_pos hV hpM) hh)
        have hs : R.filter (fun s : ℕ => (s : ℤ) ∣ z) ⊆ z.natAbs.divisors := by
          intro s hs
          have hd : s ∣ z.natAbs := by
            simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hs).2
          exact Nat.mem_divisors.mpr ⟨hd, Int.natAbs_ne_zero.mpr hz⟩
        change R.sum (fun s : ℕ => if (s : ℤ) ∣ z then (1 : ℝ) else 0) ≤ H
        rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact (by exact_mod_cast card_le_card hs :
          ((R.filter (fun s : ℕ => (s : ℤ) ∣ z)).card : ℝ) ≤ (z.natAbs.divisors.card : ℝ)).trans
          (hH n₂ (mem_filter.mp hn).1 p.2 hpM hz)
      _ = (N.card : ℝ) * H := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardN hH0
  have hreorder :
      (∑ s ∈ R, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ M, F s n₁ n₂ m) =
        ∑ n₁ ∈ A, ∑ m ∈ M, ∑ n₂ ∈ A, ∑ s ∈ R, F s n₁ n₂ m := by
    rw [sum_comm (s := R) (t := A)]
    refine sum_congr rfl fun n₁ _ => ?_
    calc
      _ = ∑ n₂ ∈ A, ∑ m ∈ M, ∑ s ∈ R, F s n₁ n₂ m := by
        rw [sum_comm (s := R) (t := A)]
        exact sum_congr rfl (fun n₂ _ => sum_comm)
      _ = _ := sum_comm
  have hfilter :
      (∑ n₁ ∈ A, ∑ m ∈ M, ∑ n₂ ∈ A, ∑ s ∈ R, F s n₁ n₂ m) =
        ∑ p ∈ P, ∑ n₂ ∈ A, ∑ s ∈ R, G p n₂ s := by
    unfold P
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun n₁ _ => sum_congr rfl fun m _ => ?_
    by_cases he : ((n₁ * m : ℕ) : ℤ) = a.residue
    · rw [if_pos he]
      refine sum_congr rfl fun n₂ _ => sum_congr rfl fun s _ => ?_
      by_cases hg : Nat.ModEq ell n₁ n₂ ∧ n₁ ≠ n₂ ∧
          (s : ℤ) ∣ (((n₂ * m : ℕ) : ℤ) - a.residue)
      · have hf : squareRestorationLeftGate a ell 0 s n₁ n₂ m :=
          ⟨hg.1, hg.2.1, he, hg.2.2⟩
        exact (if_pos hf).trans (if_pos hg).symm
      · have hf : ¬ squareRestorationLeftGate a ell 0 s n₁ n₂ m :=
          fun h => hg ⟨h.1, h.2.1, h.2.2.2⟩
        exact (if_neg hf).trans (if_neg hg).symm
    · rw [if_neg he]
      refine sum_eq_zero (fun n₂ _ => sum_eq_zero (fun s _ => ?_))
      exact if_neg (fun h => he h.2.2.1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  change (∑ _r ∈ R, ∑ s ∈ R, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ M, F s n₁ n₂ m) ≤ _
  rw [sum_const, nsmul_eq_mul, hreorder, hfilter]
  calc
    _ ≤ (R.card : ℝ) * (∑ _p ∈ P, L * H) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hrow) (Nat.cast_nonneg _)
    _ = (R.card : ℝ) * ((P.card : ℝ) * (L * H)) := by simp
    _ ≤ (R.card : ℝ) * ((a.residue.natAbs.divisors.card : ℝ) * (L * H)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (mul_nonneg hL hH0))
        (Nat.cast_nonneg _)
    _ = _ := by ring

end
end ImbalancedChen.Part3.M001
