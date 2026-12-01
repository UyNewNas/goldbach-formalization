import ImbalancedChen.P3BM001CauchyVariance
import ImbalancedChen.P3BM001GramRestoration

/-!
The finite entrance to `ana:cross` on the original smoothed carriers.
The exact-product deletion remains in the rejected noncoprime term.
Only the retained term is restored to a full progression for Poisson.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- The actual signed residue condition, before selecting its progression class. -/
def crossCongruent (a : MediumAtom) (ell r n m : ℕ) : Prop :=
  ((n * m : ℕ) : ℤ) % ((ell * r : ℕ) : ℤ) =
    a.residue % ((ell * r : ℕ) : ℤ)

private theorem crossCongruent_of_eq (a : MediumAtom) (ell r n m : ℕ)
    (h : ((n * m : ℕ) : ℤ) = a.residue) :
    crossCongruent a ell r n m :=
  congrArg (fun x : ℤ => x % ((ell * r : ℕ) : ℤ)) h

private theorem deletedX_eq_cross_sum (a : MediumAtom) (ell r m : ℕ) :
    deletedX a ell r m =
      ∑ n ∈ a.alphaCarrier,
        a.alpha n * (if n.Coprime (ell * r) ∧ crossCongruent a ell r n m ∧
          ((n * m : ℕ) : ℤ) ≠ a.residue then 1 else 0) := by
  unfold deletedX
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Coprime (ell * r)
  · by_cases he : ((n * m : ℕ) : ℤ) = a.residue
    · simp [he]
    · by_cases hc : crossCongruent a ell r n m
      · have hmod : ((n * m : ℕ) : ℤ) % ((ell * r : ℕ) : ℤ) =
          a.residue % ((ell * r : ℕ) : ℤ) := hc
        have hkeep : n.Coprime (ell * r) ∧ crossCongruent a ell r n m ∧
            ((n * m : ℕ) : ℤ) ≠ a.residue := ⟨hn, hc, he⟩
        simp only [if_pos hn, if_pos hmod, if_neg he, if_pos hkeep, sub_zero]
      · have hmod : ¬(((n * m : ℕ) : ℤ) % ((ell * r : ℕ) : ℤ) =
          a.residue % ((ell * r : ℕ) : ℤ)) := hc
        have hkeep : ¬(n.Coprime (ell * r) ∧ crossCongruent a ell r n m ∧
            ((n * m : ℕ) : ℤ) ≠ a.residue) := fun h => hc h.2.1
        simp only [if_pos hn, if_neg hmod, if_neg he, if_neg hkeep, sub_zero]
  · simp [hn]

private theorem star_dispersionC_mul (a : MediumAtom) (eta : ℕ → ℕ → ℂ)
    (q d s m : ℕ) :
    star (eta d s * dispersionC a (q * d) s m) =
      if m.Coprime (q * d * s) then
        star (eta d s * (mass a.alphaCarrier a.alpha (q * d) s /
          (Nat.totient (q * d * s) : ℂ))) else 0 := by
  by_cases hm : m.Coprime (q * d * s)
  · simp only [dispersionC, mass, if_pos hm, one_mul]
  · simp only [dispersionC, if_neg hm, zero_mul, zero_div, mul_zero, star_zero]

/-- Fixed coefficients of the `(q,d,r,s,n)` cross sum.
The conjugated `n₂`-mass stays on the original alpha carrier. -/
def crossWeight (a : MediumAtom) (eta : ℕ → ℕ → ℂ) (wQ : ℕ → ℝ)
    (q d r s n : ℕ) : ℂ :=
  (wQ q : ℂ) * eta d r * a.alpha n *
    star (eta d s * (mass a.alphaCarrier a.alpha (q * d) s /
      (Nat.totient (q * d * s) : ℂ)))

/-- A finite cross sum with the smooth `m` progression innermost. -/
def crossSum (a : MediumAtom) (Q D R M : Finset ℕ) (eta : ℕ → ℕ → ℂ)
    (wQ wM : ℕ → ℝ) (keep : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : ℂ :=
  ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R, ∑ n ∈ a.alphaCarrier,
    crossWeight a eta wQ q d r s n *
      ∑ m ∈ M, if keep (q * d) r s n m then (wM m : ℂ) else 0

def actualDyadicCrossSum (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    (keep : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : ℂ :=
  crossSum a (primitiveSmoothMajorantCarrier a) (dyadicCarrier j)
    (dyadicCarrier k) (smoothMajorantCarrier a.V) (actualDispersionLambda a)
    (fun q => psi ((q : ℝ) / a.Q1)) (fun m => psi ((m : ℝ) / a.V)) keep

private theorem cross_row (a : MediumAtom) (R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (wQ wM : ℕ → ℝ) (q d m : ℕ) :
    ((wQ q * wM m : ℝ) : ℂ) *
        (deletedXRow a R eta q d m * star (dispersionCRow a R eta q d m)) =
      ∑ r ∈ R, ∑ s ∈ R, ∑ n ∈ a.alphaCarrier,
        crossWeight a eta wQ q d r s n *
          (if n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m ∧
            ((n * m : ℕ) : ℤ) ≠ a.residue ∧ m.Coprime (q * d * s)
            then (wM m : ℂ) else 0) := by
  rw [deletedXRow, dispersionCRow, star_sum, sum_mul, mul_sum]
  apply sum_congr rfl
  intro r _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [deletedX_eq_cross_sum, star_dispersionC_mul, mul_sum, sum_mul, mul_sum]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m ∧
      ((n * m : ℕ) : ℤ) ≠ a.residue
  · by_cases hm : m.Coprime (q * d * s)
    · have hp : n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m ∧
          ((n * m : ℕ) : ℤ) ≠ a.residue ∧ m.Coprime (q * d * s) :=
        ⟨h.1, h.2.1, h.2.2, hm⟩
      simp only [if_pos h, if_pos hm, if_pos hp, crossWeight, Complex.ofReal_mul]
      ring
    · have hbad : ¬ (n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m ∧
          ((n * m : ℕ) : ℤ) ≠ a.residue ∧ m.Coprime (q * d * s)) :=
        fun hg => hm hg.2.2.2
      simp only [if_neg hm, if_neg hbad, mul_zero]
  · have hbad : ¬ (n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m ∧
        ((n * m : ℕ) : ℤ) ≠ a.residue ∧ m.Coprime (q * d * s)) :=
      fun hg => h ⟨hg.1, hg.2.1, hg.2.2.1⟩
    simp only [if_neg h, if_neg hbad, mul_zero, zero_mul]

/-- Exact expansion of the original complex S2' with its mixed congruence
and both of the original primitive gates. -/
theorem actualDyadicDispersionS2_eq_crossSum
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) :
    actualDyadicDispersionS2 a j k psi =
      actualDyadicCrossSum a j k psi (fun ell r s n m =>
        n.Coprime (ell * r) ∧ crossCongruent a ell r n m ∧
          ((n * m : ℕ) : ℤ) ≠ a.residue ∧ m.Coprime (ell * s)) := by
  unfold actualDyadicDispersionS2 dispersionS2 actualDyadicCrossSum crossSum
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  let F (m r s n : ℕ) :=
    crossWeight a (actualDispersionLambda a) (fun q => psi ((q : ℝ) / a.Q1)) q d r s n *
      (if n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m ∧
        ((n * m : ℕ) : ℤ) ≠ a.residue ∧ m.Coprime (q * d * s)
        then (psi ((m : ℝ) / a.V) : ℂ) else 0)
  have hrow :
      (∑ m ∈ smoothMajorantCarrier a.V,
        ((psi ((q : ℝ) / a.Q1) * psi ((m : ℝ) / a.V) : ℝ) : ℂ) *
          (deletedXRow a (dyadicCarrier k) (actualDispersionLambda a) q d m *
            star (dispersionCRow a (dyadicCarrier k) (actualDispersionLambda a) q d m))) =
      ∑ m ∈ smoothMajorantCarrier a.V, ∑ r ∈ dyadicCarrier k,
        ∑ s ∈ dyadicCarrier k, ∑ n ∈ a.alphaCarrier, F m r s n := by
    apply sum_congr rfl
    intro m _
    exact cross_row a (dyadicCarrier k) (actualDispersionLambda a)
      (fun q => psi ((q : ℝ) / a.Q1)) (fun m => psi ((m : ℝ) / a.V)) q d m
  rw [hrow]
  simp only [mul_sum]
  change (∑ m ∈ smoothMajorantCarrier a.V, ∑ r ∈ dyadicCarrier k,
    ∑ s ∈ dyadicCarrier k, ∑ n ∈ a.alphaCarrier, F m r s n) =
    ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k, ∑ n ∈ a.alphaCarrier,
      ∑ m ∈ smoothMajorantCarrier a.V, F m r s n
  rw [sum_comm (s := smoothMajorantCarrier a.V) (t := dyadicCarrier k)]
  apply sum_congr rfl
  intro r _
  rw [sum_comm (s := smoothMajorantCarrier a.V) (t := dyadicCarrier k)]
  apply sum_congr rfl
  intro s _
  exact sum_comm

private theorem cross_coprime_left_of_congruent
    {a : MediumAtom} {ell r n m : ℕ}
    (ha : (ell * r).Coprime a.residue.natAbs)
    (h : crossCongruent a ell r n m) : m.Coprime ell := by
  have ha' : Int.gcd a.residue ((ell * r : ℕ) : ℤ) = 1 := by
    simpa only [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] using ha.gcd_eq_one
  have hg : Int.gcd ((n * m : ℕ) : ℤ) ((ell * r : ℕ) : ℤ) = 1 := by
    rw [← Int.gcd_emod ((n * m : ℕ) : ℤ) ((ell * r : ℕ) : ℤ),
      show ((n * m : ℕ) : ℤ) % ((ell * r : ℕ) : ℤ) =
        a.residue % ((ell * r : ℕ) : ℤ) from h, Int.gcd_emod, ha']
  have hnm : (n * m).Coprime (ell * r) := by
    simpa only [Int.gcd, Int.natAbs_natCast] using hg
  exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hnm).2).1

private theorem cross_indicator_partition (z : ℂ) (N G E C₀ C : Prop)
    [Decidable N] [Decidable G] [Decidable E] [Decidable C₀] [Decidable C]
    (hE : E → G) (hC : G → (C₀ ↔ C)) :
    (if N ∧ G ∧ ¬E ∧ C₀ then z else 0) =
      (if N ∧ G then z else 0) -
      (if N ∧ G ∧ ¬E ∧ ¬C then z else 0) -
      (if N ∧ E then z else 0) := by
  by_cases he : E
  · have hg := hE he
    by_cases hn : N <;> simp [he, hg, hn]
  · by_cases hg : G
    · have hcop := hC hg
      by_cases hn : N <;> by_cases hm : C <;> simp [he, hg, hn, hcop, hm]
    · simp [he, hg]

/-- The exact restoration in `ana:cross`: start with the full progression
for Poisson, subtract the noncoprime part with the equality still deleted,
then subtract the restored equality from the full progression. -/
theorem actualDyadicDispersionS2_eq_restored_sub_rejected_sub_exact
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hAdm : MediumAdmissible B sigma kappa c0 a) (j k : ℕ) (psi : ℝ → ℝ) :
    actualDyadicDispersionS2 a j k psi =
      actualDyadicCrossSum a j k psi (fun ell r _ n m =>
        n.Coprime (ell * r) ∧ crossCongruent a ell r n m) -
      actualDyadicCrossSum a j k psi (fun ell r s n m =>
        n.Coprime (ell * r) ∧ crossCongruent a ell r n m ∧
          ((n * m : ℕ) : ℤ) ≠ a.residue ∧ ¬m.Coprime s) -
      actualDyadicCrossSum a j k psi (fun ell r _ n m =>
        n.Coprime (ell * r) ∧ ((n * m : ℕ) : ℤ) = a.residue) := by
  rw [actualDyadicDispersionS2_eq_crossSum]
  unfold actualDyadicCrossSum crossSum
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  by_cases hactive : actualDispersionLambda a d r = 0
  · simp [crossWeight, hactive]
  have hq' : q.Coprime a.residue.natAbs := (mem_filter.mp hq).2
  have hdr : (d * r).Coprime a.residue.natAbs :=
    mediumAdmissible_literalLambda_coprime hAdm _ _ _ _ d r hactive
  have hprim : (q * d * r).Coprime a.residue.natAbs := by
    simpa only [Nat.mul_assoc] using hq'.mul_left hdr
  rw [← mul_sub, ← mul_sub]
  congr 1
  exact cross_indicator_partition (psi ((m : ℝ) / a.V) : ℂ)
    (n.Coprime (q * d * r)) (crossCongruent a (q * d) r n m)
    (((n * m : ℕ) : ℤ) = a.residue) (m.Coprime (q * d * s)) (m.Coprime s)
    (crossCongruent_of_eq a (q * d) r n m) (fun hc => by
      rw [Nat.coprime_mul_iff_right, and_iff_right (cross_coprime_left_of_congruent hprim hc)])

end
end ImbalancedChen.Part3.M001
