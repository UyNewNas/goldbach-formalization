import ImbalancedChen.P3BM001LiteralLambda

/-!
# Exact fixed-support reindexing of the manuscript Lambda

This module identifies the literal `ana:Lambda` with the original finite
four-factor sum on one fixed block.  The individual positive supports are
chosen before the outer variables.  The sets `D` and `R` are arbitrary:
the conditions `s*t ∈ D` and `u*v ∈ R` remain as explicit filters.

All original complex coefficients and both physical factor supports are
retained.  The discrepancy specialization keeps the original `gamma1`
outside the reindexed sum.  This is a finite identity; a decomposition
of the entire signed error into disjoint blocks is a separate obligation.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- The positive support rectangle is exactly the union of its nonzero
divisor-antidiagonal fibres.  The outer carrier may be any finite set. -/
private theorem sum_fixedSupport_divisorsAntidiagonal
    (D I J : Finset ℕ)
    (hI : ∀ i ∈ I, 0 < i) (hJ : ∀ j ∈ J, 0 < j)
    (f : (ℕ × ℕ) → ℕ → ℂ) :
    (∑ d ∈ D, ∑ p ∈ d.divisorsAntidiagonal,
      if p.1 ∈ I ∧ p.2 ∈ J then f p d else 0) =
      ∑ p ∈ I ×ˢ J,
        if p.1 * p.2 ∈ D then f p (p.1 * p.2) else 0 := by
  let S := (I ×ˢ J).filter (fun p => p.1 * p.2 ∈ D)
  have hmap : ∀ p ∈ S, p.1 * p.2 ∈ D := by
    intro p hp
    exact (mem_filter.mp hp).2
  have hfibre (d : ℕ) (hd : d ∈ D) :
      S.filter (fun p => p.1 * p.2 = d) =
        d.divisorsAntidiagonal.filter (fun p => p.1 ∈ I ∧ p.2 ∈ J) := by
    ext p
    simp only [S, mem_filter, mem_product, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨⟨hi, hj⟩, _⟩, he⟩
      refine ⟨⟨he, ?_⟩, hi, hj⟩
      rw [← he]
      exact Nat.mul_ne_zero (hI _ hi).ne' (hJ _ hj).ne'
    · rintro ⟨⟨he, _⟩, hi, hj⟩
      exact ⟨⟨⟨hi, hj⟩, by simpa only [he] using hd⟩, he⟩
  have hf := sum_fiberwise_of_maps_to
    (s := S) (t := D) (g := fun p : ℕ × ℕ => p.1 * p.2)
    hmap (fun p => f p (p.1 * p.2))
  calc
    _ = ∑ d ∈ D, ∑ p ∈ S.filter (fun p => p.1 * p.2 = d),
        f p (p.1 * p.2) := by
      apply sum_congr rfl
      intro d hd
      rw [hfibre d hd, sum_filter]
      apply sum_congr rfl
      intro p hp
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = ∑ p ∈ S, f p (p.1 * p.2) := hf
    _ = _ := by rw [sum_filter]

/-- Exact finite `ana:Lambda` reindexing.  Neither the signed complex
coefficients nor the physical supports are replaced by a majorant. -/
theorem literalLambda_sum_reindex (a : MediumAtom)
    (D R Is It Iu Iv : Finset ℕ)
    (hIs : ∀ s ∈ Is, 0 < s) (hIt : ∀ t ∈ It, 0 < t)
    (hIu : ∀ u ∈ Iu, 0 < u) (hIv : ∀ v ∈ Iv, 0 < v)
    (F : ℕ → ℕ → ℂ) :
    (∑ d ∈ D, ∑ r ∈ R, literalLambda a Is It Iu Iv d r * F d r) =
      ∑ p ∈ Is ×ˢ It, ∑ z ∈ Iu ×ˢ Iv,
        if p.1 * p.2 ∈ D ∧ z.1 * z.2 ∈ R ∧
            z.1 * p.1 ∈ factorCarrier a.Q2 ∧
            z.2 * p.2 ∈ factorCarrier a.Q3 then
          a.gamma2 (z.1 * p.1) * a.gamma3 (z.2 * p.2) *
            F (p.1 * p.2) (z.1 * z.2)
        else 0 := by
  let W (p z : ℕ × ℕ) (d r : ℕ) : ℂ :=
    if z.1 * p.1 ∈ factorCarrier a.Q2 ∧
        z.2 * p.2 ∈ factorCarrier a.Q3 then
      a.gamma2 (z.1 * p.1) * a.gamma3 (z.2 * p.2) * F d r
    else 0
  have hsplit (d r : ℕ) :
      literalLambda a Is It Iu Iv d r * F d r =
        ∑ p ∈ d.divisorsAntidiagonal,
          if p.1 ∈ Is ∧ p.2 ∈ It then
            ∑ z ∈ r.divisorsAntidiagonal,
              if z.1 ∈ Iu ∧ z.2 ∈ Iv then W p z d r else 0
          else 0 := by
    unfold literalLambda
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    rw [sum_mul]
    by_cases hp : p.1 ∈ Is ∧ p.2 ∈ It
    · rw [if_pos hp]
      apply sum_congr rfl
      intro z _
      by_cases hz : z.1 ∈ Iu ∧ z.2 ∈ Iv
      · simp only [hp.1, hp.2, hz.1, hz.2, true_and, if_true, W,
          ite_mul, zero_mul]
      · rw [if_neg (fun h => hz ⟨h.2.2.1, h.2.2.2.1⟩), zero_mul, if_neg hz]
    · rw [if_neg hp]
      apply sum_eq_zero
      intro z _
      rw [if_neg (fun h => hp ⟨h.1, h.2.1⟩), zero_mul]
  calc
    _ = ∑ d ∈ D, ∑ p ∈ d.divisorsAntidiagonal,
        if p.1 ∈ Is ∧ p.2 ∈ It then
          ∑ r ∈ R, ∑ z ∈ r.divisorsAntidiagonal,
            if z.1 ∈ Iu ∧ z.2 ∈ Iv then W p z d r else 0
        else 0 := by
      apply sum_congr rfl
      intro d _
      simp_rw [hsplit d]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      by_cases hp : p.1 ∈ Is ∧ p.2 ∈ It
      · simp only [if_pos hp]
      · simp only [if_neg hp, sum_const_zero]
    _ = ∑ p ∈ Is ×ˢ It,
        if p.1 * p.2 ∈ D then
          ∑ r ∈ R, ∑ z ∈ r.divisorsAntidiagonal,
            if z.1 ∈ Iu ∧ z.2 ∈ Iv then
              W p z (p.1 * p.2) r else 0
        else 0 :=
      sum_fixedSupport_divisorsAntidiagonal D Is It hIs hIt
        (fun p d => ∑ r ∈ R, ∑ z ∈ r.divisorsAntidiagonal,
          if z.1 ∈ Iu ∧ z.2 ∈ Iv then W p z d r else 0)
    _ = ∑ p ∈ Is ×ˢ It,
        if p.1 * p.2 ∈ D then
          ∑ z ∈ Iu ×ˢ Iv,
            if z.1 * z.2 ∈ R then
              W p z (p.1 * p.2) (z.1 * z.2) else 0
        else 0 := by
      apply sum_congr rfl
      intro p _
      rw [sum_fixedSupport_divisorsAntidiagonal R Iu Iv hIu hIv
        (fun z r => W p z (p.1 * p.2) r)]
    _ = _ := by
      apply sum_congr rfl
      intro p _
      by_cases hp : p.1 * p.2 ∈ D
      · rw [if_pos hp]
        apply sum_congr rfl
        intro z _
        simp only [W, hp, true_and, ite_and]
      · simp only [hp, false_and, if_false, sum_const_zero]

/-- The reindexed kernel is the same original atom discrepancy at
`q * (u*s) * (v*t)`.  The original first coefficient remains outside. -/
theorem literalLambda_signedDiscrepancy_reindex (a : MediumAtom)
    (D R Is It Iu Iv : Finset ℕ)
    (hIs : ∀ s ∈ Is, 0 < s) (hIt : ∀ t ∈ It, 0 < t)
    (hIu : ∀ u ∈ Iu, 0 < u) (hIv : ∀ v ∈ Iv, 0 < v)
    (q : ℕ) :
    a.gamma1 q *
        (∑ d ∈ D, ∑ r ∈ R,
          literalLambda a Is It Iu Iv d r * a.discrepancy (q * d * r)) =
      a.gamma1 q *
        (∑ p ∈ Is ×ˢ It, ∑ z ∈ Iu ×ˢ Iv,
          if p.1 * p.2 ∈ D ∧ z.1 * z.2 ∈ R ∧
              z.1 * p.1 ∈ factorCarrier a.Q2 ∧
              z.2 * p.2 ∈ factorCarrier a.Q3 then
            a.gamma2 (z.1 * p.1) * a.gamma3 (z.2 * p.2) *
              a.discrepancy (q * (z.1 * p.1) * (z.2 * p.2))
          else 0) := by
  rw [literalLambda_sum_reindex a D R Is It Iu Iv hIs hIt hIu hIv
    (fun d r => a.discrepancy (q * d * r))]
  congr 1
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro z _
  rw [show q * (p.1 * p.2) * (z.1 * z.2) =
      q * (z.1 * p.1) * (z.2 * p.2) by ac_rfl]

/-- The same exact identity after summing every original first coefficient
over a fixed outer carrier.  No absolute values enter this block identity. -/
theorem literalLambda_signedBlock_reindex (a : MediumAtom)
    (Q D R Is It Iu Iv : Finset ℕ)
    (hIs : ∀ s ∈ Is, 0 < s) (hIt : ∀ t ∈ It, 0 < t)
    (hIu : ∀ u ∈ Iu, 0 < u) (hIv : ∀ v ∈ Iv, 0 < v) :
    (∑ q ∈ Q, a.gamma1 q *
      (∑ d ∈ D, ∑ r ∈ R,
        literalLambda a Is It Iu Iv d r * a.discrepancy (q * d * r))) =
      ∑ q ∈ Q, a.gamma1 q *
        (∑ p ∈ Is ×ˢ It, ∑ z ∈ Iu ×ˢ Iv,
          if p.1 * p.2 ∈ D ∧ z.1 * z.2 ∈ R ∧
              z.1 * p.1 ∈ factorCarrier a.Q2 ∧
              z.2 * p.2 ∈ factorCarrier a.Q3 then
            a.gamma2 (z.1 * p.1) * a.gamma3 (z.2 * p.2) *
              a.discrepancy (q * (z.1 * p.1) * (z.2 * p.2))
          else 0) := by
  apply sum_congr rfl
  intro q _
  exact literalLambda_signedDiscrepancy_reindex a D R Is It Iu Iv
    hIs hIt hIu hIv q

end
end ImbalancedChen.Part3.M001
