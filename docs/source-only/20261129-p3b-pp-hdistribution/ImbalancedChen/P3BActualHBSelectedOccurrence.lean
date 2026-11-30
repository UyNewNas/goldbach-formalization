import ImbalancedChen.P5ActualHBDyadicOccurrenceFamily

/-!
# Extraction of one original Heath–Brown occurrence

A fixed occurrence is separated from the Dirichlet product while the
other occurrences retain their original rough factors and block cutoffs.
The index, including its position among repeated roles, is preserved.
-/

namespace ImbalancedChen.P3BActualHBSelectedOccurrence

noncomputable section
open scoped BigOperators ArithmeticFunction
open P5Z.LiteralHeathBrownOccurrenceWords P5Z.ActualRoughHeathBrownWords
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily

def occurrenceFactor (z y : ℝ) (r : Role) (b : Block) : ArithmeticFunction ℂ :=
  ⟨blockValue z y r b, by
    have h : ¬Owns b 0 := by cases b <;> simp [Owns]
    simp only [blockValue, if_neg h]⟩

def occurrenceFactors (z y : ℝ) (rs : List Role) (bs : List Block) :
    List (ArithmeticFunction ℂ) :=
  List.zipWith (occurrenceFactor z y) rs bs

private theorem factorConsFibres_disjoint (r n : ℕ) :
    Set.PairwiseDisjoint (n.divisorsAntidiagonal : Set (ℕ × ℕ))
      (fun d => (factorTuples r d.2).image (List.cons d.1)) := by
  intro d hd e he hde
  apply Finset.disjoint_left.mpr
  intro ps hdp hep
  obtain ⟨xs, hxs, hx⟩ := Finset.mem_image.mp hdp
  obtain ⟨ys, hys, hy⟩ := Finset.mem_image.mp hep
  obtain ⟨hfirst, htail⟩ := List.cons.inj (hx.trans hy.symm)
  have hsecond : d.2 = e.2 :=
    (factorTuples_spec r d.2 xs hxs).2.1.symm.trans
      ((congrArg List.prod htail).trans (factorTuples_spec r e.2 ys hys).2.1)
  exact hde (Prod.ext hfirst hsecond)

private theorem occurrenceFactors_prod_apply (z y : ℝ) (rs : List Role) :
    ∀ (bs : List Block), rs.length = bs.length → ∀ n : ℕ,
      (occurrenceFactors z y rs bs).prod n =
        ∑ ps ∈ factorTuples rs.length n, assignedWeight z y rs bs ps := by
  induction rs with
  | nil =>
    intro bs hlen n
    have hbs : bs = [] := List.length_eq_zero_iff.mp hlen.symm
    subst bs
    by_cases hn : n = 1 <;>
      simp [occurrenceFactors, factorTuples, assignedWeight, ArithmeticFunction.one_apply, hn]
  | cons r rs ih =>
    intro bs hlen n
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : rs.length = bs.length := by simpa only [List.length_cons, Nat.succ.injEq] using hlen
      change (occurrenceFactor z y r b * (occurrenceFactors z y rs bs).prod) n =
        ∑ ps ∈ factorTuples (rs.length + 1) n, assignedWeight z y (r :: rs) (b :: bs) ps
      rw [ArithmeticFunction.mul_apply]
      change
        (∑ d ∈ n.divisorsAntidiagonal, blockValue z y r b d.1 * (occurrenceFactors z y rs bs).prod d.2) =
          ∑ ps ∈ n.divisorsAntidiagonal.biUnion
            (fun d => (factorTuples rs.length d.2).image (List.cons d.1)),
            assignedWeight z y (r :: rs) (b :: bs) ps
      rw [Finset.sum_biUnion (factorConsFibres_disjoint rs.length n)]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_image]
      · rw [ih bs hlen', Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ps _
        rfl
      · intro xs _ ys _ h
        exact (List.cons.inj h).2

/-- The actual coefficient is the Dirichlet product of all occurrence
factors, with the original zero value when no tuple exists. -/
theorem blockCoefficient_eq_occurrenceProduct (z y : ℝ) (order n : ℕ)
    (bs : List Block) (hbs : bs.length = 2 * (order + 1)) :
    blockCoefficient z y order n bs = (occurrenceFactors z y (roles order) bs).prod n := by
  have hlen : (roles order).length = bs.length := (roles_length order).trans hbs.symm
  simpa only [blockCoefficient, roles_length] using
    (occurrenceFactors_prod_apply z y (roles order) bs hlen n).symm

/-- Removing the selected index leaves an exact complementary coefficient
on the divisor fibre. Its values depend on the other factors only. -/
theorem blockCoefficient_eq_selectedOccurrence (z y : ℝ) (order n : ℕ)
    (bs : List Block) (hbs : bs.length = 2 * (order + 1)) {i : ℕ} (hi : i < bs.length) :
    blockCoefficient z y order n bs =
      ∑ d ∈ n.divisorsAntidiagonal,
        blockValue z y ((roles order)[i]'(by rw [roles_length, ← hbs]; exact hi))
          (bs[i]'hi) d.1 *
          ((occurrenceFactors z y (roles order) bs).eraseIdx i).prod d.2 := by
  let fs := occurrenceFactors z y (roles order) bs
  have hlen : fs.length = bs.length := by
    simp [fs, occurrenceFactors, roles_length, hbs]
  have hif : i < fs.length := hlen.symm ▸ hi
  have hget : fs[i]'hif =
      occurrenceFactor z y ((roles order)[i]'(by rw [roles_length, ← hbs]; exact hi))
        (bs[i]'hi) := by
    simp only [fs, occurrenceFactors, List.getElem_zipWith]
  rw [blockCoefficient_eq_occurrenceProduct z y order n bs hbs]
  change fs.prod n = _
  rw [← List.CommMonoid.mul_prod_eraseIdx hif, ArithmeticFunction.mul_apply, hget]
  rfl

end
end ImbalancedChen.P3BActualHBSelectedOccurrence
