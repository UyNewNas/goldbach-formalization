import ImbalancedChen.P1OriginalFourthIntegerGeometryAdmission

/-!
The original strict integer geometry tests descend to subboxes with the same
mask. An old piece strictly above the coordinate sum throughout the hull
supplies residual positivity for each contained row.
-/
namespace ImbalancedChen.P1OriginalFourthHullGeometry

open P1OriginalFourthIntegerGapSemantics
open P1OriginalFourthIntegerCubeGateSemantics
open P1OriginalFourthIntegerGeometryAdmission
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open scoped BigOperators

private theorem lower_le_inside (a : IntegerAffine)
    {lo hi lo' hi' : Fin 4 → ℕ}
    (hlo : ∀ i, lo i ≤ lo' i) (hhi : ∀ i, hi' i ≤ hi i) :
    a.lower lo hi ≤ a.lower lo' hi' := by
  unfold IntegerAffine.lower
  refine add_le_add (le_refl _) ?_
  apply Finset.sum_le_sum
  intro i _
  by_cases hc : 0 < a.coefficient i
  · simp only [if_pos hc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo i) hc.le
  · simp only [if_neg hc]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hhi i) (le_of_not_gt hc)

private theorem upper_inside_le (a : IntegerAffine)
    {lo hi lo' hi' : Fin 4 → ℕ}
    (hlo : ∀ i, lo i ≤ lo' i) (hhi : ∀ i, hi' i ≤ hi i) :
    integerUpper a lo' hi' ≤ integerUpper a lo hi := by
  exact neg_le_neg (lower_le_inside (integerNeg a) hlo hhi)

private theorem lower_le_upper (a : IntegerAffine) {lo hi : Fin 4 → ℕ}
    (hwidth : ∀ i, lo i ≤ hi i) : a.lower lo hi ≤ integerUpper a lo hi := by
  have hneg : (integerNeg a).lower lo lo = -(a.lower lo lo) := by
    simp only [IntegerAffine.lower, integerNeg, ite_self, neg_mul, Finset.sum_neg_distrib]
    ring
  calc
    a.lower lo hi ≤ a.lower lo lo := lower_le_inside a (fun _ => le_rfl) hwidth
    _ = integerUpper a lo lo := by rw [integerUpper, hneg, neg_neg]
    _ ≤ integerUpper a lo hi := upper_inside_le a (fun _ => le_rfl) hwidth

/-- Both lines of one original old piece have positive residual throughout
the containing box. This certifies the positive R0 requirement in its subboxes. -/
def PositiveOldResidualOn (box : FourthWireRow) (old : Fin 6) : Prop :=
  0 < min (((programOldPiece old false).sub sourceSum).lower box.lo box.hi)
    (((programOldPiece old true).sub sourceSum).lower box.lo box.hi)

theorem geometry_of_hull (hull row : FourthWireRow) (old : Fin 6)
    (hmask : row.mask = hull.mask)
    (hlo : ∀ i, hull.lo i ≤ row.lo i) (hhi : ∀ i, row.hi i ≤ hull.hi i)
    (hwidth : ∀ i, row.lo i < row.hi i)
    (hhull : integerGeometryAccept hull = true)
    (hpositive : PositiveOldResidualOn hull old) :
    integerGeometryAccept row = true := by
  have hselected : row.toProducerRow.selected = hull.toProducerRow.selected := by
    change (Finset.univ.filter fun i : Fin 4 => Nat.testBit row.mask i.val) =
      (Finset.univ.filter fun i : Fin 4 => Nat.testBit hull.mask i.val)
    rw [hmask]
  rcases (integerGeometryAccept_iff hull).mp hhull with ⟨hdomain, hgap, hcube, hgates, hresidual⟩
  apply (integerGeometryAccept_iff row).mpr
  have hdomainRow : integerDomainRows row := by
    rcases hdomain with ⟨hmlo, hmhi, _, hsorted, hbase, htop⟩
    refine ⟨by simpa only [hmask] using hmlo, by simpa only [hmask] using hmhi,
      hwidth, ?_, hbase.trans (hlo 3), (hhi 0).trans htop⟩
    intro i
    exact (hhi i.succ).trans ((hsorted i).trans (hlo i.castSucc))
  have hgapRow : 0 < integerDelta row := by
    apply (integerDelta_pos_iff row).mpr
    intro j side
    rw [hselected]
    exact ((integerDelta_pos_iff hull).mp hgap j side).trans_le
      (max_le_max (lower_le_inside _ hlo hhi) (lower_le_inside _ hlo hhi))
  have hcubeRow : 0 < integerOldCubeSlack row := by
    obtain ⟨j, hj⟩ := (integerOldCubeSlack_pos_iff hull).mp hcube
    exact (integerOldCubeSlack_pos_iff row).mpr
      ⟨j, hj.trans_le (min_le_min (lower_le_inside _ hlo hhi) (lower_le_inside _ hlo hhi))⟩
  have hgatesRow : integerGateRows row := by
    refine ⟨?_, ?_, ?_⟩
    · intro side
      rw [hselected]
      exact (hgates.1 side).trans_le (lower_le_inside _ hlo hhi)
    · intro side j
      rw [hselected]
      exact (hgates.2.1 side j).trans_le (lower_le_inside _ hlo hhi)
    · intro side j hj
      rw [hselected] at hj ⊢
      exact (hgates.2.2 side j hj).trans_le (lower_le_inside _ hlo hhi)
  have hR0_le : integerR0 row ≤ integerR0 hull := by
    unfold integerR0
    apply Finset.sup'_le
    intro j hj
    have hpiece : programOldResidualPiece row j ≤ programOldResidualPiece hull j :=
      min_le_min (upper_inside_le _ hlo hhi) (upper_inside_le _ hlo hhi)
    exact hpiece.trans (Finset.le_sup' _ hj)
  have hR1_le : integerR1 row ≤ integerR1 hull := by
    unfold integerR1
    apply max_le_max hR0_le
    unfold integerNewResidualPiece
    rw [hselected]
    exact min_le_min (upper_inside_le _ hlo hhi) (upper_inside_le _ hlo hhi)
  have hR0_pos : 0 < integerR0 row := by
    have hpiece (side : Bool) :
        ((programOldPiece old side).sub sourceSum).lower hull.lo hull.hi ≤
          integerUpper ((programOldPiece old side).sub sourceSum) row.lo row.hi :=
      (lower_le_inside _ hlo hhi).trans (lower_le_upper _ (fun i => (hwidth i).le))
    have hp : 0 < programOldResidualPiece row old :=
      hpositive.trans_le (min_le_min (hpiece false) (hpiece true))
    unfold integerR0
    exact (Finset.lt_sup'_iff _).mpr ⟨old, Finset.mem_univ _, hp⟩
  have hlimit : (160 : ℤ) * hull.lo 3 ≤ 160 * row.lo 3 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hlo 3) (by decide)
  exact ⟨hdomainRow, hgapRow, hcubeRow, hgatesRow,
    hR0_pos, ((hR1_le.trans_lt hresidual.2).trans_le hlimit)⟩

end ImbalancedChen.P1OriginalFourthHullGeometry
