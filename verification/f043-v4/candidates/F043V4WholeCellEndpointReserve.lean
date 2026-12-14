import ImbalancedChen.F043V4WholeMeshOrder
import ImbalancedChen.P5All16ComputedWholeWordAssignment
import ImbalancedChen.P5OriginalNearCapRealEndpointGeometry

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE.
The original upper endpoints, not a point sampled from the cell, enter
the selected/W programs. Pay the displacement from the lower corner
by one literal mesh step for marked slots and (r+3) steps for a cubic
residual row. The required uniform mesh-width choice remains explicit.
-/
namespace ImbalancedChen.P5Z.F043V4WholeCellEndpointReserve
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen ImbalancedChen.F043V4
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalNearCapRealEndpointGeometry
open PresievedRoughSlotAffineGates PresievedRoughGateMeshReserve
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment

def fineStep (m : ℕ) : ℝ := logPrimeMeshStep 0 1 m
def roughWidth (r m : ℕ) : ℝ := ((r:ℝ)+3) * fineStep m

theorem upper_endpoint_nonneg {r m : ℕ} (j : Grid r m) (i : Fin r) :
    0 ≤ logPrimeMeshHi 0 1 m j i :=
  (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m j i).1.trans
    (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m j i).2.1.le

theorem upper_endpoint_strictAnti {r m : ℕ} (j : Grid r m)
    (h : StrictAnti (logPrimeMeshLo 0 1 m j)) :
    StrictAnti (logPrimeMeshHi 0 1 m j) := by
  intro i k hik
  rw [logPrimeMeshHi_eq_lo_add_step, logPrimeMeshHi_eq_lo_add_step]
  exact add_lt_add_right (h hik) _

theorem cube_upper_le_lower_add_width {r m : ℕ} (j : Grid r m)
    (i : Fin r) :
    PresievedRoughSlotAffineGates.cube (logPrimeMeshHi 0 1 m j) i ≤
      PresievedRoughSlotAffineGates.cube (logPrimeMeshLo 0 1 m j) i +
        roughWidth r m := by
  have hs : (∑ k : Fin r with k.val < i.val, logPrimeMeshHi 0 1 m j k) =
      (∑ k : Fin r with k.val < i.val, logPrimeMeshLo 0 1 m j k) +
        (((Finset.univ.filter (fun k : Fin r => k.val < i.val)).card : ℕ) : ℝ) *
          fineStep m := by
    simp_rw [logPrimeMeshHi_eq_lo_add_step]
    simp [Finset.sum_add_distrib, fineStep, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun k : Fin r => k.val < i.val)).card ≤ r := by
    simpa using Finset.card_le_card
      (Finset.filter_subset (fun k : Fin r => k.val < i.val) Finset.univ)
  have hc' : (((Finset.univ.filter (fun k : Fin r => k.val < i.val)).card : ℕ) : ℝ) ≤ r := by
    exact_mod_cast hc
  have hstep : 0 ≤ fineStep m := (logPrimeMeshStep_pos (by norm_num : (0:ℝ)<1) m).le
  have hm := mul_le_mul_of_nonneg_right hc' hstep
  unfold PresievedRoughSlotAffineGates.cube PresievedRoughSlotAffineGates.prefix roughWidth
  rw [hs, logPrimeMeshHi_eq_lo_add_step]
  change _ + 3 * (_ + fineStep m) ≤ _
  linarith

theorem inner_upper_cubes {r m : ℕ} (ell : ℝ) {j : Grid r m}
    (hj : j ∈ innerCells r 0 1 ell m) :
    ∀ i : Fin r, Even i.val →
      PresievedRoughSlotAffineGates.cube (logPrimeMeshHi 0 1 m j) i <
        ell + roughWidth r m := by
  have h := (roughRegion_dictionary ell _).mp
    ((Finset.mem_filter.mp hj).2 _ (nativeMesh_lower_mem j))
  intro i hi
  exact (cube_upper_le_lower_add_width j i).trans_lt (add_lt_add_right (h.1.2 i hi) _)

theorem wholeCell_marked_upper_bounds {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (h : WholeCell eta rho M k.1 k.2.1 k.2.2) :
    let B := ownerBox k
    let u := logPrimeMeshHi 0 1 m k.2.1
    (∀ i, (B.lo i : ℝ) ≤ u i) ∧
      (∀ i, u i ≤ (B.hi i : ℝ) + fineStep m) ∧ StrictAnti u := by
  have hlo := nativeMesh_lower_mem k.2.1
  have hB := U1011OriginalFifteenNativeGridCells.cell_subset_closed_box n k.1
    (h.owner hlo)
  have ha := (h.prefix _ hlo).2.2.2.1
  dsimp only
  refine ⟨?_,?_,upper_endpoint_strictAnti _ ha⟩
  · intro i
    exact (hB.1 i).trans
      (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m k.2.1 i).2.1.le
  · intro i
    rw [logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add_right (hB.2 i) _

theorem wholeCell_residual_upper_data {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (h : WholeCell eta rho M k.1 k.2.1 k.2.2) :
    let u := logPrimeMeshHi 0 1 m k.2.1
    let v := logPrimeMeshHi 0 1 m k.2.2
    (∀ i, 0 ≤ v i) ∧ Antitone v ∧
      (∀ i, v i ≤ u 2) ∧
      (∀ i : Fin r, Even i.val →
        PresievedRoughSlotAffineGates.cube v i < cellEll n eta k.1 + roughWidth r m) := by
  have hj := (roughRegion_dictionary (cellEll n eta k.1) _).mp
    ((Finset.mem_filter.mp h.inner).2 _ (nativeMesh_lower_mem k.2.2))
  dsimp only
  refine ⟨upper_endpoint_nonneg _, (upper_endpoint_strictAnti _ hj.2).antitone,
    ?_, inner_upper_cubes _ h.inner⟩
  intro i
  exact (h.residualUpper i).trans ((h.markedLower 2).trans
    (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m k.2.1 2).2.1.le)

#print axioms upper_endpoint_nonneg
#print axioms upper_endpoint_strictAnti
#print axioms cube_upper_le_lower_add_width
#print axioms inner_upper_cubes
#print axioms wholeCell_marked_upper_bounds
#print axioms wholeCell_residual_upper_data
end
end ImbalancedChen.P5Z.F043V4WholeCellEndpointReserve
