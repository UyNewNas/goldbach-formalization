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

/-- The actual selected branch, including its full-word repair,
consumes the paid endpoint reserves of the SAME WholeCell.
The two width inequalities are mesh construction obligations. -/
theorem selected_wholeCell_endpoint_capacities {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho : ℝ} {M : Set (ℝ × ℝ)}
    {k : Key n m r} (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    (hp : (ownerPolicy k).val < 15) (A : ℝ)
    (hA : 1 ≤ A) (hAlevel : A ≤ (N:ℝ)^runLevel eta k)
    (hpad : fineStep m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta)
    (hrw : roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)) :
    let u := logPrimeMeshHi 0 1 m k.2.1
    let v := logPrimeMeshHi 0 1 m k.2.2
    let g := occurrenceGroups n N m r eta A k
    let w := SelectedRealWholeAtomGroups.weight N u v
    let mid := SelectedRealWholeAtomGroups.middleEndpoint N (ownerPolicy k) u
    (g.1.map w).prod ≤ A ∧
      (((g.2.1.map w).prod = mid ∧
          (g.2.2.map w).prod ≤ (N:ℝ)^runLevel eta k / (A * mid)) ∨
        ((g.2.1.map w).prod ≤ (N:ℝ)^runLevel eta k / A ∧
          (g.2.2.map w).prod = 1)) := by
  let B := ownerBox k
  let p := ownerPolicy k
  let u := logPrimeMeshHi 0 1 m k.2.1
  let v := logPrimeMeshHi 0 1 m k.2.2
  have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n k.1
  have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n k.1 3
  have hc : wholeBoxEligibleTest p B = true :=
    (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate B h.tag).2
  have hd : (0:ℝ) < (delta p B eta : ℝ) := by
    exact_mod_cast (rational_parameters p B eta hv hw hc heta).2.2.1
  obtain ⟨hlo,hhi,ha⟩ := wholeCell_marked_upper_bounds h
  obtain ⟨hv0,hva,hvlate,hcubes⟩ := wholeCell_residual_upper_data h
  have hhi' : ∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding p B eta :=
    fun i => (hhi i).trans (add_le_add_left hpad _)
  have hres := actual_padded_endpoint_reserves p B eta hv hw hc heta u hlo hhi' hrw
  have hsel := hres.2.2.2
  rw [if_pos hp] at hsel
  have hfull : ∀ i : Fin 4, fullSquare i u ≤ runLevel eta k := by
    intro i
    have hh := hres.2.1 i
    change fullSquare i u ≤ (nu p B eta : ℝ) - 2 * (delta p B eta : ℝ)
    linarith
  have hselected : ∀ i : Fin 4, ¬ Selected p i → selectedSquare p i u ≤ runLevel eta k := by
    intro i hi
    have hh := hsel i hi
    change selectedSquare p i u ≤ (nu p B eta : ℝ) - 2 * (delta p B eta : ℝ)
    linarith
  have hbudget : (∑ i : Fin 4, u i) + (cellEll n eta k.1 + roughWidth r m) ≤ runLevel eta k := by
    have hh := hres.2.2.1
    change (∑ i : Fin 4, u i) + ((physicalResidual p B eta : ℝ) + roughWidth r m) ≤
      (nu p B eta : ℝ) - 2 * (delta p B eta : ℝ)
    linarith
  have hnW : ownerPolicy k ≠ wPolicy := by
    intro he
    rw [he] at hp
    exact (by decide : ¬ wPolicy.val < 15) hp
  dsimp only
  rw [occurrenceGroups, if_neg hnW]
  exact SelectedRealWholeAtomGroups.groups_endpoint_capacities hN p u v
    (runLevel eta k) (cellEll n eta k.1 + roughWidth r m) A
    hfull hselected hv0 hva hcubes hbudget hA hAlevel

/-- W consumes the same actual paid endpoints, with its own original
first-overflow completion and moving-alpha monomial. No replacement
by the ordinary selected-mask allocation. -/
theorem W_wholeCell_endpoint_monomials {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho : ℝ} {M : Set (ℝ × ℝ)}
    {k : Key n m r} (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    (hp : ownerPolicy k = wPolicy) (A : ℝ)
    (hA : 1 ≤ A) (hAupper : A ≤ (N:ℝ)^(1/3:ℝ))
    (hpad : fineStep m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta)
    (hrw : roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ))
    {kappa : ℝ} (hk0 : 0 ≤ kappa)
    (hk : kappa ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)/64) :
    let u := logPrimeMeshHi 0 1 m k.2.1
    let v := logPrimeMeshHi 0 1 m k.2.2
    let g := occurrenceGroups n N m r eta A k
    let w := SelectedRealWholeAtomGroups.weight N u v
    let a := (g.1.map w).prod
    let b := (g.2.1.map w).prod
    let c := (g.2.2.map w).prod
    let d := (delta wPolicy (ownerBox k) eta : ℝ)
    a ≤ A ∧ A^2*b*c^2 ≤ (N:ℝ)^(1-4*d) ∧
      (N:ℝ)^(7*(1+3*kappa)/32)*A*a*b^5*c^2 ≤ (N:ℝ)^(2-15*d/4) ∧
      (A*c/b)^(7/16:ℝ)*A*a*b^5*c^2 ≤ (N:ℝ)^(2-39*d/8) := by
  let B := ownerBox k
  let u := logPrimeMeshHi 0 1 m k.2.1
  let v := logPrimeMeshHi 0 1 m k.2.2
  have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n k.1
  have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n k.1 3
  have hc : wholeBoxEligibleTest wPolicy B = true := by
    rw [← hp]
    exact (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate B h.tag).2
  obtain ⟨hlo,hhi,ha⟩ := wholeCell_marked_upper_bounds h
  obtain ⟨hv0,hva,hvlate,hcubes⟩ := wholeCell_residual_upper_data h
  rw [hp] at hpad hrw hk
  have hhi' : ∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding wPolicy B eta :=
    fun i => (hhi i).trans (add_le_add_left hpad _)
  have hcubes' : ∀ i : Fin r, Even i.val →
      PresievedRoughSlotAffineGates.cube v i <
        (physicalResidual wPolicy B eta : ℝ) + roughWidth r m := by
    intro i hi
    have hh := hcubes i hi
    change PresievedRoughSlotAffineGates.cube v i <
      (physicalResidual (ownerPolicy k) B eta : ℝ) + roughWidth r m at hh
    rw [hp] at hh
    exact hh
  have hm := OriginalWWholeRealAssignment.actual_W_whole_real_monomials
    hN B eta hv hw hc heta u hlo hhi' (upper_endpoint_nonneg _ 2)
    (ha (by decide : (0:Fin 4)<1)).le (ha (by decide : (2:Fin 4)<3)).le
    v hv0 hva hvlate hrw hcubes' A hA hAupper hk0 hk
  dsimp only
  rw [occurrenceGroups, if_pos hp]
  exact hm

#print axioms W_wholeCell_endpoint_monomials
#print axioms selected_wholeCell_endpoint_capacities
#print axioms upper_endpoint_nonneg
#print axioms upper_endpoint_strictAnti
#print axioms cube_upper_le_lower_add_width
#print axioms inner_upper_cubes
#print axioms wholeCell_marked_upper_bounds
#print axioms wholeCell_residual_upper_data
end
end ImbalancedChen.P5Z.F043V4WholeCellEndpointReserve
