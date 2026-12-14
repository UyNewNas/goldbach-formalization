import ImbalancedChen.F043V4UniformMeshWidth
import ImbalancedChen.P5OriginalOrdinaryWholeAtomMonomials
import ImbalancedChen.P5ActualSmallBetaMonomialCost

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE.
Pay the common beta at its uniform upper endpoint N^epsilon, not just
one observed e. The selected and W programs retain their actual key,
A, endpoint factors and run levels. No analytic PP licence follows
until the actual attached gamma support and original supplier are bound.
-/
namespace ImbalancedChen.P5Z.F043V4WholeCellBetaCapacity
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles OriginalNearCapRealEndpointGeometry
open PresievedRoughGateMeshReserve All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment F043V4WholeCellEndpointReserve

def cellFactors (n N m r : ℕ) (eta : ℚ) (A : ℝ) (k : Key n m r) : ℝ × ℝ × ℝ :=
  let g := occurrenceGroups n N m r eta A k
  let w := SelectedRealWholeAtomGroups.weight N
    (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2)
  ((g.1.map w).prod, (g.2.1.map w).prod, (g.2.2.map w).prod)

theorem cellFactors_positive {n N m r : ℕ} (hN : 1 < N)
    (eta : ℚ) (A : ℝ) (k : Key n m r) :
    0 < (cellFactors n N m r eta A k).1 ∧
      0 < (cellFactors n N m r eta A k).2.1 ∧
      0 < (cellFactors n N m r eta A k).2.2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans hN)
  let w := SelectedRealWholeAtomGroups.weight N
    (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2)
  have hp (l : List (Fin 4 ⊕ Fin r)) : 0 < (l.map w).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact Real.rpow_pos_of_pos hn _
  exact ⟨hp _, hp _, hp _⟩

/-- The original ordinary15 monomials, for the actual computed groups
of this certified WholeCell, with the same original query interval. -/
theorem selected_wholeCell_endpoint_monomials {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho : ℝ} {M : Set (ℝ × ℝ)}
    {k : Key n m r} (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    (hp : (ownerPolicy k).val < 15) {kappa A : ℝ} (hk0 : 0 < kappa)
    (hk : kappa ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)/64)
    (hAlower : (N:ℝ)^kappa ≤ A) (hAupper : A ≤ (N:ℝ)^(1/3-kappa/2))
    (hpad : fineStep m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta)
    (hrw : roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)) :
    let abc := cellFactors n N m r eta A k
    abc.1 ≤ A ∧
      A^2*abc.2.1*abc.2.2^2 ≤ (N:ℝ)^(1-3*kappa/2) ∧
      (N:ℝ)^(7*(1+3*kappa)/32)*A*abc.1*abc.2.1^5*abc.2.2^2 ≤
        (N:ℝ)^(2-3*kappa/2) ∧
      (A*abc.2.2/abc.2.1)^(7/16:ℝ)*A*abc.1*abc.2.1^5*abc.2.2^2 ≤
        (N:ℝ)^(2-kappa) := by
  let B := ownerBox k
  let p := ownerPolicy k
  let u := logPrimeMeshHi 0 1 m k.2.1
  let v := logPrimeMeshHi 0 1 m k.2.2
  have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n k.1
  have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n k.1 3
  have hc : wholeBoxEligibleTest p B = true :=
    (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate B h.tag).2
  obtain ⟨hlo,hhi,ha⟩ := wholeCell_marked_upper_bounds h
  obtain ⟨hv0,hva,hvlate,hcubes⟩ := wholeCell_residual_upper_data h
  have hhi' : ∀ i, u i ≤ (B.hi i : ℝ) + endpointPadding p B eta :=
    fun i => (hhi i).trans (add_le_add_left hpad _)
  have hnW : ownerPolicy k ≠ wPolicy := by
    intro he
    rw [he] at hp
    exact (by decide : ¬ wPolicy.val < 15) hp
  have hm := OriginalOrdinaryWholeAtomMonomials.actual_ordinary_whole_atom_monomials
    hN p hp B eta hv hw hc heta u hlo hhi' v hv0 hva hrw hcubes hk0 hk hAlower hAupper
  simpa only [cellFactors, occurrenceGroups, if_neg hnW,
    OriginalOrdinaryWholeAtomMonomials.endpointFactors, runLevel] using hm

/-- Uniform third-group endpoint payment for all nonzero beta values,
using B itself as the upper bound. This does not depend on any e. -/
theorem selected_wholeCell_beta_envelope {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho : ℝ} {M : Set (ℝ × ℝ)}
    {k : Key n m r} (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    (hp : (ownerPolicy k).val < 15) {kappa A epsilon : ℝ} (hk0 : 0 < kappa)
    (hk : kappa ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)/64)
    (hAlower : (N:ℝ)^kappa ≤ A) (hAupper : A ≤ (N:ℝ)^(1/3-kappa/2))
    (heps : epsilon ≤ kappa/16)
    (hpad : fineStep m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta)
    (hrw : roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)) :
    let abc := cellFactors n N m r eta A k
    let C := (N:ℝ)^epsilon * abc.2.2
    abc.1 ≤ A ∧ A^2*abc.2.1*C^2 ≤ (N:ℝ)^(1-kappa) ∧
      (N:ℝ)^(7*(1+3*kappa)/32)*A*abc.1*abc.2.1^5*C^2 ≤ (N:ℝ)^(2-kappa) ∧
      (A*C/abc.2.1)^(7/16:ℝ)*A*abc.1*abc.2.1^5*C^2 ≤ (N:ℝ)^(2-kappa/2) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hB : 0 < (N:ℝ)^epsilon := Real.rpow_pos_of_pos (zero_lt_one.trans hn) _
  have hAp : 0 < A :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans hn) kappa).trans_le hAlower
  obtain ⟨ha,hb,hc⟩ := cellFactors_positive hN eta A k
  obtain ⟨hl,h1,h2,h3⟩ :=
    selected_wholeCell_endpoint_monomials hN heta h hp hk0 hk hAlower hAupper hpad hrw
  exact ⟨hl, ActualSmallBetaMonomialCost.ordinary_beta_margins hn hk0 heps
    hAp ha hb hc hB le_rfl h1 h2 h3⟩

/-- W uses the actual 15delta/4 second pre-beta margin, rather than
assuming the stronger 4delta margin in the separate helper. -/
theorem W_wholeCell_beta_envelope {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho : ℝ} {M : Set (ℝ × ℝ)}
    {k : Key n m r} (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    (hp : ownerPolicy k = wPolicy) (A : ℝ)
    (hA : 1 ≤ A) (hAupper : A ≤ (N:ℝ)^(1/3:ℝ))
    {kappa epsilon : ℝ} (hk0 : 0 ≤ kappa)
    (hk : kappa ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)/64)
    (heps : epsilon ≤ (delta wPolicy (ownerBox k) eta : ℝ)/4)
    (hpad : fineStep m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta)
    (hrw : roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)) :
    let abc := cellFactors n N m r eta A k
    let C := (N:ℝ)^epsilon * abc.2.2
    let d := (delta wPolicy (ownerBox k) eta : ℝ)
    abc.1 ≤ A ∧ A^2*abc.2.1*C^2 ≤ (N:ℝ)^(1-3*d) ∧
      (N:ℝ)^(7*(1+3*kappa)/32)*A*abc.1*abc.2.1^5*C^2 ≤ (N:ℝ)^(2-3*d) ∧
      (A*C/abc.2.1)^(7/16:ℝ)*A*abc.1*abc.2.1^5*C^2 ≤ (N:ℝ)^(2-4*d) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hB : 0 < (N:ℝ)^epsilon := Real.rpow_pos_of_pos (zero_lt_one.trans hn) _
  let d := (delta wPolicy (ownerBox k) eta : ℝ)
  have hd : 0 < d := by
    have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n k.1
    have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n k.1 3
    have hc : wholeBoxEligibleTest wPolicy (ownerBox k) = true := by
      rw [← hp]
      exact (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate (ownerBox k) h.tag).2
    exact_mod_cast (rational_parameters wPolicy (ownerBox k) eta hv hw hc heta).2.2.1
  obtain ⟨ha,hb,hc⟩ := cellFactors_positive hN eta A k
  obtain ⟨hl,h1,h2,h3⟩ :=
    W_wholeCell_endpoint_monomials hN heta h hp A hA hAupper hpad hrw hk0 hk
  have h1' : A^2*(cellFactors n N m r eta A k).2.1*(cellFactors n N m r eta A k).2.2^2 ≤
      (N:ℝ)^(1-4*d) := h1
  have h2' : (N:ℝ)^(7*(1+3*kappa)/32)*A*(cellFactors n N m r eta A k).1*
      (cellFactors n N m r eta A k).2.1^5*(cellFactors n N m r eta A k).2.2^2 ≤
      (N:ℝ)^(2-15*d/4) := h2
  have h3' : (A*(cellFactors n N m r eta A k).2.2/(cellFactors n N m r eta A k).2.1)^(7/16:ℝ)*
      A*(cellFactors n N m r eta A k).1*(cellFactors n N m r eta A k).2.1^5*
      (cellFactors n N m r eta A k).2.2^2 ≤ (N:ℝ)^(2-39*d/8) := h3
  obtain ⟨j1,j2,j3⟩ := ActualSmallBetaMonomialCost.third_factor_beta_cost hn
    (zero_lt_one.trans_le hA) ha hb hc hB le_rfl h1' h2' h3'
  exact ⟨hl, j1.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)),
    j2.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)),
    j3.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith))⟩

#print axioms cellFactors_positive
#print axioms selected_wholeCell_endpoint_monomials
#print axioms selected_wholeCell_beta_envelope
#print axioms W_wholeCell_beta_envelope
end
end ImbalancedChen.P5Z.F043V4WholeCellBetaCapacity
