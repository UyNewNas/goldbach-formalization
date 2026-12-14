import ImbalancedChen.P5OriginalJointPresievedWholeCellGeometry
import ImbalancedChen.P5OriginalOrdinaryWholeAtomMonomials
import ImbalancedChen.P5OriginalWWholeRealAssignment

/-! F086: the same occurrenceGroups used by the actual tensor receives
the original ordinary15/W real endpoint capacity. No new group
allocation is selected. SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Set
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalNearCapRealEndpointGeometry SelectedRealWholeAtomGroups
open PresievedRoughGateMeshReserve PresievedRoughSlotAffineGates
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment
open U1011OriginalFifteenNativeGridCells (gridBox_valid gridBox_lower_positive)

def computedEndpointFactors {n m r : ℕ} (N : ℕ) (eta : ℚ) (A : ℝ)
    (k : Key n m r) : ℝ × ℝ × ℝ :=
  let g := occurrenceGroups n N m r eta A k
  let w := weight N (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2)
  ((g.1.map w).prod,(g.2.1.map w).prod,(g.2.2.map w).prod)

theorem computedEndpointFactors_ordinary {n m r : ℕ} (N : ℕ)
    (eta : ℚ) (A : ℝ) (k : Key n m r) (h : ownerPolicy k≠wPolicy) :
    computedEndpointFactors N eta A k =
      OriginalOrdinaryWholeAtomMonomials.endpointFactors N (ownerPolicy k)
        (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2)
        (runLevel eta k) A := by
  simp only [computedEndpointFactors, occurrenceGroups, if_neg h,
    OriginalOrdinaryWholeAtomMonomials.endpointFactors]

theorem computedEndpointFactors_W {n m r : ℕ} (N : ℕ)
    (eta : ℚ) (A : ℝ) (k : Key n m r) (h : ownerPolicy k=wPolicy) :
    computedEndpointFactors N eta A k =
      OriginalWWholeRealAssignment.endpointFactors N
        (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2)
        (ownerBox k) eta A := by
  simp only [computedEndpointFactors, occurrenceGroups, if_pos h,
    OriginalWWholeRealAssignment.groups, OriginalWWholeRealAssignment.endpointFactors,
    Part3.ActualWThreeCapacityRun.wp]

/-- The selected-cell certificate, not an arithmetic tuple, licenses
both original branches on the very endpoint assignment used by G. -/
theorem actual_computed_prime_endpoint_monomials {n N m r : ℕ}
    {eta : ℚ} {rho : ℝ} {M : Set (ℝ×ℝ)} {k : Key n m r}
    (hN : 1<N) (heta : 0<eta) (hk : k∈certifiedKeys n m r eta rho M)
    (hpad : logPrimeMeshStep 0 1 m≤endpointPadding (ownerPolicy k) (ownerBox k) eta)
    (hrough : roughEndpointWidth r m≤(delta (ownerPolicy k) (ownerBox k) eta:ℝ))
    {kappa A : ℝ} (hk0 : 0<kappa)
    (hκ : kappa≤(delta (ownerPolicy k) (ownerBox k) eta:ℝ)/64)
    (hAl : (N:ℝ)^kappa≤A) (hAu : A≤(N:ℝ)^(1/3-kappa/2)) :
    let abc := computedEndpointFactors N eta A k
    let d := (delta (ownerPolicy k) (ownerBox k) eta:ℝ)
    0<abc.1 ∧ 0<abc.2.1 ∧ 0<abc.2.2 ∧ abc.1≤A ∧
      (if ownerPolicy k=wPolicy then
        A^2*abc.2.1*abc.2.2^2≤(N:ℝ)^(1-4*d) ∧
        (N:ℝ)^(7*(1+3*kappa)/32)*A*abc.1*abc.2.1^5*abc.2.2^2≤(N:ℝ)^(2-15*d/4) ∧
        (A*abc.2.2/abc.2.1)^(7/16:ℝ)*A*abc.1*abc.2.1^5*abc.2.2^2≤(N:ℝ)^(2-39*d/8)
      else
        A^2*abc.2.1*abc.2.2^2≤(N:ℝ)^(1-3*kappa/2) ∧
        (N:ℝ)^(7*(1+3*kappa)/32)*A*abc.1*abc.2.1^5*abc.2.2^2≤(N:ℝ)^(2-3*kappa/2) ∧
        (A*abc.2.2/abc.2.1)^(7/16:ℝ)*A*abc.1*abc.2.1^5*abc.2.2^2≤(N:ℝ)^(2-kappa)) := by
  let p := ownerPolicy k
  let B := ownerBox k
  let u := logPrimeMeshHi 0 1 m k.2.1
  let v := logPrimeMeshHi 0 1 m k.2.2
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hA : 1≤A := (Real.one_le_rpow hn.le hk0.le).trans hAl
  have hAu' : A≤(N:ℝ)^(1/3:ℝ) := hAu.trans
    (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith))
  have hv := gridBox_valid n k.1
  have hw := gridBox_lower_positive n k.1 3
  have ht := (Finset.mem_filter.mp hk).2.1.tag
  have hc := (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate B ht).2
  obtain ⟨hlo,hhi,hanti⟩ := wholeCell_marked_endpoint_bounds hk
  obtain ⟨hv0,hvanti,hcubes,hvlate⟩ := wholeCell_rough_endpoint_bounds hk
  have hhi' : ∀ i, u i≤(B.hi i:ℝ)+endpointPadding p B eta :=
    fun i => (hhi i).trans (add_le_add_left hpad _)
  have hcubes' : ∀ i : Fin r, Even i.val →
      cube v i < (physicalResidual p B eta:ℝ)+roughEndpointWidth r m :=
    hcubes
  by_cases hW : p=wPolicy
  · have hEq := computedEndpointFactors_W N eta A k hW
    rw [hW] at hc hhi' hrough hκ hcubes'
    have hmono := OriginalWWholeRealAssignment.actual_W_whole_real_monomials
      hN B eta hv hw hc heta u hlo hhi' (unitMesh_upper_nonneg k.2.1 2)
      (hanti (by decide : (0:Fin 4)<1)).le (hanti (by decide : (2:Fin 4)<3)).le
      v hv0 hvanti.antitone hvlate hrough hcubes' A hA hAu' hk0.le hκ
    obtain ⟨ha,hb,hcpos⟩ := OriginalWWholeRealAssignment.endpointFactors_positive hN u v B eta A
    change ownerPolicy k=wPolicy at hW
    dsimp only
    rw [hEq,if_pos hW,hW]
    exact ⟨ha,hb,hcpos,hmono.1,hmono.2⟩
  · have hp : p.val<15 := by
      have hp16 := p.isLt
      by_contra hh
      apply hW
      apply Fin.ext
      change p.val=15
      omega
    have hEq := computedEndpointFactors_ordinary N eta A k hW
    have hmono := OriginalOrdinaryWholeAtomMonomials.actual_ordinary_whole_atom_monomials
      hN p hp B eta hv hw hc heta u hlo hhi' v hv0 hvanti.antitone
      hrough hcubes' hk0 hκ hAl hAu
    obtain ⟨ha,hb,hcpos⟩ := OriginalOrdinaryWholeAtomMonomials.endpointFactors_positive
      hN p u v (runLevel eta k) A
    dsimp only
    rw [hEq,if_neg hW]
    exact ⟨ha,hb,hcpos,hmono.1,hmono.2⟩

/-- Both complete real endpoint envelopes, using the actual beta level.
The only remaining numeric choice is the genuine F043 query A,kappa;
this statement does not choose A by inspecting prime tuples. -/
theorem actual_computed_full_beta_monomials {n N m r : ℕ}
    {eta : ℚ} {rho nu epsilon : ℝ} {M : Set (ℝ×ℝ)} {k : Key n m r}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu)
    (he : epsilon<analyticBetaMax n eta nu)
    (hk : k∈certifiedKeys n m r eta rho M)
    (hpad : logPrimeMeshStep 0 1 m≤endpointPadding (ownerPolicy k) (ownerBox k) eta)
    (hrough : roughEndpointWidth r m≤(delta (ownerPolicy k) (ownerBox k) eta:ℝ))
    {A : ℝ}
    (hAl : (N:ℝ)^(commonAnalyticKappa n eta)≤A)
    (hAu : A≤(N:ℝ)^(1/3-commonAnalyticKappa n eta/2)) :
    let abc := computedEndpointFactors N eta A k
    let C := (N:ℝ)^(nu*epsilon)*abc.2.2
    let κ := commonAnalyticKappa n eta
    let d := (delta (ownerPolicy k) (ownerBox k) eta:ℝ)
    abc.1≤A ∧
      (if ownerPolicy k=wPolicy then
        A^2*abc.2.1*C^2≤(N:ℝ)^(1-3*d) ∧
        (N:ℝ)^(7*(1+3*κ)/32)*A*abc.1*abc.2.1^5*C^2≤(N:ℝ)^(2-3*d) ∧
        (A*C/abc.2.1)^(7/16:ℝ)*A*abc.1*abc.2.1^5*C^2≤(N:ℝ)^(2-4*d)
      else
        A^2*abc.2.1*C^2≤(N:ℝ)^(1-κ) ∧
        (N:ℝ)^(7*(1+3*κ)/32)*A*abc.1*abc.2.1^5*C^2≤(N:ℝ)^(2-κ) ∧
        (A*C/abc.2.1)^(7/16:ℝ)*A*abc.1*abc.2.1^5*C^2≤(N:ℝ)^(2-κ/2)) := by
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  obtain ⟨hk0,hκ,hβ,hβW⟩ := certified_key_beta_margins heta hnu he hk
  have hA : 0<A := zero_lt_one.trans_le
    ((Real.one_le_rpow hn.le hk0.le).trans hAl)
  obtain ⟨ha,hb,hc,hleft,hm⟩ :=
    actual_computed_prime_endpoint_monomials hN heta hk hpad hrough hk0 hκ hAl hAu
  refine ⟨hleft,?_⟩
  by_cases hW : ownerPolicy k=wPolicy
  · rw [if_pos hW] at hm ⊢
    exact W_full_beta_envelope hN (by linarith) hβW hA ha hb hc hm.1 hm.2.1 hm.2.2
  · rw [if_neg hW] at hm ⊢
    exact ordinary_full_beta_envelope hN hk0 hβ hA ha hb hc hm.1 hm.2.1 hm.2.2

#print axioms computedEndpointFactors_ordinary
#print axioms computedEndpointFactors_W
#print axioms actual_computed_prime_endpoint_monomials
#print axioms actual_computed_full_beta_monomials
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
