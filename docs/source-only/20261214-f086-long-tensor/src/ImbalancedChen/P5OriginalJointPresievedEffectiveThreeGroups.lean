import ImbalancedChen.P5OriginalJointPresievedEffectiveBetaSupport

/-! F086 V4: effective support and uniform geometric capacity on the
SAME three gamma functions of the actual ALL16 computed tensor.
SOURCE ONLY / UNCOMPILED. No F043 analytic estimate or licence is assumed
to follow from the upper-endpoint monomials. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators Topology
open ActualInnerPerLabelGamma SameWholeAssignmentPerLabel
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment
open All16ComputedMarkedTensorBudget
open PresievedRoughGateMeshReserve PresievedRoughSlotAffineGates
open SelectedRealWholeAtomGroups OriginalNearCapRealEndpointGeometry
open U1011OriginalSixteenNearCapBoxProfiles

/-- A nonzero prime gamma recovers its own actual ordered product fibre. -/
theorem primeGamma_nonzero_mem_support {ι : Type*} [DecidableEq ι]
    (B : ι→Finset ℕ) (word : List ι) {q : ℕ}
    (hq : gamma B word q≠0) :
    q∈support B word := by
  by_contra h
  have he : (actualPrimeSlotBox B word).filter (fun ps => ps.prod=q)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ps hps
    obtain ⟨hp,heq⟩ := Finset.mem_filter.mp hps
    exact h (Finset.mem_image.mpr ⟨ps,hp,heq⟩)
  apply hq
  simp [gamma,actualPrimeTupleCoefficient,he]

/-- Every product in a prime-group carrier is positive, including the
empty word (whose product is one). -/
theorem actual_prime_group_support_pos (N m : ℕ)
    (word : List (Fin (m+1))) {q : ℕ}
    (hq : q∈support (commonAlphabet N m) word) : 0<q := by
  obtain ⟨ps,hps,rfl⟩ := Finset.mem_image.mp hq
  apply List.prod_pos
  exact actualPrimeSlotBox_forall _ word (fun p=>0<p)
    (fun i hi p hp => (mem_roughPrimeFinset.mp
      (ActualInnerMeshSeparatedGamma.mesh_prime_rough hp)).2.1.pos) ps hps

/-- Transport the three actual occurrence endpoint products to the
exact label lists used by gamma, with no alternative allocation. -/
theorem computedEndpointFactors_eq_label_products {n N m r : ℕ}
    (eta : ℚ) (A : ℝ) (k : Key n m r) :
    let g := labelGroups n N m r eta A k
    computedEndpointFactors N eta A k =
      ((g.1.map (labelUpper N m)).prod,
       (g.2.1.map (labelUpper N m)).prod,
       (g.2.2.map (labelUpper N m)).prod) := by
  have hw (i : Fin 4 ⊕ Fin r) :
      weight N (logPrimeMeshHi 0 1 m k.2.1)
        (logPrimeMeshHi 0 1 m k.2.2) i =
      labelUpper N m (occurrenceLabels k.2.1 k.2.2 i) := by
    cases i <;> rfl
  simp only [computedEndpointFactors,labelGroups,List.map_map,Function.comp_def]
  simp_rw [← hw]

/-- The actual first and second gamma functions are supported on
positive integers within the corresponding real endpoint products. -/
theorem actual_first_two_effective_support {n N m r : ℕ}
    (eta : ℚ) (A : ℝ) (k : Key n m r) :
    let g := labelGroups n N m r eta A k
    let abc := computedEndpointFactors N eta A k
    (∀ q, gamma (commonAlphabet N m) g.1 q≠0 →
      0<q ∧ (q:ℝ)≤abc.1) ∧
    (∀ q, gamma (commonAlphabet N m) g.2.1 q≠0 →
      0<q ∧ (q:ℝ)≤abc.2.1) := by
  dsimp only
  rw [computedEndpointFactors_eq_label_products eta A k]
  constructor
  · intro q hq
    have hmem := primeGamma_nonzero_mem_support _ _ hq
    exact ⟨actual_prime_group_support_pos N m _ hmem,
      actual_group_support_upper N m _ hmem⟩
  · intro q hq
    have hmem := primeGamma_nonzero_mem_support _ _ hq
    exact ⟨actual_prime_group_support_pos N m _ hmem,
      actual_group_support_upper N m _ hmem⟩

/-- The third gamma's nonzero support has the original beta witness,
hence positive physical modulus. This includes rank zero. -/
theorem actual_third_effective_support {n N m r : ℕ}
    {eta : ℚ} {rho B A : ℝ} {M : Set (ℝ×ℝ)} {k : Key n m r}
    (hN : 1<N) (hk : k∈certifiedKeys n m r eta rho M) :
    let g := labelGroups n N m r eta A k
    ∀ q, attachedGamma (commonAlphabet N m) g.2.2
      N (cellCap n N eta k.1) r ((N:ℝ)^rho) B q≠0 →
      0<q ∧ (q:ℝ)≤B*(computedEndpointFactors N eta A k).2.2 := by
  dsimp only
  intro q hq
  let g := labelGroups n N m r eta A k
  have hpart := labelGroups_partition n N m r eta A k
  have hw (i : Fin (m+1)) (hi : i∈g.2.2) (p : ℕ)
      (hp : p∈commonAlphabet N m i) : (N:ℝ)^rho≤p := by
    apply whole_label_rough_lower hN (Finset.mem_filter.mp hk).2.1
      (Finset.mem_filter.mp hk).2.2 _ hp
    exact hpart.mem_iff.mp (List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inr hi))))
  obtain ⟨e,he,d,hd,heq,hbeta,hgamma⟩ :=
    attachedGamma_nonzero_witness (commonAlphabet N m) g.2.2 N
      (cellCap n N eta k.1) r ((N:ℝ)^rho) B
      (fun i hi p hp => (mem_roughPrimeFinset.mp
        (ActualInnerMeshSeparatedGamma.mesh_prime_rough hp)).2.1) hw hq
  have hepos := (ActualSmallBetaMonomialCost.actual_raw_beta_endpoint hbeta).1
  have hdpos := actual_prime_group_support_pos N m _ hd
  refine ⟨?_,effective_attached_support_upper hN hk hq⟩
  rw [heq]
  exact Nat.mul_pos hepos hdpos

/-- The actual log-four mesh eventually meets the uniform positive
geometry threshold for ALL certified keys at every allowed fixed rank. -/
theorem eventually_logFourMesh_endpoint_width (n R : ℕ) (eta : ℚ)
    (heta : 0<eta) :
    ∀ᶠ N : ℕ in atTop, ∀ r≤R, ∀ {rho : ℝ} {M : Set (ℝ×ℝ)}
      {k : Key n (logFourMesh N) r},
      k∈certifiedKeys n (logFourMesh N) r eta rho M →
      logPrimeMeshStep 0 1 (logFourMesh N)≤
        endpointPadding (ownerPolicy k) (ownerBox k) eta ∧
      roughEndpointWidth r (logFourMesh N)≤(delta (ownerPolicy k) (ownerBox k) eta:ℝ) := by
  obtain ⟨d,hd,hwidth⟩ := exists_uniform_endpoint_width n R eta heta
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (max 1 (1/d)))]
    with N hN
  have hL : 1≤Real.log (N:ℝ) := (le_max_left _ _).trans hN
  have hLd : 1/d≤Real.log (N:ℝ) := (le_max_right _ _).trans hN
  have hL4 : Real.log (N:ℝ)≤(Real.log (N:ℝ))^4 := by
    simpa using (pow_le_pow_right₀ hL (show (1:ℕ)≤4 by omega))
  have hrec : 1/(Real.log (N:ℝ))^4≤d := by
    have hpos : 0<Real.log (N:ℝ) := by linarith
    have h1 := (div_le_iff₀ hd).mp hLd
    apply (div_le_iff₀ (pow_pos hpos _)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hL4 hd.le]
  have hthin := (logFourMesh_width_and_size hL).1
  have hs : logPrimeMeshStep 0 1 (logFourMesh N)≤d :=
    hthin.trans hrec
  intro r hr rho M k hk
  exact hwidth (logFourMesh N) hs r hr hk

/-- One interface for the exact gamma functions: unit coefficients and
effective physical support. This is NOT the full F043 analytic query
licence; in particular it does not prove SW or any HB window condition. -/
theorem actual_three_gamma_effective_profile {n N m r : ℕ}
    {eta : ℚ} {rho B A : ℝ} {M : Set (ℝ×ℝ)} {k : Key n m r}
    (hN : 1<N) (hk : k∈certifiedKeys n m r eta rho M) :
    let g := labelGroups n N m r eta A k
    let abc := computedEndpointFactors N eta A k
    let f1 := gamma (commonAlphabet N m) g.1
    let f2 := gamma (commonAlphabet N m) g.2.1
    let f3 := attachedGamma (commonAlphabet N m) g.2.2
      N (cellCap n N eta k.1) r ((N:ℝ)^rho) B
    (∀ q, |f1 q|≤1) ∧ (∀ q, |f2 q|≤1) ∧ (∀ q, |f3 q|≤1) ∧
    (∀ q, f1 q≠0 → 0<q ∧ (q:ℝ)≤abc.1) ∧
    (∀ q, f2 q≠0 → 0<q ∧ (q:ℝ)≤abc.2.1) ∧
    (∀ q, f3 q≠0 → 0<q ∧ (q:ℝ)≤B*abc.2.2) := by
  obtain ⟨h1,h2,h3⟩ := computed_gamma_one_bounds (B:=B) hN hk A
  obtain ⟨s1,s2⟩ := actual_first_two_effective_support (N:=N) eta A k
  exact ⟨h1,h2,h3,s1,s2,actual_third_effective_support hN hk⟩

/-- The same uniform positive mesh threshold supplies both original
branches with one common numerical margin. This is an endpoint
certificate only: A is the original query parameter, and still needs
to be bound by the F043 analytic caller. -/
theorem eventually_actual_three_group_endpoint_capacity
    (n R : ℕ) (eta : ℚ) (nu epsilon : ℝ)
    (heta : 0<eta) (hnu : 0<nu)
    (he : epsilon<analyticBetaMax n eta nu) :
    ∀ᶠ N : ℕ in atTop, ∀ r≤R,
      ∀ {rho : ℝ} {M : Set (ℝ×ℝ)} {k : Key n (logFourMesh N) r},
      k∈certifiedKeys n (logFourMesh N) r eta rho M →
      ∀ A : ℝ, (N:ℝ)^(commonAnalyticKappa n eta)≤A →
        A≤(N:ℝ)^(1/3-commonAnalyticKappa n eta/2) →
      let abc := computedEndpointFactors N eta A k
      let C := (N:ℝ)^(nu*epsilon)*abc.2.2
      let κ := commonAnalyticKappa n eta
      abc.1≤A ∧ A^2*abc.2.1*C^2≤(N:ℝ)^(1-κ) ∧
        (N:ℝ)^(7*(1+3*κ)/32)*A*abc.1*abc.2.1^5*C^2≤(N:ℝ)^(2-κ) ∧
        (A*C/abc.2.1)^(7/16:ℝ)*A*abc.1*abc.2.1^5*C^2≤(N:ℝ)^(2-κ/2) := by
  filter_upwards [eventually_logFourMesh_endpoint_width n R eta heta,
    eventually_gt_atTop (1:ℕ)] with N hw hN
  intro r hr rho M k hk A hAl hAu
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  obtain ⟨hpad,hrough⟩ := hw r hr hk
  obtain ⟨hk0,hκ⟩ := certified_key_common_margin heta hk
  obtain ⟨hleft,hm⟩ := actual_computed_full_beta_monomials hN heta hnu he hk hpad hrough hAl hAu
  refine ⟨hleft,?_⟩
  by_cases hW : ownerPolicy k=U1011OriginalSixteenPolicyBank.wPolicy
  · rw [if_pos hW] at hm
    exact ⟨hm.1.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)),
      hm.2.1.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)),
      hm.2.2.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith))⟩
  · rw [if_neg hW] at hm
    exact hm

#print axioms eventually_actual_three_group_endpoint_capacity

#print axioms primeGamma_nonzero_mem_support
#print axioms actual_prime_group_support_pos
#print axioms computedEndpointFactors_eq_label_products
#print axioms actual_first_two_effective_support
#print axioms actual_third_effective_support
#print axioms eventually_logFourMesh_endpoint_width
#print axioms actual_three_gamma_effective_profile
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
