import ImbalancedChen.P5OriginalJointPresievedComputedCapacity

/-! F086 V4: effective beta support of the actual attached gamma.
A displayed support element can have zero beta coefficient. Recover a
nonzero beta witness before using the common beta cap. SOURCE ONLY. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical
open scoped BigOperators
open ActualInnerPerLabelGamma SameWholeAssignmentPerLabel
open ActualAll16UnrestrictedResidualConvolution
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment
open PresievedRoughGateMeshReserve PresievedRoughSlotAffineGates
open SelectedRealWholeAtomGroups

/-- From the exact attached pushforward, every nonzero gamma has a
genuine nonzero small beta witness. No positivity or no-cancellation
hypothesis is used. -/
theorem attachedGamma_nonzero_witness {ι : Type*} [DecidableEq ι]
    (B : ι→Finset ℕ) (word : List ι) (N cap r : ℕ) (w L : ℝ)
    (hp : ∀ i∈word, ∀ p∈B i, Nat.Prime p)
    (hw : ∀ i∈word, ∀ p∈B i, w≤(p:ℝ))
    {q : ℕ} (hq : attachedGamma B word N cap r w L q ≠ 0) :
    ∃ e∈actualSmallRosserSupport N cap w, ∃ d∈support B word,
      q=e*d ∧ rawBetaWeight N cap r w L e≠0 ∧ gamma B word d≠0 := by
  have hmem : q∈attachedSupport B word N cap w := by
    by_contra h
    apply hq
    rw [attachedGamma,smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ h]
  let F : ℕ→ℝ := fun x => if x=q then 1 else 0
  have hs := attached_fullq_sum B word N cap r w L hp hw F
  have hleft : (∑ x∈attachedSupport B word N cap w,
      attachedGamma B word N cap r w L x * F x) =
      attachedGamma B word N cap r w L q := by
    rw [Finset.sum_eq_single q]
    · simp [F]
    · intro x hx hne
      simp [F,hne]
    · exact fun h => (h hmem).elim
  rw [hleft] at hs
  by_contra h
  apply hq
  rw [hs]
  apply Finset.sum_eq_zero
  intro e he
  apply Finset.sum_eq_zero
  intro d hd
  by_cases heq : e*d=q
  · by_cases hb : rawBetaWeight N cap r w L e=0
    · simp [hb]
    · have hg : gamma B word d=0 := by
        by_contra hg
        exact h ⟨e,he,d,hd,heq.symm,hb,hg⟩
      simp [hg]
  · simp [F,heq]

/-- Exact cap on a Cartesian prime product using its ordered label list.
No assumption of distinct labels is needed for this numerical bound. -/
theorem primeSlotBox_prod_le {ι : Type*} (B : ι→Finset ℕ) (U : ι→ℝ)
    (word : List ι) (hU : ∀ i, 0≤U i)
    (hsize : ∀ i, ∀ p∈B i, (p:ℝ)≤U i)
    (ps : List ℕ) (hps : ps∈actualPrimeSlotBox B word) :
    (ps.prod:ℝ)≤(word.map U).prod := by
  induction word generalizing ps with
  | nil =>
    have hnil : ps=[] := by simpa [actualPrimeSlotBox] using hps
    subst ps
    simp
  | cons i word ih =>
    obtain ⟨⟨p,qs⟩,hm,rfl⟩ := Finset.mem_image.mp hps
    obtain ⟨hp,hqs⟩ := Finset.mem_product.mp hm
    simp only [List.prod_cons,Nat.cast_mul,List.map_cons]
    exact mul_le_mul (hsize i p hp) (ih qs hqs)
      (Nat.cast_nonneg _) (hU i)

/-- Real upper endpoint of a label, on the same literal unit mesh. -/
def labelUpper (N m : ℕ) (i : Fin (m+1)) : ℝ :=
  (N:ℝ)^logPrimeMeshPoint 0 1 m (i.val+1)

theorem commonAlphabet_upper {N m : ℕ} (i : Fin (m+1))
    {p : ℕ} (hp : p∈commonAlphabet N m i) : (p:ℝ)≤labelUpper N m i :=
  (Finset.mem_filter.mp hp).2.2.le

theorem actual_group_support_upper (N m : ℕ) (word : List (Fin (m+1)))
    {d : ℕ} (hd : d∈support (commonAlphabet N m) word) :
    (d:ℝ)≤(word.map (labelUpper N m)).prod := by
  obtain ⟨ps,hps,rfl⟩ := Finset.mem_image.mp hd
  exact primeSlotBox_prod_le _ _ word
    (fun i => Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (fun i p hp => commonAlphabet_upper i hp) ps hps

/-- The nonzero attached gamma is bounded by the COMPLETE B times the
third prime endpoint product, not by a cap for its displayed carrier. -/
theorem effective_attached_support_upper {n N m r : ℕ} {eta : ℚ}
    {rho B A : ℝ} {M : Set (ℝ×ℝ)} {k : Key n m r}
    (hN : 1<N) (hk : k∈certifiedKeys n m r eta rho M)
    {q : ℕ}
    (hq : attachedGamma (commonAlphabet N m) (labelGroups n N m r eta A k).2.2
      N (cellCap n N eta k.1) r ((N:ℝ)^rho) B q ≠ 0) :
    (q:ℝ)≤B*(computedEndpointFactors N eta A k).2.2 := by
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
  obtain ⟨hepos,heB⟩ := ActualSmallBetaMonomialCost.actual_raw_beta_endpoint hbeta
  have hdU := actual_group_support_upper N m g.2.2 hd
  have hU : (g.2.2.map (labelUpper N m)).prod =
      (computedEndpointFactors N eta A k).2.2 := by
    simp only [g,labelGroups,computedEndpointFactors,List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i hi
    cases i <;> rfl
  rw [hU] at hdU
  have hB : 0≤B := (Nat.cast_nonneg e).trans heB.le
  rw [heq,Nat.cast_mul]
  exact mul_le_mul heB.le hdU (Nat.cast_nonneg d) hB

#print axioms attachedGamma_nonzero_witness
#print axioms primeSlotBox_prod_le
#print axioms actual_group_support_upper
#print axioms effective_attached_support_upper
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
