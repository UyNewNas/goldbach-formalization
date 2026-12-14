import ImbalancedChen.F043V4WholeCellBetaCapacity
import ImbalancedChen.P5All16ComputedMarkedTensorBudget

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE, not kernel accepted.
Transport endpoint factors to exactly the three gamma functions in the
historical computed tensor. The displayed attachedSupport can contain
zero-beta terms; the upper endpoint is asserted only on nonzero gamma.
No replacement of the original tensor or arithmetic test.
-/
namespace ImbalancedChen.P5Z.F043V4AttachedGammaSupport
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment ActualInnerPerLabelGamma
open SameWholeAssignmentPerLabel F043V4WholeCellBetaCapacity
open ActualAll16UnrestrictedResidualConvolution

def labelEndpoint (N m : ℕ) (i : Fin (m+1)) : ℝ :=
  (N:ℝ)^logPrimeMeshPoint 0 1 m (i.val+1)

theorem commonAlphabet_le_endpoint (N m : ℕ) (i : Fin (m+1))
    {p : ℕ} (hp : p ∈ commonAlphabet N m i) :
    (p:ℝ) ≤ labelEndpoint N m i :=
  (Finset.mem_filter.mp hp).2.2.le

/-- Compare the complete actual tuple product, including the empty word,
with the product of its own real label endpoints. -/
theorem box_product_le_endpoint (N m : ℕ) (J : List (Fin (m+1)))
    (ps : List ℕ) (hp : ps ∈ actualPrimeSlotBox (commonAlphabet N m) J) :
    (ps.prod:ℝ) ≤ (J.map (labelEndpoint N m)).prod := by
  induction J generalizing ps with
  | nil =>
    have he : ps = [] := by simpa [actualPrimeSlotBox] using hp
    simp [he]
  | cons i J ih =>
    obtain ⟨⟨p,qs⟩,hmem,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpi,hqs⟩ := Finset.mem_product.mp hmem
    simp only [List.prod_cons, Nat.cast_mul, List.map_cons]
    exact mul_le_mul (commonAlphabet_le_endpoint N m i hpi)
      (ih qs hqs) (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)

theorem support_le_endpoint (N m : ℕ) (J : List (Fin (m+1)))
    {q : ℕ} (hq : q ∈ support (commonAlphabet N m) J) :
    (q:ℝ) ≤ (J.map (labelEndpoint N m)).prod := by
  obtain ⟨ps,hps,rfl⟩ := Finset.mem_image.mp hq
  exact box_product_le_endpoint N m J ps hps

theorem gamma_zero_off_support (N m : ℕ) (J : List (Fin (m+1)))
    {q : ℕ} (hq : q ∉ support (commonAlphabet N m) J) :
    gamma (commonAlphabet N m) J q = 0 := by
  have he : (actualPrimeSlotBox (commonAlphabet N m) J).filter
      (fun ps => ps.prod = q) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ps hp
    exact hq (Finset.mem_image.mpr ⟨ps,(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2⟩)
  simp [gamma, actualPrimeTupleCoefficient, he]

/-- The actual computed occurrence endpoints coincide with the
endpoints of the corresponding labels, before any prime is chosen. -/
theorem occurrence_weight_eq_labelEndpoint {n m r : ℕ} (N : ℕ)
    (k : Key n m r) (i : Fin 4 ⊕ Fin r) :
    SelectedRealWholeAtomGroups.weight N
      (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2) i =
        labelEndpoint N m (occurrenceLabels k.2.1 k.2.2 i) := by
  cases i <;> rfl

theorem computed_label_endpoint_products (n N m r : ℕ) (eta : ℚ)
    (A : ℝ) (k : Key n m r) :
    let g := labelGroups n N m r eta A k
    let abc := cellFactors n N m r eta A k
    (g.1.map (labelEndpoint N m)).prod = abc.1 ∧
      (g.2.1.map (labelEndpoint N m)).prod = abc.2.1 ∧
      (g.2.2.map (labelEndpoint N m)).prod = abc.2.2 := by
  have he (l : List (Fin 4 ⊕ Fin r)) :
      ((l.map (occurrenceLabels k.2.1 k.2.2)).map (labelEndpoint N m)).prod =
        (l.map (SelectedRealWholeAtomGroups.weight N
          (logPrimeMeshHi 0 1 m k.2.1) (logPrimeMeshHi 0 1 m k.2.2))).prod := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact (occurrence_weight_eq_labelEndpoint N k i).symm
  exact ⟨he _,he _,he _⟩

/-- A nonzero attached coefficient has a genuine nonzero beta witness.
The full displayed support is not restricted to e < B. -/
theorem attached_nonzero_le_endpoint {N cap m r q : ℕ}
    (J : List (Fin (m+1))) (w B : ℝ) (hB : 0 ≤ B)
    (hprime : ∀ i ∈ J, ∀ p ∈ commonAlphabet N m i, Nat.Prime p)
    (hlower : ∀ i ∈ J, ∀ p ∈ commonAlphabet N m i, w ≤ (p:ℝ))
    (hq : attachedGamma (commonAlphabet N m) J N cap r w B q ≠ 0) :
    (q:ℝ) ≤ B * (J.map (labelEndpoint N m)).prod := by
  have hmem : q ∈ attachedSupport (commonAlphabet N m) J N cap w := by
    by_contra hn
    exact hq (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hn)
  obtain ⟨⟨e,d⟩,hed,rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨he,hd⟩ := Finset.mem_product.mp hed
  have hval : attachedGamma (commonAlphabet N m) J N cap r w B (e*d) =
      gamma (commonAlphabet N m) J d * rawBetaWeight N cap r w B e := by
    unfold attachedGamma
    rw [smallRoughRho_mul
      (fun e he => actualSmallRosserSupport_smallPrimeSupportedAt N cap w he)
      (fun d hd => support_rough (commonAlphabet N m) J w hprime hlower hd)
      (gamma (commonAlphabet N m) J) _ _ he hd]
    simp only [smallRoughPairCoefficient, signAttachedCoefficient, ite_self]
  have hbeta : rawBetaWeight N cap r w B e ≠ 0 := by
    intro hz
    exact hq (by rw [hval,hz,mul_zero])
  have heB := (ActualSmallBetaMonomialCost.actual_raw_beta_endpoint hbeta).2.le
  rw [Nat.cast_mul]
  exact mul_le_mul heB (support_le_endpoint N m J hd) (Nat.cast_nonneg _) hB

/-- SAME computed gamma coefficients: global one-bounds and bounds on
their nonzero support, with the uniform B factor only on group3. -/
theorem computed_gamma_support_and_bounds {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} {rho B : ℝ} {M : Set (ℝ × ℝ)} {k : Key n m r}
    (hk : k ∈ certifiedKeys n m r eta rho M) (hB : 0 ≤ B) (A : ℝ) :
    let out := labelGroups n N m r eta A k
    let abc := cellFactors n N m r eta A k
    (∀ x, |gamma (commonAlphabet N m) out.1 x| ≤ 1 ∧
      (gamma (commonAlphabet N m) out.1 x ≠ 0 → (x:ℝ) ≤ abc.1)) ∧
    (∀ y, |gamma (commonAlphabet N m) out.2.1 y| ≤ 1 ∧
      (gamma (commonAlphabet N m) out.2.1 y ≠ 0 → (y:ℝ) ≤ abc.2.1)) ∧
    (∀ z, |attachedGamma (commonAlphabet N m) out.2.2 N
      (cellCap n N eta k.1) r ((N:ℝ)^rho) B z| ≤ 1 ∧
      (attachedGamma (commonAlphabet N m) out.2.2 N
      (cellCap n N eta k.1) r ((N:ℝ)^rho) B z ≠ 0 → (z:ℝ) ≤ B*abc.2.2)) := by
  let out := labelGroups n N m r eta A k
  obtain ⟨h1,h2,h3⟩ := All16ComputedMarkedTensorBudget.computed_gamma_one_bounds
    (B := B) hN hk A
  obtain ⟨ha,hb,hc⟩ := computed_label_endpoint_products n N m r eta A k
  have hgeom := (Finset.mem_filter.mp hk).2
  have hsub : ∀ i ∈ out.2.2, i ∈ fullWord k.2.1 k.2.2 := by
    intro i hi
    apply (labelGroups_partition n N m r eta A k).mem_iff.mp
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hi)))
  refine ⟨?_,?_,?_⟩
  · intro x
    refine ⟨h1 x,fun hn => ?_⟩
    rw [← ha]
    apply support_le_endpoint N m out.1
    by_contra hnot
    exact hn (gamma_zero_off_support N m out.1 hnot)
  · intro y
    refine ⟨h2 y,fun hn => ?_⟩
    rw [← hb]
    apply support_le_endpoint N m out.2.1
    by_contra hnot
    exact hn (gamma_zero_off_support N m out.2.1 hnot)
  · intro z
    refine ⟨h3 z,fun hn => ?_⟩
    rw [← hc]
    exact attached_nonzero_le_endpoint out.2.2 ((N:ℝ)^rho) B hB
      (fun i hi p hp => (mem_roughPrimeFinset.mp (Finset.mem_filter.mp hp).1).2.1)
      (fun i hi p hp => whole_label_rough_lower hN hgeom.1 hgeom.2 (hsub i hi) hp) hn

/-- Restrict only zero summands of the SAME historical tensor.
All three finite carriers retain every nonzero value; the third
cut uses the original attached-beta endpoint. -/
theorem computed_tensor_eq_endpoint_filtered {n N m r : ℕ}
    (hN : 1 < N) {eta : ℚ} {rho B : ℝ} {M : Set (ℝ × ℝ)}
    {k : Key n m r} (hk : k ∈ certifiedKeys n m r eta rho M)
    (hB : 0 ≤ B) (A : ℝ) (F : ℕ → ℝ) :
    let out := labelGroups n N m r eta A k
    let abc := cellFactors n N m r eta A k
    All16ComputedMarkedTensorBudget.tensor n N m r eta rho B A k F =
      ∑ x ∈ (support (commonAlphabet N m) out.1).filter (fun x => (x:ℝ) ≤ abc.1),
        ∑ y ∈ (support (commonAlphabet N m) out.2.1).filter (fun y => (y:ℝ) ≤ abc.2.1),
          ∑ z ∈ (attachedSupport (commonAlphabet N m) out.2.2 N
            (cellCap n N eta k.1) ((N:ℝ)^rho)).filter (fun z => (z:ℝ) ≤ B*abc.2.2),
              gamma (commonAlphabet N m) out.1 x *
              gamma (commonAlphabet N m) out.2.1 y *
              attachedGamma (commonAlphabet N m) out.2.2 N
                (cellCap n N eta k.1) r ((N:ℝ)^rho) B z * F (x*y*z) := by
  let out := labelGroups n N m r eta A k
  let abc := cellFactors n N m r eta A k
  obtain ⟨h1,h2,h3⟩ := computed_gamma_support_and_bounds hN hk hB A
  have hx : ∀ x : ℕ, ¬ (x:ℝ) ≤ abc.1 → gamma (commonAlphabet N m) out.1 x = 0 := by
    intro x hx
    by_contra hn
    exact hx ((h1 x).2 hn)
  have hy : ∀ y : ℕ, ¬ (y:ℝ) ≤ abc.2.1 → gamma (commonAlphabet N m) out.2.1 y = 0 := by
    intro y hy
    by_contra hn
    exact hy ((h2 y).2 hn)
  have hz : ∀ z : ℕ, ¬ (z:ℝ) ≤ B*abc.2.2 →
      attachedGamma (commonAlphabet N m) out.2.2 N
        (cellCap n N eta k.1) r ((N:ℝ)^rho) B z = 0 := by
    intro z hz
    by_contra hn
    exact hz ((h3 z).2 hn)
  dsimp only
  unfold All16ComputedMarkedTensorBudget.tensor
  dsimp only
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hxm
  by_cases hxp : (x:ℝ) ≤ abc.1
  · simp only [if_pos hxp]
    apply Finset.sum_congr rfl
    intro y hym
    by_cases hyp : (y:ℝ) ≤ abc.2.1
    · simp only [if_pos hyp]
      apply Finset.sum_congr rfl
      intro z hzm
      by_cases hzp : (z:ℝ) ≤ B*abc.2.2
      · simp [hzp]
      · simp [hzp, hz z hzp]
    · simp [hyp, hy y hyp]
  · simp [hxp, hx x hxp]

#print axioms computed_tensor_eq_endpoint_filtered
#print axioms commonAlphabet_le_endpoint
#print axioms box_product_le_endpoint
#print axioms support_le_endpoint
#print axioms gamma_zero_off_support
#print axioms occurrence_weight_eq_labelEndpoint
#print axioms computed_label_endpoint_products
#print axioms attached_nonzero_le_endpoint
#print axioms computed_gamma_support_and_bounds
end
end ImbalancedChen.P5Z.F043V4AttachedGammaSupport
