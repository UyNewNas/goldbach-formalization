import ImbalancedChen.P3BAll16ComputedGammaBounds

/-!
Original real support endpoints for the exact three computed factors in
the certified ALL16 F043 signed PP cell, including the common beta cost.
-/

namespace ImbalancedChen.P5Z.All16ComputedWholeWordAssignment
noncomputable section
open Classical Set
open scoped BigOperators
open ImbalancedChen
open All16MarkedCommonFineSource PresievedRoughGateMeshReserve All16MarkedFineScalarBudget
open ActualInnerMeshSeparatedGamma ActualInnerPerLabelGamma
open SameWholeAssignmentPerLabel (support support_rough attachedGamma attachedSupport)
open ImbalancedChen.Part3.MarkedWholeBoxTensor (beta)


def labelUpper (N m : ℕ) (i : Fin (m + 1)) : ℝ :=
  (N : ℝ) ^ logPrimeMeshPoint 0 1 m (i.val + 1)

def labelEndpoint (N m : ℕ) (word : List (Fin (m + 1))) : ℝ :=
  (word.map (labelUpper N m)).prod

/-- Real endpoints, without integer ceiling inflation. -/
theorem prime_box_real_product_le {ι : Type*} (B : ι → Finset ℕ)
    (upper : ι → ℝ) (hupper : ∀ i, 0 ≤ upper i)
    (hsize : ∀ i, ∀ p ∈ B i, (p : ℝ) ≤ upper i) (word : List ι) :
    ∀ ps ∈ actualPrimeSlotBox B word, (ps.prod : ℝ) ≤ (word.map upper).prod := by
  induction word with
  | nil => simp [actualPrimeSlotBox]
  | cons i word ih =>
      intro ps hps
      obtain ⟨⟨p, qs⟩, hpqs, rfl⟩ := Finset.mem_image.mp hps
      obtain ⟨hp, hqs⟩ := Finset.mem_product.mp hpqs
      simp only [List.prod_cons, List.map_cons, Nat.cast_mul]
      exact mul_le_mul (hsize i p hp) (ih qs hqs) (Nat.cast_nonneg _) (hupper i)

theorem common_support_endpoint (N m : ℕ) (word : List (Fin (m + 1)))
    {d : ℕ} (hd : d ∈ support (commonAlphabet N m) word) :
    0 < d ∧ (d : ℝ) ≤ labelEndpoint N m word := by
  obtain ⟨ps, hps, rfl⟩ := Finset.mem_image.mp hd
  have hprime := actualPrimeSlotBox_prime (commonAlphabet N m) word
    (fun i hi p hp => (mem_roughPrimeFinset.mp
      (ActualInnerMeshSeparatedGamma.mesh_prime_rough hp)).2.1) ps hps
  refine ⟨List.prod_pos (fun p hp => (hprime p hp).pos), ?_⟩
  exact prime_box_real_product_le (commonAlphabet N m) (labelUpper N m)
    (fun i => Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (fun i p hp => (Finset.mem_filter.mp hp).2.2.le) word ps hps

theorem actual_raw_beta_endpoint {N cap r e : ℕ} {w B : ℝ}
    (he : beta N cap w B r e ≠ 0) : 0 < e ∧ (e : ℝ) < B := by
  unfold beta at he
  split_ifs at he with hsign
  · have h := actualSmallRosserPlus_active he
    exact ⟨Nat.pos_of_ne_zero h.2.2.1, h.2.1⟩
  · have h := actualSmallRosserMinus_active he
    exact ⟨Nat.pos_of_ne_zero h.2.2.1, h.2.1⟩

/-- Unique small/rough factorization exposes the actual active beta,
rather than using the larger divisor enumeration as a beta support. -/
theorem attached_nonzero_factors {ι : Type*} [DecidableEq ι]
    (B : ι → Finset ℕ) (word : List ι) (N cap r : ℕ) (w L : ℝ)
    (hrough : ∀ d ∈ support B word, RoughPrimeSupportedAt w d)
    {q : ℕ} (hq : attachedGamma B word N cap r w L q ≠ 0) :
    ∃ e ∈ actualSmallRosserSupport N cap w, ∃ d ∈ support B word,
      q = e * d ∧ beta N cap w L r e ≠ 0 := by
  have hmem : q ∈ attachedSupport B word N cap w := by
    by_contra hn
    exact hq (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hn)
  obtain ⟨⟨e, d⟩, hed, hprod⟩ := Finset.mem_image.mp hmem
  obtain ⟨he, hd⟩ := Finset.mem_product.mp hed
  have hvalue := smallRoughRho_mul
    (fun e he => actualSmallRosserSupport_smallPrimeSupportedAt N cap w he)
    hrough (gamma B word) (beta N cap w L r) (beta N cap w L r) he hd
  have hpair : smallRoughPairCoefficient (gamma B word)
      (beta N cap w L r) (beta N cap w L r) (e, d) ≠ 0 := by
    rw [← hvalue, hprod]
    exact hq
  have hnonzero : gamma B word d * beta N cap w L r e ≠ 0 := by
    simpa only [smallRoughPairCoefficient, signAttachedCoefficient, ite_self] using hpair
  exact ⟨e, he, d, hd, hprod.symm, (mul_ne_zero_iff.mp hnonzero).2⟩

/-- All three ORIGINAL normalized coefficients have the real endpoints
of the independent computed assignment. This includes empty groups and
the whole common beta sum. No arithmetic tuple determines the groups. -/
theorem actual_computed_active_support {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} {rho epsilon : ℝ} {M : Set (ℝ × ℝ)}
    (k : Key n m r) (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    (hcut : rho ≤ cellZeta n eta k.1) (A : ℝ) :
    let g := labelGroups n N m r eta A k
    (∀ x, gamma (commonAlphabet N m) g.1 x ≠ 0 →
      0 < x ∧ (x : ℝ) ≤ labelEndpoint N m g.1) ∧
    (∀ y, gamma (commonAlphabet N m) g.2.1 y ≠ 0 →
      0 < y ∧ (y : ℝ) ≤ labelEndpoint N m g.2.1) ∧
    (∀ q3, attachedGamma (commonAlphabet N m) g.2.2
      N (cellCap n N eta k.1) r ((N : ℝ) ^ rho) ((N : ℝ) ^ epsilon) q3 ≠ 0 →
      0 < q3 ∧ (q3 : ℝ) ≤ (N : ℝ) ^ epsilon * labelEndpoint N m g.2.2) := by
  let g := labelGroups n N m r eta A k
  refine ⟨fun x hx => common_support_endpoint N m g.1
      (gamma_nonzero_mem_support _ _ hx),
    fun y hy => common_support_endpoint N m g.2.1
      (gamma_nonzero_mem_support _ _ hy), ?_⟩
  intro q3 hq3
  have hword : ∀ i ∈ g.2.2, i ∈ fullWord k.2.1 k.2.2 := by
    intro i hi
    apply (labelGroups_partition n N m r eta A k).mem_iff.mp
    exact List.mem_append.mpr (Or.inr hi)
  have hr : ∀ d ∈ support (commonAlphabet N m) g.2.2,
      RoughPrimeSupportedAt ((N : ℝ) ^ rho) d := by
    intro d hd
    exact support_rough (commonAlphabet N m) g.2.2 _ 
      (fun i _ p hp => (mem_roughPrimeFinset.mp (mesh_prime_rough hp)).2.1)
      (fun i hi _ hp => whole_label_rough_lower hN h hcut (hword i hi) hp) hd
  obtain ⟨e, he, d, hd, rfl, hbeta⟩ := attached_nonzero_factors
    (commonAlphabet N m) g.2.2 N (cellCap n N eta k.1) r
    ((N : ℝ) ^ rho) ((N : ℝ) ^ epsilon) hr hq3
  obtain ⟨hepos, heupper⟩ := actual_raw_beta_endpoint hbeta
  obtain ⟨hdpos, hdupper⟩ := common_support_endpoint N m g.2.2 hd
  refine ⟨Nat.mul_pos hepos hdpos, ?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul heupper.le hdupper (Nat.cast_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)

end
end ImbalancedChen.P5Z.All16ComputedWholeWordAssignment
