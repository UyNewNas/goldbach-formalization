import ImbalancedChen.P3BAll16ComputedGroups
import ImbalancedChen.P5ActualNormalizedPrimeLabelCoefficient

/-!
The unit bounds and moving-residue coprimality for the exact three
computed ALL16 whole-cell factors used in the frozen F043 insertion.
-/

noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen


namespace ImbalancedChen.P5Z.ActualInnerPerLabelGamma

theorem count_one_of_nodup {ι : Type*} [DecidableEq ι] :
    ∀ (word : List ι), word.Nodup → ∀ i ∈ word, word.count i = 1 := by
  intro word
  induction word with
  | nil => simp
  | cons a word ih =>
    intro hnd i hi
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [List.count_eq_zero.mpr ha]
    · have hne : a ≠ i := fun h => ha (h.symm ▸ hi)
      simpa [hne, Ne.symm hne] using ih ht i hi

theorem multiplicity_eq_one_of_nodup {ι : Type*} [DecidableEq ι]
    (word : List ι) (hnd : word.Nodup) : multiplicity word = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  rw [count_one_of_nodup word hnd i (List.mem_toFinset.mp hi)]
  norm_num

theorem singleton_blocks_word {ι : Type*} (word : List ι) :
    actualPrimeLabelBlocksWord (word.map (fun i => (i, 1))) = word := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    simpa only [List.map_cons, actualPrimeLabelBlocksWord,
      List.flatMap_cons, List.replicate_one, List.singleton_append] using congrArg (List.cons i) ih

/-- Actual injective fine words, not an assumed gamma bound, give the
raw full Cartesian one-bound including every off-support integer. -/
theorem gamma_abs_le_one_of_nodup {ι : Type*} [DecidableEq ι]
    (B : ι → Finset ℕ) (word : List ι) (hnd : word.Nodup)
    (hp : ∀ i, ∀ p ∈ B i, Nat.Prime p)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (d : ℕ) :
    |gamma B word d| ≤ 1 := by
  let blocks := word.map (fun i => (i, 1))
  have hprime : ∀ b ∈ blocks, ∀ p ∈ B b.1, Nat.Prime p := by
    intro b hb p hp'
    exact hp b.1 p hp'
  have hpair : blocks.Pairwise (fun b c => Disjoint (B b.1) (B c.1)) := by
    apply List.pairwise_map.mpr
    change word.Pairwise (· ≠ ·) at hnd
    exact hnd.imp (fun h => hdis _ _ h)
  have hraw := ActualNormalizedPrimeLabelCoefficient.raw_coefficient_le_label_factorial
    B blocks hprime hpair d
  have hM : actualPrimeLabelBlocksFactorial blocks = 1 := by
    simp [blocks, actualPrimeLabelBlocksFactorial, List.map_map, Function.comp_def]
  have hraw1 : actualPrimeTupleCoefficient (actualPrimeSlotBox B word) d ≤ 1 := by
    rw [hM] at hraw
    simpa only [blocks, singleton_blocks_word] using hraw
  rw [gamma, multiplicity_eq_one_of_nodup word hnd, Nat.cast_one, div_one,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hraw1

end ImbalancedChen.P5Z.ActualInnerPerLabelGamma

namespace ImbalancedChen.P5Z.SameWholeAssignmentPerLabel

open ActualInnerPerLabelGamma
open ImbalancedChen.Part3.MarkedWholeBoxTensor (beta)
open private beta_abs_le_one from ImbalancedChen.P3BMarkedWholeBoxTensor

theorem attachedGamma_abs_le_one {ι : Type*} [DecidableEq ι]
    (B : ι → Finset ℕ) (word : List ι) (hnd : word.Nodup)
    (N cap r : ℕ) (w L : ℝ)
    (hp : ∀ i, ∀ p ∈ B i, Nat.Prime p)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hw : ∀ i ∈ word, ∀ p ∈ B i, w ≤ (p : ℝ)) (q : ℕ) :
    |attachedGamma B word N cap r w L q| ≤ 1 := by
  by_cases hq : q ∈ attachedSupport B word N cap w
  · obtain ⟨⟨e, d⟩, hed, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨he, hd⟩ := Finset.mem_product.mp hed
    exact abs_smallRoughRho_mul_le_one
      (fun e he => actualSmallRosserSupport_smallPrimeSupportedAt N cap w he)
      (fun d hd => support_rough B word w (fun i _ => hp i) hw hd)
      (gamma B word) _ _ (fun d _ => gamma_abs_le_one_of_nodup B word hnd hp hdis d)
      (fun e _ => beta_abs_le_one N cap w L r e)
      (fun e _ => beta_abs_le_one N cap w L r e) he hd
  · rw [attachedGamma, smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hq]
    norm_num

/-- Word-local one-bounds for the SAME complete marked+rough partition.
Actual source geometry, not rank exclusion, supplies the nodup fullword. -/
theorem same_assignment_one_bounds {ι : Type*} [DecidableEq ι]
    (B : ι → Finset ℕ) (word : List ι) (out : List ι × List ι × List ι)
    (hpart : (out.1 ++ out.2.1 ++ out.2.2).Perm word) (hnd : word.Nodup)
    (N cap r : ℕ) (w L : ℝ)
    (hp : ∀ i, ∀ p ∈ B i, Nat.Prime p)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hw : ∀ i ∈ word, ∀ p ∈ B i, w ≤ (p : ℝ)) :
    (∀ a, |gamma B out.1 a| ≤ 1) ∧ (∀ b, |gamma B out.2.1 b| ≤ 1) ∧
      (∀ q3, |attachedGamma B out.2.2 N cap r w L q3| ≤ 1) := by
  have hfull := hpart.nodup_iff.mpr hnd
  rw [List.append_assoc] at hfull
  obtain ⟨h1, h23, _⟩ := List.nodup_append.mp hfull
  obtain ⟨h2, h3, _⟩ := List.nodup_append.mp h23
  have hright : ∀ i ∈ out.2.2, ∀ p ∈ B i, w ≤ (p : ℝ) := by
    intro i hi p hp'
    apply hw i (hpart.mem_iff.mp ?_) p hp'
    exact List.mem_append.mpr (Or.inr hi)
  exact ⟨gamma_abs_le_one_of_nodup B _ h1 hp hdis,
    gamma_abs_le_one_of_nodup B _ h2 hp hdis,
    attachedGamma_abs_le_one B _ h3 N cap r w L hp hdis hright⟩

end ImbalancedChen.P5Z.SameWholeAssignmentPerLabel

namespace ImbalancedChen.P5Z.All16MarkedFineScalarBudget

open Set All16MarkedCommonFineSource PresievedRoughGateMeshReserve All16InnerCartesianDictionary

theorem marked_labels_injective {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) : Function.Injective a := by
  have hlo : logPrimeMeshLo 0 1 m a ∈ cell 0 1 m a := by
    apply mem_logPrimeMeshCell.mpr
    intro i
    exact ⟨le_rfl, (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m a i).2.1⟩
  have hanti := (h.«prefix» _ hlo).2.2.2.1
  intro i k hik
  apply hanti.injective
  simp only [logPrimeMeshLo, hik]

/-- The same alphabet has disjoint marked/residual occurrence labels.
The separation is proved from their literal shared endpoints at Z. -/
theorem marked_residual_labels_disjoint {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) : List.Disjoint (List.ofFn a) (List.ofFn j) := by
  apply List.disjoint_left.mpr
  intro x hx hres
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hres
  have hstep := (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m j k).2.1
  have heq : logPrimeMeshLo 0 1 m j k = logPrimeMeshLo 0 1 m a i := by
    simp only [logPrimeMeshLo, hk]
  have hu := h.residualUpper k
  have hl := h.markedLower i
  linarith

theorem full_word_nodup {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) : (fullWord a j).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨List.nodup_ofFn.mpr (marked_labels_injective h),
    List.nodup_ofFn.mpr (inner_mesh_labels_injective (cellEll n eta c) h.inner),
    fun _ hx _ hy hxy =>
      (List.disjoint_left.mp (marked_residual_labels_disjoint h)) hx (hxy.symm ▸ hy)⟩

/-- The actual common w<=Z licence is sufficient even at residual rank
zero.  Every prime in EVERY occurring common label is rough above w;
this pays beta attachment without treating its result as rough. -/
theorem whole_label_rough_lower {n N m r : ℕ} (hN : 1 < N) {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) (hcut : rho ≤ cellZeta n eta c)
    {i : Fin (m + 1)} (hi : i ∈ fullWord a j) {p : ℕ}
    (hp : p ∈ commonAlphabet N m i) : (N : ℝ) ^ rho ≤ (p : ℝ) := by
  have hlo : rho ≤ logPrimeMeshPoint 0 1 m i.val := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
      exact hcut.trans (h.markedLower k)
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
      exact h.residualLower k
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt hN)
  exact (Real.rpow_le_rpow_of_exponent_le hn hlo).trans (Finset.mem_filter.mp hp).2.1

end ImbalancedChen.P5Z.All16MarkedFineScalarBudget

namespace ImbalancedChen.P5Z.All16ComputedWholeWordAssignment

open Set All16MarkedCommonFineSource PresievedRoughGateMeshReserve All16MarkedFineScalarBudget
open All16FineMeshGateScalar ActualInnerMeshSeparatedGamma ActualInnerPerLabelGamma
open SameWholeAssignmentPerLabel (support attachedSupport attachedGamma same_assignment_one_bounds)
open ImbalancedChen.Part3.MarkedWholeBoxTensor (groupSupport_coprime_target attachedGroupSupport_coprime_target)

theorem gamma_nonzero_mem_support {ι : Type*} [DecidableEq ι]
    (B : ι → Finset ℕ) (word : List ι) {d : ℕ} (hd : gamma B word d ≠ 0) :
    d ∈ support B word := by
  have hc : actualPrimeTupleCoefficient (actualPrimeSlotBox B word) d ≠ 0 := by
    intro hz
    apply hd
    simp only [gamma, hz, Nat.cast_zero, zero_div]
  obtain ⟨ps, hps⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  obtain ⟨hbox, hprod⟩ := Finset.mem_filter.mp hps
  exact Finset.mem_image.mpr ⟨ps, hbox, hprod⟩

private theorem common_alphabet_disjoint {N m : ℕ} (hN : 1 < N)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    Disjoint (commonAlphabet N m i) (commonAlphabet N m j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hmono := logPrimeMeshPoint_mono (show (0 : ℝ) ≤ 1 by norm_num) m
  obtain ⟨_, hil, hiu⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, hjl, hju⟩ := Finset.mem_filter.mp hj
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge ((Real.rpow_le_rpow_of_exponent_le hn.le (hmono h)).trans hjl)) hiu
  · exact (not_lt_of_ge ((Real.rpow_le_rpow_of_exponent_le hn.le (hmono h)).trans hil)) hju

/-- Unit amplitude and moving-residue coprimality on the same computed
groups that occur in the certified original ALL16 signed PP source. -/
theorem whole_cell_computed_gamma_control {n N m r : ℕ} (hN : 1 < N)
    {η : ℚ} {ω L : ℝ} {M : Set (ℝ × ℝ)}
    {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell η ω M c a j) (hω : ω ≤ cellZeta n η c) (A : ℝ) :
    let B := commonAlphabet N m
    let cap := cellCap n N η c
    let w := (N : ℝ) ^ ω
    let g := labelGroups n N m r η A (c, a, j)
    (∀ q, |gamma B g.1 q| ≤ 1 ∧ (gamma B g.1 q ≠ 0 → q.Coprime N)) ∧
    (∀ q, |gamma B g.2.1 q| ≤ 1 ∧ (gamma B g.2.1 q ≠ 0 → q.Coprime N)) ∧
    (∀ q, |attachedGamma B g.2.2 N cap r w L q| ≤ 1 ∧
      (attachedGamma B g.2.2 N cap r w L q ≠ 0 → q.Coprime N)) := by
  intro B cap w g
  have hp (i : Fin (m + 1)) (p : ℕ) (hm : p ∈ B i) : p.Prime :=
    (mem_roughPrimeFinset.mp (mesh_prime_rough hm)).2.1
  have hcop (i : Fin (m + 1)) (p : ℕ) (hm : p ∈ B i) : p.Coprime N :=
    (hp i p hm).coprime_iff_not_dvd.mpr (mem_roughPrimeFinset.mp (mesh_prime_rough hm)).2.2.1
  have hpw : ∀ i ∈ fullWord a j, ∀ p ∈ B i, w ≤ (p : ℝ) :=
    fun _ hi _ hm => whole_label_rough_lower hN h hω hi hm
  have ⟨h₁, h₂, h₃⟩ := same_assignment_one_bounds B (fullWord a j) g
    (labelGroups_partition n N m r η A (c, a, j)) (full_word_nodup h)
    N cap r w L hp (fun _ _ hij => common_alphabet_disjoint hN hij) hpw
  have hc (s : List (Fin (m + 1))) (q : ℕ) (hq : gamma B s q ≠ 0) : q.Coprime N :=
    groupSupport_coprime_target B s N (fun i _ p hm => hcop i p hm)
      (gamma_nonzero_mem_support B s hq)
  refine ⟨fun q => ⟨h₁ q, hc g.1 q⟩, fun q => ⟨h₂ q, hc g.2.1 q⟩, ?_⟩
  intro q
  refine ⟨h₃ q, ?_⟩
  intro hq
  apply attachedGroupSupport_coprime_target B g.2.2 N cap w
    (fun i _ p hm => hcop i p hm)
  by_contra hnot
  exact hq (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hnot)

end ImbalancedChen.P5Z.All16ComputedWholeWordAssignment

end
