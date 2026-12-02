import ImbalancedChen.P2EnhancedSingletonWholeCellCarrier

/-!
The original convolution parents on a whole cell. Every old occurrence
keeps its own prime window even if that window cuts the fine interval.
The resulting slotwise restrictions affect the group numerators. The
original fine-label factorials still bound those numerators.
-/

namespace ImbalancedChen.P2EnhancedSingletonAffineGate

noncomputable section

open Finset P2EnhancedSingletonSignedAP P2EnhancedTwentyOneSameQWeighted Wu2008DoubleSieve
open scoped Classical

/-- The literal parent convolution on squarefree products, lifted to its
original ordered marked tuples with unit weight per occurrence. -/
theorem singleton_marked_parent_squarefree_fibres {k : ℕ} (W : Fin k → Finset ℕ) (F : ℕ → ℝ) :
    (∑ d ∈ (boxConvolutionSupport W).filter Squarefree, (convolutionCoeff W d : ℝ) * F d) =
      ∑ b ∈ (Fintype.piFinset W).filter (fun b => Squarefree (∏ j, b j)), F (∏ j, b j) := by
  simpa only [sum_filter, mul_ite, mul_zero] using
    boxConvolution_sum_fibres W (fun d => if Squarefree d then F d else 0)

/-- Each old slot uses the intersection of its original window with the
fine interval. The inserted and rough slots use their full fine intervals. -/
def singletonMarkedCellPrimes {k r n : ℕ} (N : ℕ) (g : Grid k r n)
    (W : Fin k → Finset ℕ) : Slot k r → Finset ℕ :=
  let P := fun s : Slot k r => actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (g s).val
  Fin.addCases (Fin.lastCases (P (insertedSlot k r)) (fun i => P (oldSlot (r := r) i) ∩ W i))
    (fun u => P (roughSlot k u))

@[simp] theorem singletonMarkedCellPrimes_old {k r n : ℕ} (N : ℕ) (g : Grid k r n)
    (W : Fin k → Finset ℕ) (i : Fin k) :
    singletonMarkedCellPrimes N g W (oldSlot (r := r) i) =
      actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (g (oldSlot (r := r) i)).val ∩ W i := by
  simp [singletonMarkedCellPrimes, oldSlot]

@[simp] theorem singletonMarkedCellPrimes_inserted {k r n : ℕ} (N : ℕ) (g : Grid k r n)
    (W : Fin k → Finset ℕ) :
    singletonMarkedCellPrimes N g W (insertedSlot k r) =
      actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (g (insertedSlot k r)).val := by
  simp [singletonMarkedCellPrimes, insertedSlot]

@[simp] theorem singletonMarkedCellPrimes_rough {k r n : ℕ} (N : ℕ) (g : Grid k r n)
    (W : Fin k → Finset ℕ) (i : Fin r) :
    singletonMarkedCellPrimes N g W (roughSlot k i) =
      actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (g (roughSlot k i)).val := by
  simp [singletonMarkedCellPrimes, roughSlot]

private theorem actualPrimeSlotBox_labels_map {α β : Type} (P : β → Finset ℕ) (f : α → β)
    (word : List α) : actualPrimeSlotBox (fun i => P (f i)) word = actualPrimeSlotBox P (word.map f) := by
  induction word with
  | nil => rfl
  | cons i word ih => simp only [actualPrimeSlotBox, List.map_cons, ih]

private theorem actualPrimeSlotBox_subset_of_slot_subset {α : Type} (P S : α → Finset ℕ)
    (h : ∀ i, P i ⊆ S i) (word : List α) : actualPrimeSlotBox P word ⊆ actualPrimeSlotBox S word := by
  induction word with
  | nil => exact Subset.rfl
  | cons i word ih =>
    intro ps hp
    obtain ⟨⟨p, tail⟩, hpair, rfl⟩ := mem_image.mp hp
    obtain ⟨hp, ht⟩ := mem_product.mp hpair
    exact mem_image.mpr ⟨(p, tail), mem_product.mpr ⟨h i hp, ih ht⟩, rfl⟩

private theorem singletonMarkedCellPrimes_subset {k r n : ℕ} (N : ℕ) (g : Grid k r n)
    (W : Fin k → Finset ℕ) (s : Slot k r) :
    singletonMarkedCellPrimes N g W s ⊆ actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (g s).val := by
  refine Fin.addCases (fun u => ?_) (fun u => ?_) s
  · refine Fin.lastCases ?_ (fun i => ?_) u
    · change singletonMarkedCellPrimes N g W (insertedSlot k r) ⊆ _
      rw [singletonMarkedCellPrimes_inserted]
      exact Subset.rfl
    · change singletonMarkedCellPrimes N g W (oldSlot (r := r) i) ⊆ _
      rw [singletonMarkedCellPrimes_old]
      exact inter_subset_left
  · change singletonMarkedCellPrimes N g W (roughSlot k u) ⊆ _
    rw [singletonMarkedCellPrimes_rough]
    exact Subset.rfl

/-- The exact restricted group coefficient with the unrestricted
fine-label factorial as its divisor. -/
def singletonMarkedWindowGamma {k r n : ℕ} (N : ℕ) (g : Grid k r n) (W : Fin k → Finset ℕ)
    (group : List (Slot k r)) (d : ℕ) : ℝ :=
  (actualPrimeTupleCoefficient (actualPrimeSlotBox (singletonMarkedCellPrimes N g W) group) d : ℝ) /
    (actualPrimeFineWordMultiplicity (group.map (fun s => (g s).val)) : ℝ)

/-- Restricting the original marked slots does not increase the
normalized coefficient. Repeated coarse labels retain their divisor. -/
theorem singletonMarkedWindowGamma_abs_le_one {k r N n : ℕ} (hN : 1 ≤ N)
    (g : Grid k r n) (W : Fin k → Finset ℕ) (group : List (Slot k r)) (d : ℕ) :
    |singletonMarkedWindowGamma N g W group d| ≤ 1 := by
  let τ := logPrimeMeshStep 0 1 n
  let P := singletonMarkedCellPrimes N g W
  let word := group.map (fun s => (g s).val)
  let T := actualPrimeSlotBox P group
  let U := actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) word
  have hTU : T ⊆ U := by
    change T ⊆ actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) (group.map (fun s => (g s).val))
    rw [← actualPrimeSlotBox_labels_map (actualPrimeFineLabelFinset N τ) (fun s => (g s).val) group]
    exact actualPrimeSlotBox_subset_of_slot_subset _ _ (singletonMarkedCellPrimes_subset N g W) group
  have hcoef : actualPrimeTupleCoefficient T d ≤ actualPrimeTupleCoefficient U d :=
    card_le_card (filter_subset_filter (fun ps => ps.prod = d) hTU)
  have hbase := singletonGroupGamma_abs_le_one hN (logPrimeMeshStep_pos zero_lt_one n).le word d
  have hden : (0 : ℝ) ≤ actualPrimeFineWordMultiplicity word := Nat.cast_nonneg _
  change |(actualPrimeTupleCoefficient T d : ℝ) / (actualPrimeFineWordMultiplicity word : ℝ)| ≤ 1
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden)]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hcoef) hden).trans
    ((le_abs_self (singletonGroupGamma N τ word d)).trans hbase)

/-- An occupied group coefficient has a positive modulus coprime to
the original target, with the product of the literal fine endpoints
as its upper bound. -/
theorem singletonMarkedWindowGamma_support {k r n N : ℕ}
    (g : Grid k r n) (W : Fin k → Finset ℕ) (group : List (Slot k r)) (d : ℕ)
    (hd : singletonMarkedWindowGamma N g W group d ≠ 0) :
    let τ := logPrimeMeshStep 0 1 n
    let upper := fun s : Slot k r => Nat.ceil ((N : ℝ) ^ (τ * (((g s).val : ℝ) + 1)))
    0 < d ∧ d.Coprime N ∧ d ≤ (group.map upper).prod := by
  intro τ upper
  let P := singletonMarkedCellPrimes N g W
  let T := actualPrimeSlotBox P group
  have hcoef : actualPrimeTupleCoefficient T d ≠ 0 := by
    intro h
    apply hd
    simp only [singletonMarkedWindowGamma, show actualPrimeTupleCoefficient
      (actualPrimeSlotBox (singletonMarkedCellPrimes N g W) group) d = 0 from h,
      Nat.cast_zero, zero_div]
  obtain ⟨ps, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hcoef)
  obtain ⟨hps, hprod⟩ := mem_filter.mp hp
  have hprime : ∀ p ∈ ps, p.Prime ∧ ¬p ∣ N :=
    actualPrimeSlotBox_forall P group (fun p => p.Prime ∧ ¬p ∣ N)
      (fun s _ p hp => by
        have h := mem_actualPrimeFineLabelFinset.mp ((singletonMarkedCellPrimes_subset N g W s) hp)
        exact ⟨h.1, h.2.1⟩) ps hps
  rw [← hprod]
  refine ⟨List.prod_pos (fun p hp => (hprime p hp).1.pos),
    Nat.coprime_list_prod_left_iff.mpr (fun p hp => (hprime p hp).1.coprime_iff_not_dvd.mpr
      (hprime p hp).2), ?_⟩
  apply actualPrimeSlotBox_prod_le_upper P upper group _ ps hps
  intro s _ p hp
  have h := (mem_actualPrimeFineLabelFinset.mp ((singletonMarkedCellPrimes_subset N g W s) hp)).2.2.2
  exact Nat.cast_le.mp (h.le.trans (Nat.le_ceil _))

private theorem mem_marked_slot_product_image {α : Type} (P : α → Finset ℕ) {j : ℕ}
    (slots : Fin j → α) :
    (Fintype.piFinset (fun i => P (slots i))).image List.ofFn =
      actualPrimeSlotBox P (List.ofFn slots) := by
  ext ps
  constructor
  · intro hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    exact (primeSlotBox_ofFn P slots b).mpr (Fintype.mem_piFinset.mp hb)
  · intro hp
    have hlen : ps.length = j := by
      simpa only [List.length_ofFn] using actualPrimeSlotBox_length P (List.ofFn slots) ps hp
    let b := fun i : Fin j => ps[i.val]'(by omega)
    have hb : List.ofFn b = ps := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hlen.symm
      · intro i hi hj
        rw [List.getElem_ofFn]
    exact mem_image.mpr ⟨b, Fintype.mem_piFinset.mpr
      ((primeSlotBox_ofFn P slots b).mp (by rwa [hb])), hb⟩

private theorem marked_residual_box_sorted {k r n N : ℕ} (hN : 1 < N)
    {ρ ell s₀ t : ℝ} (g : Grid k r n) (hg : g ∈ innerCells k r n ρ ell s₀ t)
    (W : Fin k → Finset ℕ) : ∀ ps ∈ actualPrimeSlotBox (singletonMarkedCellPrimes N g W)
      (List.ofFn (roughSlot k : Fin r → Slot k r)), ps.SortedGT := by
  intro ps hp
  let P := singletonMarkedCellPrimes N g W
  let τ := logPrimeMeshStep 0 1 n
  let qlabel := fun i : Fin r => (g (roughSlot k i)).val
  have hlen : ps.length = r := by
    simpa only [List.length_ofFn] using actualPrimeSlotBox_length P (List.ofFn (roughSlot k)) ps hp
  let q := fun i : Fin r => ps[i.val]'(by omega)
  have hps : List.ofFn q = ps := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hlen.symm
    · intro i hi hj
      rw [List.getElem_ofFn]
  have hqt := (primeSlotBox_ofFn P (roughSlot k) q).mp (by rwa [hps])
  have hq (i : Fin r) : q i ∈ actualPrimeFineLabelFinset N τ (qlabel i) := by
    simpa only [P, singletonMarkedCellPrimes_rough] using hqt i
  have hlog := (logPrimeMeshStep_pos zero_lt_one n).le
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hanti : StrictAnti q := by
    intro i j hij
    have hc : qlabel j + 1 ≤ qlabel i := whole_cell_residual_labels_strictAnti hg hij
    have hr : (qlabel j : ℝ) + 1 ≤ (qlabel i : ℝ) := by exact_mod_cast hc
    have hlow := (mem_actualPrimeFineLabelFinset.mp (hq i)).2.2.1
    have hhi := (mem_actualPrimeFineLabelFinset.mp (hq j)).2.2.2
    exact_mod_cast hhi.trans_le ((Real.rpow_le_rpow_of_exponent_le hNR
      (mul_le_mul_of_nonneg_left hr hlog)).trans hlow)
  rw [← hps]
  exact (List.pairwise_ofFn.mpr hanti : (List.ofFn q).Pairwise (· > ·)).sortedGT

private theorem actualPrimeSlotBox_restrict_labels {α β : Type}
    (P : α → Finset ℕ) (S : β → Finset ℕ) (f : α → β) (word : List α)
    (h : ∀ i ∈ word, P i = S (f i)) :
    actualPrimeSlotBox P word = actualPrimeSlotBox S (word.map f) := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    simp only [actualPrimeSlotBox, List.map_cons, h i List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

private theorem marked_residual_product_image {k r n N : ℕ} (hN : 1 < N)
    {ρ ell s₀ t : ℝ} (g : Grid k r n) (hg : g ∈ innerCells k r n ρ ell s₀ t)
    (W : Fin k → Finset ℕ) :
    let T := actualPrimeSlotBox (singletonMarkedCellPrimes N g W)
      (List.ofFn (roughSlot k : Fin r → Slot k r))
    T.image List.prod = singletonCellResidualProducts N g ∧ Set.InjOn List.prod (T : Set (List ℕ)) := by
  intro T
  let P := actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n)
  let lab := fun s : Slot k r => (g s).val
  let slots := List.ofFn (roughSlot k : Fin r → Slot k r)
  have hT : T = actualPrimeSlotBox P (List.ofFn (fun i : Fin r => (g (roughSlot k i)).val)) := by
    calc
      T = actualPrimeSlotBox P (slots.map lab) := by
        apply actualPrimeSlotBox_restrict_labels _ _ lab slots
        intro s hs
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
        exact singletonMarkedCellPrimes_rough N g W i
      _ = _ := by
        simp only [slots, List.map_ofFn, lab]
        rfl
  have hs := marked_residual_box_sorted hN g hg W
  refine ⟨?_, ?_⟩
  · change T.image List.prod =
      ((actualPrimeSlotBox P (List.ofFn (fun i : Fin r => (g (roughSlot k i)).val))).filter List.SortedGT).image List.prod
    rw [← hT, filter_eq_self.mpr hs]
  · intro a ha b hb h
    have hprime (ps : List ℕ) (hp : ps ∈ T) : ∀ p ∈ ps, Nat.Prime p := by
      rw [hT] at hp
      exact actualPrimeSlotBox_prime P _ (fun _ _ _ hp => (mem_actualPrimeFineLabelFinset.mp hp).1) ps hp
    have hperm := (Nat.primeFactorsList_unique rfl (hprime a ha)).trans (Nat.primeFactorsList_unique h.symm (hprime b hb)).symm
    exact List.Perm.eq_of_sortedGE ((hs a ha).pairwise.imp (fun h => h.le)).sortedGE
      ((hs b hb).pairwise.imp (fun h => h.le)).sortedGE hperm

/-- The original squarefree-parent whole cell is one product box on the
literal restricted slots. The original squarefree condition remains
on the complete product and absorbs the squarefree-parent filter. -/
theorem singleton_whole_cell_eq_original_window_box {k r N cap X n : ℕ}
    (hN : 1 < N) (ρ ell s₀ : ℝ) (t : Fin 3 → ℝ) (i : Fin 3) (W : Fin k → Finset ℕ)
    (g : Grid k r n) (hg : g ∈ innerCells k r n ρ ell s₀ (t i))
    (hprime : ∀ u p, p ∈ W u → p.Prime ∧ ¬p ∣ N)
    (assign : SingletonAtom (Fin k → ℕ) → Grid k r n) :
    let E := (Fintype.piFinset W).filter (fun b => Squarefree (∏ j, b j))
    let B := fun b : Fin k → ℕ => ∏ j, b j
    let Q := (N : ℝ) ^ ell
    let w := (N : ℝ) ^ ρ
    let R := (singletonRoughAtoms N cap Q s₀ w t E B).filter
      (fun a => a.2.1 = i ∧ a.2.2.2.primeFactors.card = r)
    (∀ b ∈ E, cutoff Q (B b) s₀ ≤ (cap : ℝ)) →
    (∀ a ∈ R, actualPrimeTupleLog N (primeSlots a.1 a.2.2.1 (singletonRoughSlots a.2.2.2 r)) ∈
      logPrimeMeshCell 0 1 n (assign a)) →
    (∑ a ∈ R.filter (fun a => assign a = g), singletonRoughLongValue N cap X Q s₀ w B (fun _ => 1) a) =
      ∑ ps ∈ actualPrimeSlotBox (singletonMarkedCellPrimes N g W) (List.ofFn (id : Slot k r → Slot k r)),
        (-1 : ℝ) ^ r * (if Squarefree ps.prod then singletonCellSmallTest N cap X r Q w ps.prod else 0) := by
  intro E B Q w R hcap hmesh
  let τ := logPrimeMeshStep 0 1 n
  let P := actualPrimeFineLabelFinset N τ
  let S := singletonMarkedCellPrimes N g W
  let old := List.ofFn (oldSlot (k := k) (r := r))
  let ins := insertedSlot k r
  let tail := List.ofFn (roughSlot k : Fin r → Slot k r)
  let T := actualPrimeSlotBox S tail
  let slots := List.ofFn (id : Slot k r → Slot k r)
  let EO := E.filter (fun b => ∀ u, b u ∈ P (g (oldSlot (r := r) u)).val)
  let PO := Fintype.piFinset (fun u => S (oldSlot (r := r) u))
  let F := fun m : ℕ => (-1 : ℝ) ^ r *
    (if Squarefree m then singletonCellSmallTest N cap X r Q w m else 0)
  have hB (b : Fin k → ℕ) (hb : b ∈ E) (u : Fin k) : (b u).Prime ∧ ¬b u ∣ N :=
    hprime u (b u) (Fintype.mem_piFinset.mp (mem_filter.mp hb).1 u)
  have hsf (b : Fin k → ℕ) (hb : b ∈ E) : Squarefree (B b) := (mem_filter.mp hb).2
  have hsum := singleton_whole_cell_eq_marked_prime_boxes (X := X) hN ρ ell s₀ t i E
    (fun b => b) (fun _ => 1) g hg hB hsf hcap assign hmesh
  refine hsum.trans ?_
  have hEO (b : Fin k → ℕ) : b ∈ EO ↔ b ∈ PO ∧ Squarefree (B b) := by
    simp only [EO, E, PO, mem_filter, Fintype.mem_piFinset, S, singletonMarkedCellPrimes_old,
      mem_inter]
    exact ⟨fun h => ⟨fun i => ⟨h.2 i, h.1.1 i⟩, h.1.2⟩,
      fun h => ⟨⟨fun i => (h.1 i).2, h.2⟩, fun i => (h.1 i).1⟩⟩
  have hOldImage : PO.image List.ofFn = actualPrimeSlotBox S old := mem_marked_slot_product_image S _
  have ht := marked_residual_product_image hN g hg W
  have hslots : slots = (old ++ [ins]) ++ tail := by
    dsimp [slots, old, ins, tail, oldSlot, insertedSlot, roughSlot]
    rw [List.ofFn_add, List.ofFn_succ_last]
    rfl
  have hsumTail (m : ℕ) : (∑ d ∈ singletonCellResidualProducts N g, F (m * d)) =
      ∑ ps ∈ T, F (m * ps.prod) := by
    rw [← ht.1, sum_image ht.2]
  have hprod (b : Fin k → ℕ) : (List.ofFn b).prod = B b := List.prod_ofFn
  change (∑ b ∈ EO, ∑ p ∈ P (g ins).val, ∑ d ∈ singletonCellResidualProducts N g,
      if Squarefree (B b * p * d) then 1 * (-1 : ℝ) ^ r *
        singletonCellSmallTest N cap X r Q w (B b * p * d) else 0) = ∑ ps ∈ actualPrimeSlotBox S slots, F ps.prod
  calc
    _ = ∑ b ∈ EO, ∑ p ∈ S ins, ∑ d ∈ singletonCellResidualProducts N g, F (B b * p * d) := by
      rw [show S ins = P (g ins).val from singletonMarkedCellPrimes_inserted N g W]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro d _
      dsimp [F]
      split <;> simp
    _ = ∑ b ∈ PO, ∑ p ∈ S ins, ∑ d ∈ singletonCellResidualProducts N g, F (B b * p * d) := by
      apply sum_subset (fun b hb => ((hEO b).mp hb).1)
      intro b hb hb'
      have hn : ¬ Squarefree (B b) := fun hs => hb' ((hEO b).mpr ⟨hb, hs⟩)
      apply sum_eq_zero
      intro p _
      apply sum_eq_zero
      intro d _
      exact mul_eq_zero_of_right _ (if_neg (fun hs : Squarefree ((B b * p) * d) => hn hs.of_mul_left.of_mul_left))
    _ = ∑ bs ∈ actualPrimeSlotBox S old, ∑ p ∈ S ins, ∑ ps ∈ T, F (bs.prod * p * ps.prod) := by
      rw [← hOldImage, sum_image (List.ofFn_injective.injOn)]
      simp only [hprod, hsumTail]
    _ = _ := by
      rw [hslots, actualPrimeSlotBox_product_sum_append S (old ++ [ins]) tail F]
      rw [actualPrimeSlotBox_product_sum_append S old [ins]
        (fun m => ∑ qs ∈ actualPrimeSlotBox S tail, F (m * qs.prod))]
      apply sum_congr rfl
      intro ps _
      rw [actualPrimeSlotBox_sum_cons]
      simp only [T, actualPrimeSlotBox, sum_singleton, List.prod_cons, List.prod_nil, mul_one]

/-- At a whole cell the distinct residual fine labels give the
manuscript's residual factorial exactly one. -/
theorem singleton_whole_cell_residual_factorial_eq_one {k r n : ℕ} {ρ ell s₀ t : ℝ}
    (g : Grid k r n) (hg : g ∈ innerCells k r n ρ ell s₀ t) :
    actualPrimeFineWordMultiplicity (List.ofFn (fun i : Fin r => (g (roughSlot k i)).val)) = 1 := by
  let word := List.ofFn (fun i : Fin r => (g (roughSlot k i)).val)
  have hs : word.Pairwise (· > ·) := List.pairwise_ofFn.mpr (whole_cell_residual_labels_strictAnti hg)
  have hn := hs.nodup
  change actualPrimeFineWordMultiplicity word = 1
  unfold actualPrimeFineWordMultiplicity
  apply prod_eq_one
  intro i hi
  rw [List.count_eq_one_of_mem hn (List.mem_toFinset.mp hi), Nat.factorial_one]

/-- The exact original squarefree-parent cell enters the three normalized
convolutions on its restricted slots. This applies also when an original
marked prime window cuts the interior of a fine interval. -/
theorem singleton_whole_cell_eq_original_window_tensor {k r N cap X n : ℕ}
    (hN : 1 < N) (ρ ell s₀ : ℝ) (t : Fin 3 → ℝ) (i : Fin 3) (W : Fin k → Finset ℕ)
    (g : Grid k r n) (hg : g ∈ innerCells k r n ρ ell s₀ (t i))
    (hprime : ∀ u p, p ∈ W u → p.Prime ∧ ¬p ∣ N)
    (assign : SingletonAtom (Fin k → ℕ) → Grid k r n) (D A : ℝ) (upper : Slot k r → ℕ)
    (selected rest : List (Slot k r)) :
    let E := (Fintype.piFinset W).filter (fun b => Squarefree (∏ j, b j))
    let B := fun b : Fin k → ℕ => ∏ j, b j
    let Q := (N : ℝ) ^ ell
    let w := (N : ℝ) ^ ρ
    let R := (singletonRoughAtoms N cap Q s₀ w t E B).filter
      (fun a => a.2.1 = i ∧ a.2.2.2.primeFactors.card = r)
    let slots := List.ofFn (id : Slot k r → Slot k r)
    let P := singletonMarkedCellPrimes N g W
    let groups := singletonCellGroups D A upper slots selected rest
    let M := fun J : List (Slot k r) => (actualPrimeFineWordMultiplicity (J.map (fun s => (g s).val)) : ℝ)
    let scalar := (-1 : ℝ) ^ r * M groups.1 * M groups.2.1 * M groups.2.2
    (∀ b ∈ E, cutoff Q (B b) s₀ ≤ (cap : ℝ)) →
    (∀ a ∈ R, actualPrimeTupleLog N (primeSlots a.1 a.2.2.1 (singletonRoughSlots a.2.2.2 r)) ∈
      logPrimeMeshCell 0 1 n (assign a)) →
    (selected ++ rest).Perm slots →
    (∑ a ∈ R.filter (fun a => assign a = g), singletonRoughLongValue N cap X Q s₀ w B (fun _ => 1) a) =
      ∑ a ∈ (actualPrimeSlotBox P groups.1).image List.prod,
        ∑ b ∈ (actualPrimeSlotBox P groups.2.1).image List.prod,
          ∑ d ∈ (actualPrimeSlotBox P groups.2.2).image List.prod,
            scalar * singletonMarkedWindowGamma N g W groups.1 a *
              singletonMarkedWindowGamma N g W groups.2.1 b * singletonMarkedWindowGamma N g W groups.2.2 d *
              (if Squarefree (a * b * d) then singletonCellSmallTest N cap X r Q w (a * b * d) else 0) := by
  intro E B Q w R slots P groups M scalar hcap hmesh hpartition
  refine (singleton_whole_cell_eq_original_window_box (X := X) hN ρ ell s₀ t i W g hg hprime assign hcap hmesh).trans ?_
  let H := fun m : ℕ => if Squarefree m then singletonCellSmallTest N cap X r Q w m else 0
  let c := (-1 : ℝ) ^ r
  let T₁ := actualPrimeSlotBox P groups.1
  let T₂ := actualPrimeSlotBox P groups.2.1
  let T₃ := actualPrimeSlotBox P groups.2.2
  change (∑ ps ∈ actualPrimeSlotBox P slots, c * H ps.prod) = _
  have hperm : (groups.1 ++ groups.2.1 ++ groups.2.2).Perm slots :=
    singletonCellGroups_perm D A upper slots selected rest hpartition
  rw [← actualPrimeSlotBox_product_sum_perm P hperm (fun m => c * H m), List.append_assoc]
  rw [actualPrimeSlotBox_product_sum_append P groups.1 (groups.2.1 ++ groups.2.2) (fun m => c * H m)]
  have hright (a : ℕ) := actualPrimeSlotBox_product_sum_append P groups.2.1 groups.2.2 (fun m => c * H (a * m))
  simp_rw [hright]
  simp only [← mul_assoc]
  have hraw := actualPrimeTuple_threeGroup_sum_normalized T₁ T₂ T₃ 0 0 0 c H
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, actualNormalizedPrimeTupleCoefficient, div_one] at hraw
  rw [hraw]
  have hgamma (J : List (Slot k r)) (m : ℕ) :
      (actualPrimeTupleCoefficient (actualPrimeSlotBox P J) m : ℝ) = M J * singletonMarkedWindowGamma N g W J m := by
    have hpos : 0 < M J := Nat.cast_pos.mpr (prod_pos fun i _ => Nat.factorial_pos _)
    change (actualPrimeTupleCoefficient (actualPrimeSlotBox P J) m : ℝ) = M J *
      ((actualPrimeTupleCoefficient (actualPrimeSlotBox P J) m : ℝ) / M J)
    field_simp [hpos.ne']
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  rw [hgamma groups.1, hgamma groups.2.1, hgamma groups.2.2]
  change _ = (c * M groups.1 * M groups.2.1 * M groups.2.2) * _ * _ * _ * H (a * b * d)
  ring

end
end ImbalancedChen.P2EnhancedSingletonAffineGate
