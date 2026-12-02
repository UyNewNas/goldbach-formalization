import ImbalancedChen.P2EnhancedSingletonWholeCellLower

/-!
On a whole cell, the original active rough atoms have exactly the prime
carriers of the fine-label product, with the full squarefree restriction.
The marked parent and its original weight remain external to the
ordered residual word.
-/

namespace ImbalancedChen.P2EnhancedSingletonAffineGate

noncomputable section

open Finset P2EnhancedSingletonSignedAP P2EnhancedTwentyOneSameQWeighted Wu2008DoubleSieve
open P5Z.OriginalOrdinaryBetaRegroup P2EnhancedNativeLowerResidualFactor
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open scoped Classical

private theorem primeSlotBox_ofFn {α : Type} (P : α → Finset ℕ) :
    ∀ {r : ℕ} (labels : Fin r → α) (q : Fin r → ℕ),
      List.ofFn q ∈ actualPrimeSlotBox P (List.ofFn labels) ↔ ∀ i, q i ∈ P (labels i) := by
  intro r
  induction r with
  | zero => intro labels q; simp [actualPrimeSlotBox]
  | succ r ih =>
    intro labels q
    simp only [List.ofFn_succ, actualPrimeSlotBox]
    constructor
    · intro h
      obtain ⟨⟨p, l⟩, hp, hl⟩ := mem_image.mp h
      obtain ⟨hp, htail⟩ := mem_product.mp hp
      obtain ⟨rfl, rfl⟩ := List.cons.inj hl
      have h := (ih (fun i => labels i.succ) (fun i => q i.succ)).mp htail
      exact Fin.cases hp h
    · intro h
      exact mem_image.mpr ⟨(q 0, List.ofFn (fun i : Fin r => q i.succ)),
        mem_product.mpr ⟨h 0, (ih _ _).mpr (fun i => h i.succ)⟩, rfl⟩

/-- The existing decreasing residual word carrier for a fixed log cell. -/
def singletonCellResidualProducts {k r n : ℕ} (N : ℕ) (g : Grid k r n) : Finset ℕ :=
  let P := actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n)
  let word := List.ofFn fun i : Fin r => (g (roughSlot k i)).val
  ((actualPrimeSlotBox P word).filter List.SortedGT).image List.prod

/-- Each residual product occurs with its unique native decreasing word
and its literal sequence of labels. -/
theorem mem_singletonCellResidualProducts {k r n N d : ℕ} (g : Grid k r n) :
    d ∈ singletonCellResidualProducts N g ↔
      Squarefree d ∧ d.primeFactors.card = r ∧
        ∀ i : Fin r, singletonRoughSlots d r i ∈
          actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (g (roughSlot k i)).val := by
  let P := actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n)
  let label := fun i : Fin r => (g (roughSlot k i)).val
  let word := List.ofFn label
  change d ∈ ((actualPrimeSlotBox P word).filter List.SortedGT).image List.prod ↔ _
  constructor
  · intro hd
    obtain ⟨ps, hps, hprod⟩ := mem_image.mp hd
    obtain ⟨hbox, hdec⟩ := mem_filter.mp hps
    have hp := actualPrimeSlotBox_prime P word (fun _ _ _ hx => (mem_actualPrimeFineLabelFinset.mp hx).1) ps hbox
    have hlen : ps.length = r := by simpa only [word, List.length_ofFn] using actualPrimeSlotBox_length P word ps hbox
    have heq : ps = d.primeFactorsList.reverse := by
      have hperm := (Nat.primeFactorsList_unique hprod hp).trans (List.reverse_perm _).symm
      exact List.Perm.eq_of_sortedGE (hdec.pairwise.imp (fun h => h.le)).sortedGE
        (Nat.primeFactorsList_sorted d).reverse hperm
    have hd0 : d ≠ 0 := hprod ▸ (List.prod_pos fun p hp' => (hp p hp').pos).ne'
    have hn : d.primeFactorsList.Nodup := List.nodup_reverse.mp (heq ▸ hdec.nodup)
    have hds := (Nat.squarefree_iff_nodup_primeFactorsList hd0).mpr hn
    have hcard : d.primeFactors.card = r := by
      rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hn, ← List.length_reverse, ← heq, hlen]
    refine ⟨hds, hcard, ?_⟩
    have hword : List.ofFn (singletonRoughSlots d r) = ps := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hlen.symm
      · intro j hj hj'
        rw [List.getElem_ofFn]
        change d.primeFactorsList.reverse.getD j 0 = ps[j]
        rw [← heq]
        apply List.getD_eq_getElem
    exact (primeSlotBox_ofFn P label (singletonRoughSlots d r)).mp (hword ▸ hbox)
  · rintro ⟨hd, hr, hq⟩
    obtain ⟨_, hanti, hp⟩ := singletonRoughSlots_spec hd hr
    refine mem_image.mpr ⟨List.ofFn (singletonRoughSlots d r), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (primeSlotBox_ofFn P label _).mpr hq
    · have hpair : (List.ofFn (singletonRoughSlots d r)).Pairwise (· > ·) :=
        List.pairwise_ofFn.mpr hanti
      exact hpair.sortedGT
    · rw [List.prod_ofFn, hp]

private theorem tuple_prime_facts {k r N : ℕ} (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ)
    (hb : ∀ i, (b i).Prime ∧ ¬b i ∣ N) (hp : p.Prime ∧ ¬p ∣ N)
    (hq : ∀ i, (q i).Prime ∧ ¬q i ∣ N) :
    ∀ i, (primeSlots b p q i).Prime ∧ ¬primeSlots b p q i ∣ N := by
  intro i
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i
  · exact Fin.lastCases (by simpa [primeSlots] using hp)
      (fun v => by simpa [primeSlots] using hb v) u
  · simpa [primeSlots] using hq u

private theorem rough_slots_lt_cap {k r N cap : ℕ} (hN : 1 < N)
    (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ)
    (hb : ∀ i, 0 < b i) (hp : 0 < p) (hq : ∀ i, 0 < q i)
    {ρ ell s₀ t : ℝ}
    (hreg : region (k := k) (r := r) ρ ell s₀ t (actualPrimeTupleLog N (primeSlots b p q)))
    (hcap : cutoff ((N : ℝ) ^ ell) (∏ i, b i) s₀ ≤ cap) : ∀ i, q i < cap := by
  let v := actualPrimeTupleLog N (primeSlots b p q)
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hpow := actualPrimeTupleLog_rpow hN _ (primeSlots_pos b p q hb hp hq)
  have hOld : (N : ℝ) ^ oldMass (k := k) (r := r) v = ((∏ i, b i : ℕ) : ℝ) := by
    rw [oldMass, Real.rpow_sum_of_pos (zero_lt_one.trans hn), Nat.cast_prod]
    exact prod_congr rfl fun i _ => by simpa only [v, primeSlots_old] using hpow (oldSlot (r := r) i)
  have hbpos : 0 < ∏ i, b i := prod_pos fun i _ => hb i
  have hlog := Real.log_pos hn
  have hOldLog : Real.log ((∏ i, b i : ℕ) : ℝ) / Real.log (N : ℝ) = oldMass (k := k) (r := r) v := by
    rw [← hOld, Real.log_rpow (zero_lt_one.trans hn), mul_div_cancel_right₀ _ hlog.ne']
  intro i
  have hsmall := (Real.rpow_lt_rpow_left_iff hn).mpr ((hreg.2.2.1 i).2)
  have hqpow : (N : ℝ) ^ rough (k := k) v i = (q i : ℝ) :=
    by simpa only [v, rough, primeSlots_rough] using hpow (roughSlot k i)
  change (N : ℝ) ^ rough (k := k) v i < (N : ℝ) ^ ((ell - oldMass (k := k) (r := r) v) / s₀) at hsmall
  rw [hqpow, ← hOldLog, ← pow_cutoff hN hbpos] at hsmall
  exact_mod_cast hsmall.trans_le hcap

/-- Exact fixed-cell rewrite of the original signed whole-cell term.
Every actual marked parent keeps its weight. The two variable parts use
the literal inserted-prime and decreasing-residual fine carriers. -/
theorem singleton_whole_cell_eq_marked_prime_boxes {ι : Type} {k r N cap X n : ℕ}
    (hN : 1 < N) (ρ ell s₀ : ℝ) (t : Fin 3 → ℝ) (i : Fin 3)
    (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ) (g : Grid k r n)
    (hg : g ∈ innerCells k r n ρ ell s₀ (t i))
    (hb : ∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N)
    (hsf : ∀ j ∈ E, Squarefree (∏ u, b j u))
    (hcap : ∀ j ∈ E, cutoff ((N : ℝ) ^ ell) (∏ u, b j u) s₀ ≤ (cap : ℝ))
    (assign : SingletonAtom ι → Grid k r n) :
    let B := fun j => ∏ u, b j u
    let Q := (N : ℝ) ^ ell
    let w := (N : ℝ) ^ ρ
    let P := actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n)
    let R := (singletonRoughAtoms N cap Q s₀ w t E B).filter
      (fun a => a.2.1 = i ∧ a.2.2.2.primeFactors.card = r)
    (∀ a ∈ R, actualPrimeTupleLog N (primeSlots (b a.1) a.2.2.1 (singletonRoughSlots a.2.2.2 r)) ∈
      logPrimeMeshCell 0 1 n (assign a)) →
    (∑ a ∈ R.filter (fun a => assign a = g), singletonRoughLongValue N cap X Q s₀ w B weight a) =
      ∑ j ∈ E.filter (fun j => ∀ u, b j u ∈ P (g (oldSlot (r := r) u)).val),
        ∑ p ∈ P (g (insertedSlot k r)).val, ∑ d ∈ singletonCellResidualProducts N g,
          let m := (B j * p) * d
          if Squarefree m then weight j * (-1 : ℝ) ^ r * singletonCellSmallTest N cap X r Q w m else 0 := by
  intro B Q w P R hmesh
  let old := E.filter (fun j => ∀ u, b j u ∈ P (g (oldSlot (r := r) u)).val)
  let ins := P (g (insertedSlot k r)).val
  let tail := singletonCellResidualProducts N g
  let S := old.sigma fun j => ({i} : Finset (Fin 3)).sigma fun _ =>
    ins.sigma fun p => tail.filter fun d => Squarefree ((B j * p) * d)
  have hRegion (v : Slot k r → ℝ) (hv : v ∈ logPrimeMeshCell 0 1 n g) :
      region (k := k) (r := r) ρ ell s₀ (t i) v := (mem_filter.mp hg).2 v hv
  have hsign (j : ι) (hj : j ∈ E) (p : ℕ) (d : ℕ) (q : Fin r → ℕ)
      (hp : p.Prime) (hq : ∀ u, (q u).Prime) (hprod : (∏ u, q u) = d) := by
    have h := arithmetic_coefficient_eq_sign (cap := cap) hN (b j) (fun u => (hb j hj u).1.pos)
      (hsf j hj) p q hp hq ρ ell s₀ (t i)
    dsimp only at h
    rw [hprod] at h
    exact h
  have hS : R.filter (fun a => assign a = g) = S := by
    ext a
    obtain ⟨j, l, p, d⟩ := a
    let a : SingletonAtom ι := ⟨j, l, p, d⟩
    let q := singletonRoughSlots d r
    change a ∈ R.filter (fun a => assign a = g) ↔ a ∈ S
    constructor
    · intro ha
      obtain ⟨hr, he⟩ := mem_filter.mp ha
      obtain ⟨hrow, hi, hdRank⟩ := mem_filter.mp hr
      have hm := hmesh a hr
      rw [he] at hm
      obtain ⟨hj, hrow⟩ := mem_sigma.mp hrow
      obtain ⟨_, hrow⟩ := mem_sigma.mp hrow
      obtain ⟨hpwin, hd⟩ := mem_sigma.mp hrow
      obtain ⟨hd, hactive⟩ := mem_filter.mp hd
      have hsfD := (roughProduct_squarefree ((B j * p) * N) cap w (cutoff Q (B j) s₀)).squarefree_of_dvd
        (Nat.mem_divisors.mp hd).1
      obtain ⟨hq, hanti, hprod⟩ := singletonRoughSlots_spec hsfD hdRank
      have hp := (mem_primeWindow.mp hpwin).1
      have hi' : l = i := hi
      change p ∈ primeWindow (B j * N) (cutoff Q (B j) s₀) (cutoff Q (B j) (t l)) at hpwin
      have hwin : p ∈ primeWindow (B j * N) (cutoff Q (B j) s₀) (cutoff Q (B j) (t i)) := by
        simpa only [hi'] using hpwin
      have hc := hsign j hj p d q hp hq hprod
      rw [if_pos ⟨hwin, hanti⟩] at hc
      have hgood : Squarefree ((B j * p) * d) ∧ ¬p ∣ N ∧ (∀ u, q u < cap ∧ ¬q u ∣ N) ∧
          region (k := k) (r := r) ρ ell s₀ (t i) (actualPrimeTupleLog N (primeSlots (b j) p q)) := by
        by_contra hn
        rw [if_neg hn] at hc
        exact hactive hc
      have hprime := tuple_prime_facts (b j) p q (hb j hj) ⟨hp, hgood.2.1⟩
        (fun u => ⟨hq u, (hgood.2.2.1 u).2⟩)
      have hlabels := (mesh_iff_prime_labels hN _ hprime g).mp hm
      have hjold : j ∈ old := mem_filter.mpr ⟨hj, fun u => by
        simpa only [primeSlots_old] using hlabels (oldSlot (r := r) u)⟩
      have hpin : p ∈ ins := by simpa only [primeSlots_inserted] using hlabels (insertedSlot k r)
      have htail := (mem_singletonCellResidualProducts g).mpr ⟨hsfD, hdRank, fun u => by
        simpa only [primeSlots_rough] using hlabels (roughSlot k u)⟩
      exact mem_sigma.mpr ⟨hjold, mem_sigma.mpr ⟨mem_singleton.mpr hi',
        mem_sigma.mpr ⟨hpin, mem_filter.mpr ⟨htail, hgood.1⟩⟩⟩⟩
    · intro ha
      obtain ⟨hj, ha⟩ := mem_sigma.mp ha
      obtain ⟨hl, ha⟩ := mem_sigma.mp ha
      obtain ⟨hp, hdt⟩ := mem_sigma.mp ha
      obtain ⟨hdl, hSquare⟩ := mem_filter.mp hdt
      obtain ⟨hje, hbo⟩ := mem_filter.mp hj
      have hi : l = i := mem_singleton.mp hl
      change p ∈ P (g (insertedSlot k r)).val at hp
      obtain ⟨hd, hRank, hql⟩ := (mem_singletonCellResidualProducts g).mp hdl
      obtain ⟨hq, hanti, hprod⟩ := singletonRoughSlots_spec hd hRank
      have hpp := mem_actualPrimeFineLabelFinset.mp hp
      have hprime := tuple_prime_facts (b j) p q (hb j hje) ⟨hpp.1, hpp.2.1⟩
        (fun u => ⟨hq u, (mem_actualPrimeFineLabelFinset.mp (hql u)).2.1⟩)
      have hlabels : ∀ u, primeSlots (b j) p q u ∈ P (g u).val := by
        intro u
        refine Fin.addCases (fun v => ?_) (fun v => ?_) u
        · exact Fin.lastCases (by
            change primeSlots (b j) p q (insertedSlot k r) ∈ P (g (insertedSlot k r)).val
            rwa [primeSlots_inserted])
            (fun v => by simpa [primeSlots, oldSlot] using hbo v) v
        · simpa [primeSlots, roughSlot] using hql v
      have hm := (mesh_iff_prime_labels hN _ hprime g).mpr hlabels
      have hreg := hRegion _ hm
      have hqcap := rough_slots_lt_cap hN (b j) p q (fun u => (hb j hje u).1.pos)
        hpp.1.pos (fun u => (hq u).pos) hreg (hcap j hje)
      have hc := hsign j hje p d q hpp.1 hq hprod
      have hgood : Squarefree ((B j * p) * d) ∧ ¬p ∣ N ∧ (∀ u, q u < cap ∧ ¬q u ∣ N) ∧
          region (k := k) (r := r) ρ ell s₀ (t i) (actualPrimeTupleLog N (primeSlots (b j) p q)) :=
        ⟨hSquare, hpp.2.1, fun u => ⟨hqcap u, (mem_actualPrimeFineLabelFinset.mp (hql u)).2.1⟩, hreg⟩
      rw [if_pos hgood] at hc
      have hwin : p ∈ primeWindow (B j * N) (cutoff Q (B j) s₀) (cutoff Q (B j) (t i)) ∧ StrictAnti q := by
        by_contra hn
        rw [if_neg hn] at hc
        exact pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0) hc.symm
      rw [if_pos hwin] at hc
      have hactive : singletonRoughAtomWeight N cap Q s₀ w B a ≠ 0 := by
        change lowerRoughWeight ((B j * p) * N) cap w (cutoff Q (B j) s₀) (Q / ((B j * p : ℕ) : ℝ)) d ≠ 0
        rw [hc]
        exact pow_ne_zero _ (by norm_num)
      have hrow : a ∈ singletonRoughAtoms N cap Q s₀ w t E B := by
        refine mem_sigma.mpr ⟨hje, mem_sigma.mpr ⟨mem_univ _, mem_sigma.mpr ⟨?_, ?_⟩⟩⟩
        · change p ∈ primeWindow (B j * N) (cutoff Q (B j) s₀) (cutoff Q (B j) (t l))
          simpa only [hi] using hwin.1
        · exact mem_filter.mpr ⟨(lowerWeight_active hactive).1, hactive⟩
      have hr : a ∈ R := mem_filter.mpr ⟨hrow, hi, hRank⟩
      exact mem_filter.mpr ⟨hr, logPrimeMeshCell_unique zero_le_one (hmesh a hr) hm⟩
  rw [hS]
  simp only [S, sum_sigma, sum_singleton]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro p hp
  rw [sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hfree : Squarefree ((B j * p) * d)
  · rw [if_pos hfree, if_pos hfree]
    let a : SingletonAtom ι := ⟨j, i, p, d⟩
    have ha : a ∈ S := mem_sigma.mpr ⟨hj, mem_sigma.mpr ⟨mem_singleton_self _,
      mem_sigma.mpr ⟨hp, mem_filter.mpr ⟨hd, hfree⟩⟩⟩⟩
    have hr := (mem_filter.mp (hS.symm ▸ ha)).1
    obtain ⟨hrow, _, hrank⟩ := mem_filter.mp hr
    obtain ⟨hje, hrow⟩ := mem_sigma.mp hrow
    obtain ⟨_, hrow⟩ := mem_sigma.mp hrow
    obtain ⟨hwin, had⟩ := mem_sigma.mp hrow
    have hActive := (mem_filter.mp had).2
    let q := singletonRoughSlots d r
    obtain ⟨hq, hanti, hprod⟩ := singletonRoughSlots_spec ((mem_singletonCellResidualProducts g).mp hd).1 hrank
    have h := hsign j hje p d q (mem_primeWindow.mp hwin).1 hq hprod
    rw [if_pos ⟨hwin, hanti⟩] at h
    split_ifs at h with hh
    · change weight j * _ * singletonCellSmallTest N cap X d.primeFactors.card Q w ((B j * p) * d) = _
      rw [show d.primeFactors.card = r from hrank]
      exact congrArg (fun c => weight j * c * singletonCellSmallTest N cap X r Q w ((B j * p) * d)) h
    · exact False.elim (hActive h)
  · rw [if_neg hfree, if_neg hfree]

/-- A whole cell already certifies the decreasing order of its rough
labels. The lower corner is a point of the same half-open cell. -/
theorem whole_cell_residual_labels_strictAnti {k r n : ℕ} {ρ ell s₀ t : ℝ}
    {g : Grid k r n} (hg : g ∈ innerCells k r n ρ ell s₀ t) :
    StrictAnti (fun i : Fin r => (g (roughSlot k i)).val) := by
  let v := logPrimeMeshLo 0 1 n g
  have hv : v ∈ logPrimeMeshCell 0 1 n g := mem_logPrimeMeshCell.mpr fun u =>
    ⟨le_rfl, (logPrimeMeshLoHi_bounds zero_lt_one n g u).2.1⟩
  have hreg := (mem_filter.mp hg).2 v hv
  intro i j hij
  by_contra hn
  have he := logPrimeMeshPoint_mono zero_le_one n (le_of_not_gt hn)
  have hle : rough (k := k) v i ≤ rough (k := k) v j := he
  exact (not_lt_of_ge hle) (hreg.2.2.2.2.2 hij)

private theorem singleton_marked_box_add_inserted (P : ℕ → Finset ℕ) (word : List ℕ)
    (j : ℕ) (F : ℕ → ℝ) :
    (∑ ps ∈ actualPrimeSlotBox P (word ++ [j]), F ps.prod) =
      ∑ ps ∈ actualPrimeSlotBox P word, ∑ p ∈ P j, F (ps.prod * p) := by
  rw [actualPrimeSlotBox_product_sum_append P word [j] F]
  apply sum_congr rfl
  intro ps _
  rw [actualPrimeSlotBox_sum_cons]
  simp only [actualPrimeSlotBox, sum_singleton, List.prod_cons, List.prod_nil, mul_one]

/-- A literal complete parent box with constant original weight enters
the existing normalized three-group tensor. The exact old slot image
and weight are supplied on this cell. The residual factorial and the
physical squarefree and long-modulus tests are preserved. -/
theorem singleton_whole_cell_eq_native_tensor_of_parent_box {ι : Type} {k r N cap X n : ℕ}
    (hN : 1 < N) (ρ ell s₀ : ℝ) (t : Fin 3 → ℝ) (i : Fin 3)
    (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ) (g : Grid k r n)
    (hg : g ∈ innerCells k r n ρ ell s₀ (t i))
    (hb : ∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N)
    (hsf : ∀ j ∈ E, Squarefree (∏ u, b j u))
    (hcap : ∀ j ∈ E, cutoff ((N : ℝ) ^ ell) (∏ u, b j u) s₀ ≤ (cap : ℝ))
    (assign : SingletonAtom ι → Grid k r n) (D A : ℝ) (upper : ℕ → ℕ)
    (selected rest : List ℕ) (c : ℝ) :
    let B := fun j => ∏ u, b j u
    let Q := (N : ℝ) ^ ell
    let w := (N : ℝ) ^ ρ
    let τ := logPrimeMeshStep 0 1 n
    let P := actualPrimeFineLabelFinset N τ
    let R := (singletonRoughAtoms N cap Q s₀ w t E B).filter
      (fun a => a.2.1 = i ∧ a.2.2.2.primeFactors.card = r)
    let old := E.filter (fun j => ∀ u, b j u ∈ P (g (oldSlot (r := r) u)).val)
    let word := List.ofFn fun u : Fin k => (g (oldSlot (r := r) u)).val
    let marks := word ++ [(g (insertedSlot k r)).val]
    let residual := List.ofFn fun u : Fin r => (g (roughSlot k u)).val
    let groups := singletonCellGroups D A upper (marks ++ residual) selected rest
    let scalar := (c * (-1 : ℝ) ^ r) / (actualPrimeFineWordMultiplicity residual : ℝ) *
      (actualPrimeFineWordMultiplicity groups.1 : ℝ) * (actualPrimeFineWordMultiplicity groups.2.1 : ℝ) *
      (actualPrimeFineWordMultiplicity groups.2.2 : ℝ)
    Set.InjOn b (E : Set ι) →
    old.image (fun j => List.ofFn (b j)) = actualPrimeSlotBox P word →
    (∀ j ∈ old, weight j = c) → (selected ++ rest).Perm (marks ++ residual) →
    (∀ a ∈ R, actualPrimeTupleLog N (primeSlots (b a.1) a.2.2.1 (singletonRoughSlots a.2.2.2 r)) ∈
      logPrimeMeshCell 0 1 n (assign a)) →
    (∑ a ∈ R.filter (fun a => assign a = g), singletonRoughLongValue N cap X Q s₀ w B weight a) =
      ∑ a ∈ (actualPrimeSlotBox P groups.1).image List.prod,
        ∑ b' ∈ (actualPrimeSlotBox P groups.2.1).image List.prod,
          ∑ d ∈ (actualPrimeSlotBox P groups.2.2).image List.prod,
            scalar * singletonGroupGamma N τ groups.1 a * singletonGroupGamma N τ groups.2.1 b' *
              singletonGroupGamma N τ groups.2.2 d *
              (if Squarefree (a * b' * d) then singletonCellSmallTest N cap X r Q w (a * b' * d) else 0) := by
  intro B Q w τ P R old word marks residual groups scalar hinj hbox hweight hpartition hmesh
  have hrank : residual.length = r := List.length_ofFn
  have horder : residual.Pairwise (· ≥ ·) := by
    change (List.ofFn (fun u : Fin r => (g (roughSlot k u)).val)).Pairwise (· ≥ ·)
    exact List.pairwise_ofFn.mpr (fun _ _ hij => (whole_cell_residual_labels_strictAnti hg hij).le)
  have hτ : 0 ≤ τ := (logPrimeMeshStep_pos zero_lt_one n).le
  have hmain := marked_singleton_cell_native_tensor hN.le hτ cap X Q w D A upper marks residual
    selected rest horder hpartition (c * (-1 : ℝ) ^ r)
  dsimp only at hmain
  rw [hrank] at hmain
  refine (singleton_whole_cell_eq_marked_prime_boxes (X := X) hN ρ ell s₀ t i E b weight g hg hb hsf hcap assign hmesh).trans ?_
  let H := fun m : ℕ => ∑ d ∈ singletonCellResidualProducts N g,
    (c * (-1 : ℝ) ^ r) * (if Squarefree (m * d) then
      singletonCellSmallTest N cap X r Q w (m * d) else 0)
  have hs : (∑ j ∈ old, ∑ p ∈ P (g (insertedSlot k r)).val, ∑ d ∈ singletonCellResidualProducts N g,
      if Squarefree ((B j * p) * d) then weight j * (-1 : ℝ) ^ r *
        singletonCellSmallTest N cap X r Q w ((B j * p) * d) else 0) =
      ∑ j ∈ old, ∑ p ∈ P (g (insertedSlot k r)).val, H (B j * p) := by
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro d _
    rw [hweight j hj]
    by_cases hs : Squarefree ((B j * p) * d)
    · rw [if_pos hs, if_pos hs]
    · rw [if_neg hs, if_neg hs, mul_zero]
  rw [hs]
  have himage : Set.InjOn (fun j => List.ofFn (b j)) (old : Set ι) := by
    intro j hj l hl h
    exact hinj (mem_filter.mp hj).1 (mem_filter.mp hl).1 (List.ofFn_injective h)
  have hprod (j : ι) : (List.ofFn (b j)).prod = B j := List.prod_ofFn
  have hgroup : (∑ j ∈ old, ∑ p ∈ P (g (insertedSlot k r)).val, H (B j * p)) =
      ∑ ps ∈ actualPrimeSlotBox P marks, H ps.prod := by
    rw [singleton_marked_box_add_inserted P word (g (insertedSlot k r)).val H]
    rw [← hbox, sum_image himage]
    simp only [hprod]
  rw [hgroup]
  refine Eq.trans ?_ hmain
  apply sum_congr rfl
  intro ps _
  apply sum_congr rfl
  intro d hd
  have hdc := ((mem_singletonCellResidualProducts g).mp hd).2.1
  rw [hdc]

/-- A fine cell contained in each original marked prime window contains
the complete Cartesian parent box with the original tuple multiplicities. -/
theorem singleton_parent_box_image {k r n : ℕ} (N : ℕ) (g : Grid k r n)
    (W : Fin k → Finset ℕ) :
    let P := actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n)
    let label := fun i : Fin k => (g (oldSlot (r := r) i)).val
    (∀ i, P (label i) ⊆ W i) →
    ((Fintype.piFinset W).filter (fun b => ∀ i, b i ∈ P (label i))).image List.ofFn =
      actualPrimeSlotBox P (List.ofFn label) := by
  intro P label hsub
  ext ps
  constructor
  · intro hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    exact (primeSlotBox_ofFn P label b).mpr (mem_filter.mp hb).2
  · intro hp
    have hlen : ps.length = k := by
      simpa only [List.length_ofFn] using actualPrimeSlotBox_length P (List.ofFn label) ps hp
    let b := fun i : Fin k => ps[i.val]'(by omega)
    have hps : List.ofFn b = ps := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hlen.symm
      · intro i hi hi'
        rw [List.getElem_ofFn]
    have hb := (primeSlotBox_ofFn P label b).mp (by rwa [hps])
    exact mem_image.mpr ⟨b, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hsub i (hb i)), hb⟩, hps⟩

end
end ImbalancedChen.P2EnhancedSingletonAffineGate
