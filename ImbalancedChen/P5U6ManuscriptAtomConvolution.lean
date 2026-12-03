import ImbalancedChen.P5U6ManuscriptWholeAtom
import ImbalancedChen.P5U6ManuscriptSelectedAtom
import ImbalancedChen.P5U6ManuscriptClassicalRange

/-! The exact signed contribution of a stable sixth-row atom in the long
range. The two marked coordinates survive the clipping, and the common
small factor is attached wholly to the third original group. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open scoped Classical List BigOperators
open P2PhysicalIncomingPrefixCells (CapPlan)
open P5CausalPrimeCorrectionPayment (cutoff)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

theorem actualPrimeSlotBox_mem_iff_forall₂ (B : ℕ → Finset ℕ) (word ps : List ℕ) :
    ps ∈ actualPrimeSlotBox B word ↔ List.Forall₂ (fun j p => p ∈ B j) word ps := by
  induction word generalizing ps with
  | nil =>
      cases ps <;> simp [actualPrimeSlotBox]
  | cons j word ih =>
      constructor
      · intro h
        obtain ⟨⟨p, qs⟩, hpair, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hp, hqs⟩ := Finset.mem_product.mp hpair
        exact .cons hp ((ih qs).mp hqs)
      · intro h
        cases h with
        | cons hp hqs =>
            exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr
              ⟨hp, (ih _).mpr hqs⟩, rfl⟩

/-- Both marks and all rough slots are above the common presieve cutoff.
Only the rough slots carry the residual rough-universe test. -/
def manuscriptAtomSlots (N : ℕ) (precision tau : ℝ) (marked₀ marked₁ : ℕ) (j : ℕ) :
    Finset ℕ :=
  (actualPrimeFineLabelFinset N tau j).filter fun p =>
    manuscriptBetaCutoff N precision ≤ (p : ℝ) ∧
      (j = marked₀ ∨ j = marked₁ ∨
        p ∈ roughPrimeUniverse N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision) (cutoff N))

private theorem atomSlots_subset (N : ℕ) (precision tau : ℝ) (marked₀ marked₁ j : ℕ) :
    manuscriptAtomSlots N precision tau marked₀ marked₁ j ⊆ actualPrimeFineLabelFinset N tau j :=
  Finset.filter_subset _ _

private theorem atomSlots_prime {N marked₀ marked₁ j p : ℕ} {precision tau : ℝ}
    (hp : p ∈ manuscriptAtomSlots N precision tau marked₀ marked₁ j) : p.Prime :=
  (mem_actualPrimeFineLabelFinset.mp (Finset.mem_filter.mp hp).1).1

set_option maxHeartbeats 800000 in
theorem manuscriptAtomSlots_vector {r N : ℕ} (hr : 2 ≤ r) (precision tau : ℝ)
    (label : Fin r → ℕ) (ps : List ℕ)
    (hps : ps ∈ actualPrimeSlotBox
      (manuscriptAtomSlots N precision tau (label ⟨0, by omega⟩) (label ⟨1, by omega⟩))
      (List.ofFn label)) :
    ∃ y : Fin r → ℕ, List.ofFn y = ps ∧
      ∀ i, y i ∈ manuscriptAtomSlots N precision tau (label ⟨0, by omega⟩)
        (label ⟨1, by omega⟩) (label i) := by
  have hrel := (actualPrimeSlotBox_mem_iff_forall₂ _ _ _).mp hps
  rw [List.forall₂_iff_get] at hrel
  obtain ⟨hlen, hget⟩ := hrel
  simp only [List.length_ofFn] at hlen
  let hi (i : Fin r) : i.val < ps.length := by rw [← hlen]; exact i.isLt
  let y : Fin r → ℕ := fun i => ps[i.val]'(hi i)
  refine ⟨y, ?_, ?_⟩
  · apply List.ext_getElem
    · simpa only [List.length_ofFn] using hlen
    · intro i hi hj
      simp only [List.getElem_ofFn, y]
  · intro i
    have hi' : i.val < (List.ofFn label).length := by simpa only [List.length_ofFn] using i.isLt
    have hv := hget i.val hi' (hi i)
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at hv
    exact hv

theorem manuscriptAtomSlots_rough_sublist {r N : ℕ} (hr : 2 ≤ r) (precision tau : ℝ)
    (label : Fin r → ℕ) (y : Fin r → ℕ)
    (hy : ∀ i, y i ∈ manuscriptAtomSlots N precision tau (label ⟨0, by omega⟩)
      (label ⟨1, by omega⟩) (label i))
    (hmarks : ∀ i : Fin r, 2 ≤ i.val →
      label i ≠ label ⟨0, by omega⟩ ∧ label i ≠ label ⟨1, by omega⟩)
    (hsort : (List.ofFn y).SortedGT) :
    (List.ofFn y).drop 2 <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) := by
  have hpair : ((List.ofFn y).drop 2).Pairwise (· > ·) := hsort.pairwise.drop
  apply List.sublist_of_subperm_of_pairwise _ hpair (roughPrimeUniverse_pairwise_gt _ _ _ _)
  apply List.subperm_of_subset hpair.nodup
  intro q hq
  obtain ⟨k, hk, hqeq⟩ := List.mem_iff_getElem.mp hq
  simp only [List.length_drop, List.length_ofFn] at hk
  have hk' : 2 + k < r := by omega
  let i : Fin r := ⟨2 + k, hk'⟩
  obtain ⟨h₀, h₁⟩ := hmarks i (Nat.le_add_right 2 k)
  have hrough := (Finset.mem_filter.mp (hy i)).2.2
  rw [← hqeq, List.getElem_drop, List.getElem_ofFn]
  exact (hrough.resolve_left h₀).resolve_left h₁

private theorem squarefree_box_sum {N : ℕ} (hN : 1 ≤ N) {tau : ℝ} (htau : 0 ≤ tau)
    (B : ℕ → Finset ℕ) (hsub : ∀ j, B j ⊆ actualPrimeFineLabelFinset N tau j)
    (word : List ℕ) (horder : word.Pairwise (· ≥ ·)) (H : ℕ → ℝ) :
    (∑ ps ∈ (actualPrimeSlotBox B word).filter List.SortedGT, H ps.prod) =
      (∑ ps ∈ actualPrimeSlotBox B word, if Squarefree ps.prod then H ps.prod else 0) /
        (actualPrimeFineWordMultiplicity word : ℝ) := by
  let blocks := actualPrimeFineLabelBlocksOfWord word
  let T := actualPrimeSlotBox B word
  let S := T.filter List.SortedGT
  have hprime (ps : List ℕ) (hp : ps ∈ T) : ∀ p ∈ ps, p.Prime :=
    actualPrimeSlotBox_prime B word
      (fun j _ _ hp => (mem_actualPrimeFineLabelFinset.mp (hsub j hp)).1) ps hp
  have himage : S.image List.prod = (T.image List.prod).filter Squarefree := by
    ext n
    constructor
    · intro hn
      obtain ⟨ps, hp, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨ht, hs⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht,
        actualPrimeVector_squarefree ps (hprime ps ht) hs.nodup⟩
    · intro hn
      obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hn
      obtain ⟨ps, hp, rfl⟩ := Finset.mem_image.mp hi
      have hword : actualPrimeLabelBlocksWord blocks = word :=
        actualPrimeFineLabelBlocksOfWord_word word
      have hbp : ps ∈ actualPrimeSlotBox B (actualPrimeLabelBlocksWord blocks) := hword ▸ hp
      obtain ⟨qs, hq, hperm, hs⟩ := actualPrimeFineLabelBlocks_sort_of_subset hN htau B hsub blocks
        (actualPrimeFineLabelBlocksOfWord_order word horder) ps hbp
      exact Finset.mem_image.mpr ⟨qs, Finset.mem_filter.mpr ⟨by simpa only [T, hword] using hq,
        hs.sortedGT_of_nodup (hperm.nodup_iff.mpr
          (actualPrimeVector_nodup_of_squarefree ps (hprime ps hp) hf))⟩, hperm.prod_eq⟩
  have hinj : Set.InjOn List.prod (↑S : Set (List ℕ)) := by
    intro ps hp qs hq heq
    obtain ⟨hpt, hps⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqt, hqs⟩ := Finset.mem_filter.mp hq
    exact List.Perm.eq_of_sortedGE hps.sortedGE hqs.sortedGE
      ((Nat.primeFactorsList_unique heq (hprime ps hpt)).trans
        (Nat.primeFactorsList_unique rfl (hprime qs hqt)).symm)
  have hweight (n : ℕ) :
      (ArithmeticFunction.moebius (1 * n) : ℝ) *
          ((ArithmeticFunction.moebius n : ℝ) * H n) =
        if Squarefree n then H n else 0 := by
    rw [one_mul, ← mul_assoc, ← pow_two]
    have hs := congrArg (fun z : ℤ => (z : ℝ)) (ArithmeticFunction.moebius_sq (n := n))
    push_cast at hs
    rw [hs]
    split_ifs <;> simp
  have hcalc := actualPrimeLabelBlocks_moebius_sum_disjoint B blocks 1
    (fun n => (ArithmeticFunction.moebius n : ℝ) * H n)
    (fun j _ _ hp => (mem_actualPrimeFineLabelFinset.mp (hsub j.1 hp)).1)
    ((actualPrimeFineLabelBlocksOfWord_order word horder).imp fun h =>
      (actualPrimeFineLabelFinset_disjoint hN htau (ne_of_gt h)).mono (hsub _) (hsub _))
  simp_rw [hweight, show actualPrimeLabelBlocksWord blocks = word from
      actualPrimeFineLabelBlocksOfWord_word word,
    show actualPrimeLabelBlocksFactorial blocks = actualPrimeFineWordMultiplicity word from
      actualPrimeFineLabelBlocksOfWord_factorial word horder] at hcalc
  change (∑ ps ∈ S, H ps.prod) = _
  rw [← Finset.sum_image hinj, himage, Finset.sum_filter]
  exact hcalc.symm

private theorem atomSlots_product_rough (N : ℕ) (precision tau : ℝ)
    (j₀ j₁ : ℕ) (word : List ℕ) {d : ℕ}
    (hd : d ∈ (actualPrimeSlotBox (manuscriptAtomSlots N precision tau j₀ j₁) word).image
      List.prod) :
    RoughPrimeSupportedAt (manuscriptBetaCutoff N precision) d := by
  obtain ⟨ps, hp, rfl⟩ := Finset.mem_image.mp hd
  have hprime := actualPrimeSlotBox_prime _ word (fun _ _ _ => atomSlots_prime) ps hp
  have hlow := actualPrimeSlotBox_forall _ word (fun p => manuscriptBetaCutoff N precision ≤ (p : ℝ))
    (fun _ _ _ hm => (Finset.mem_filter.mp hm).2.1) ps hp
  refine ⟨?_, ?_⟩
  · intro hz
    exact (hprime 0 (List.prod_eq_zero_iff.mp hz)).ne_zero rfl
  · intro p hp'
    have hperm := Nat.primeFactorsList_unique rfl hprime
    exact hlow p (hperm.mem_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp'))

open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
  (lowerWeight_eq_zero_of_level_le upperWeight_eq_zero_of_level_le)

/-- The common lower/upper Rosser choice made by the actual raw coefficient. -/
def manuscriptAtomBeta (N : ℕ) (precision c : ℝ) (s : ℕ) : ℝ :=
  if 0 ≤ c then
    actualSmallRosserMinus N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision)
      (manuscriptBetaLevel N precision) s
  else
    actualSmallRosserPlus N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision)
      (manuscriptBetaLevel N precision) s

/-- The common small carrier cut at the strict level of both Rosser weights. -/
def manuscriptAtomSmall (N : ℕ) (precision : ℝ) : Finset ℕ :=
  (actualSmallRosserSupport N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision)).filter
    (fun s => (s : ℝ) < manuscriptBetaLevel N precision)

private theorem manuscriptAtomBeta_eq_zero {N s : ℕ} {precision : ℝ} (c : ℝ)
    (hs : manuscriptBetaLevel N precision ≤ (s : ℝ)) : manuscriptAtomBeta N precision c s = 0 := by
  unfold manuscriptAtomBeta
  split_ifs
  · exact lowerWeight_eq_zero_of_level_le hs
  · exact upperWeight_eq_zero_of_level_le hs

private theorem manuscriptAtomSmall_squarefree_mul_iff {N s d : ℕ} {precision : ℝ}
    (hs : s ∈ manuscriptAtomSmall N precision)
    (hd : RoughPrimeSupportedAt (manuscriptBetaCutoff N precision) d) :
    Squarefree (s * d) ↔ Squarefree d := by
  have hmem := (Finset.mem_filter.mp hs).1
  rw [Nat.squarefree_mul
    (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
      (actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ hmem) hd)]
  exact and_iff_right (actualSmallRosserSupport_squarefree _ _ _ hmem)

private theorem attached_atom_group_sum (N : ℕ) (precision c : ℝ) (T : Finset (List ℕ))
    (rank : ℕ) (hrough : ∀ d ∈ T.image List.prod,
      RoughPrimeSupportedAt (manuscriptBetaCutoff N precision) d) (H : ℕ → ℝ) :
    (∑ d ∈ T.image List.prod, ∑ s ∈ manuscriptAtomSmall N precision,
      actualNormalizedPrimeTupleCoefficient T rank d * manuscriptAtomBeta N precision c s * H (s * d)) =
    ∑ m ∈ smallRoughModuli (manuscriptAtomSmall N precision) (T.image List.prod),
      smallRoughRho (manuscriptAtomSmall N precision) (T.image List.prod)
        (actualNormalizedPrimeTupleCoefficient T rank)
        (manuscriptAtomBeta N precision c) (manuscriptAtomBeta N precision c) m * H m := by
  have hsmall (s : ℕ) (hs : s ∈ manuscriptAtomSmall N precision) :
      SmallPrimeSupportedAt (manuscriptBetaCutoff N precision) s :=
    actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ (Finset.mem_filter.mp hs).1
  rw [sum_smallRoughRho_mul hsmall hrough, Finset.sum_comm]
  rw [smallRoughPairs, Finset.sum_product]
  simp only [smallRoughPairCoefficient, signAttachedCoefficient, ite_self]

private theorem atom_three_groups (N : ℕ) (precision tau c : ℝ) (j₀ j₁ : ℕ)
    (word a b d : List ℕ) (hperm : (a ++ b ++ d).Perm word) (H : ℕ → ℝ) :
    let B := manuscriptAtomSlots N precision tau j₀ j₁
    let T₁ := actualPrimeSlotBox B a
    let T₂ := actualPrimeSlotBox B b
    let T₃ := actualPrimeSlotBox B d
    let small := manuscriptAtomSmall N precision
    (∑ ps ∈ actualPrimeSlotBox B word,
      if Squarefree ps.prod then ∑ s ∈ small, manuscriptAtomBeta N precision c s * H (s * ps.prod)
      else 0) =
      ∑ i ∈ T₁.image List.prod, ∑ j ∈ T₂.image List.prod,
        ∑ m ∈ smallRoughModuli small (T₃.image List.prod),
          ((a.length.factorial : ℝ) * b.length.factorial * d.length.factorial) *
            actualNormalizedPrimeTupleCoefficient T₁ a.length i *
            actualNormalizedPrimeTupleCoefficient T₂ b.length j *
            smallRoughRho small (T₃.image List.prod)
              (actualNormalizedPrimeTupleCoefficient T₃ d.length)
              (manuscriptAtomBeta N precision c) (manuscriptAtomBeta N precision c) m *
            (if Squarefree (i * j * m) then H (i * j * m) else 0) := by
  dsimp only
  let B := manuscriptAtomSlots N precision tau j₀ j₁
  let F := fun n => if Squarefree n then ∑ s ∈ manuscriptAtomSmall N precision,
    manuscriptAtomBeta N precision c s * H (s * n) else 0
  change (∑ ps ∈ actualPrimeSlotBox B word, F ps.prod) = _
  rw [← actualPrimeSlotBox_product_sum_perm B hperm F, List.append_assoc,
    actualPrimeSlotBox_product_sum_append B a (b ++ d) F]
  have hright (n : ℕ) := actualPrimeSlotBox_product_sum_append B b d (fun m => F (n * m))
  simp_rw [hright]
  simp_rw [← Nat.mul_assoc]
  let T₁ := actualPrimeSlotBox B a
  let T₂ := actualPrimeSlotBox B b
  let T₃ := actualPrimeSlotBox B d
  have hn := actualPrimeTuple_threeGroup_sum_normalized T₁ T₂ T₃ a.length b.length d.length 1 F
  simp only [one_mul] at hn
  rw [hn]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  let C := ((a.length.factorial : ℝ) * b.length.factorial * d.length.factorial) *
    actualNormalizedPrimeTupleCoefficient T₁ a.length i *
    actualNormalizedPrimeTupleCoefficient T₂ b.length j
  have hC (k : ℕ) (hk : k ∈ T₃.image List.prod) :
      actualNormalizedPrimeTupleCoefficient T₃ d.length k * F (i * j * k) =
        ∑ s ∈ manuscriptAtomSmall N precision,
          actualNormalizedPrimeTupleCoefficient T₃ d.length k * manuscriptAtomBeta N precision c s *
            (if Squarefree (i * j * (s * k)) then H (i * j * (s * k)) else 0) := by
    have hprod : i * j * k ∈ (actualPrimeSlotBox B (a ++ b ++ d)).image List.prod := by
      rw [actualPrimeSlotBox_product_image_append, actualPrimeSlotBox_product_image_append]
      exact Finset.mem_image.mpr ⟨(i * j, k), Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩, hk⟩, rfl⟩
    have hr := atomSlots_product_rough N precision tau j₀ j₁ _ hprod
    dsimp only [F]
    by_cases hf : Squarefree (i * j * k)
    · rw [if_pos hf, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [show i * j * (s * k) = s * (i * j * k) by ac_rfl,
        if_pos ((manuscriptAtomSmall_squarefree_mul_iff hs hr).mpr hf), ← mul_assoc]
    · rw [if_neg hf, mul_zero]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro s hs
      rw [show i * j * (s * k) = s * (i * j * k) by ac_rfl,
        if_neg (fun h => hf ((manuscriptAtomSmall_squarefree_mul_iff hs hr).mp h)), mul_zero]
  change (∑ k ∈ T₃.image List.prod, C * actualNormalizedPrimeTupleCoefficient T₃ d.length k *
      F (i * j * k)) =
      ∑ m ∈ smallRoughModuli (manuscriptAtomSmall N precision) (T₃.image List.prod),
        C * smallRoughRho (manuscriptAtomSmall N precision) (T₃.image List.prod)
          (actualNormalizedPrimeTupleCoefficient T₃ d.length)
          (manuscriptAtomBeta N precision c) (manuscriptAtomBeta N precision c) m *
          (if Squarefree (i * j * m) then H (i * j * m) else 0)
  simp only [mul_assoc C, ← Finset.mul_sum]
  apply congrArg (fun z : ℝ => C * z)
  calc
    _ = ∑ k ∈ T₃.image List.prod, ∑ s ∈ manuscriptAtomSmall N precision,
        actualNormalizedPrimeTupleCoefficient T₃ d.length k * manuscriptAtomBeta N precision c s *
          (if Squarefree (i * j * (s * k)) then H (i * j * (s * k)) else 0) :=
      Finset.sum_congr rfl hC
    _ = _ := attached_atom_group_sum N precision c T₃ d.length
      (fun _ hk => atomSlots_product_rough N precision tau j₀ j₁ d hk)
      (fun m => if Squarefree (i * j * m) then H (i * j * m) else 0)

/-- Exact signed long contribution of one stable ordered sixth-row atom,
with the original residual factorial and the selected groups' coprime small
attachment. The distribution test acts on the full physical modulus. -/
theorem manuscriptMarkedAtom_long_convolution {r mesh N : ℕ} (hr : 2 ≤ r)
    (P : CapPlan 5 mesh) (left right seed : ℝ) (hends : left < right) (hN : 1 < N)
    {precision tau delta : ℝ} (htau : 0 < tau) (hwidth : ((r : ℝ) + 3) * tau ≤ delta)
    (label : Fin r → ℕ) (x : Fin r → ℕ)
    (hx : ∀ i, x i ∈ actualPrimeFineLabelFinset N tau (label i))
    (hrow : (x ⟨1, by omega⟩, x ⟨0, by omega⟩) ∈ manuscriptRows N (fun _ => False))
    (hxsub : (List.ofFn x).drop 2 <+ roughPrimeUniverse N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N))
    (haway : actualPrimeTupleLog N x ∉ primeAffineWallStrip (manuscriptAtomWallForms hr mesh)
      (manuscriptAtomWallHeights P left right seed) delta)
    (horder : (List.ofFn label).Pairwise (· ≥ ·))
    (a b d : List ℕ) (hperm : (a ++ b ++ d).Perm (List.ofFn label)) (B : ℝ) :
    let c := manuscriptMarkedRoughCoefficient hr P left right seed N precision x
    let slots := manuscriptAtomSlots N precision tau (label ⟨0, by omega⟩) (label ⟨1, by omega⟩)
    let T := actualPrimeSlotBox slots (List.ofFn label)
    let S := T.filter List.SortedGT
    let T₁ := actualPrimeSlotBox slots a
    let T₂ := actualPrimeSlotBox slots b
    let T₃ := actualPrimeSlotBox slots d
    let small := manuscriptAtomSmall N precision
    let test := fun q => if panModulusCutoff N B < q then
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q else 0
    (∑ ps ∈ S,
      let cy := manuscriptMarkedRoughCoefficient hr P left right seed N precision
        (fun i => ps.getD i.val 0)
      cy * ∑ s ∈ actualSmallRosserSupport N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision),
        manuscriptAtomBeta N precision cy s * test (s * ps.prod)) =
      c * (∑ i ∈ T₁.image List.prod, ∑ j ∈ T₂.image List.prod,
        ∑ m ∈ smallRoughModuli small (T₃.image List.prod),
          ((a.length.factorial : ℝ) * b.length.factorial * d.length.factorial) *
            actualNormalizedPrimeTupleCoefficient T₁ a.length i *
            actualNormalizedPrimeTupleCoefficient T₂ b.length j *
            smallRoughRho small (T₃.image List.prod)
              (actualNormalizedPrimeTupleCoefficient T₃ d.length)
              (manuscriptAtomBeta N precision c) (manuscriptAtomBeta N precision c) m *
            (if Squarefree (i * j * m) then test (i * j * m) else 0)) /
        (actualPrimeFineWordMultiplicity ((List.ofFn label).drop 2) : ℝ) := by
  dsimp only
  let c := manuscriptMarkedRoughCoefficient hr P left right seed N precision x
  let slots := manuscriptAtomSlots N precision tau (label ⟨0, by omega⟩) (label ⟨1, by omega⟩)
  let word := List.ofFn label
  let test := fun q => if panModulusCutoff N B < q then
    finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q else 0
  let F := fun n => ∑ s ∈ manuscriptAtomSmall N precision,
    manuscriptAtomBeta N precision c s * test (s * n)
  have htδ : tau ≤ delta := by
    have hrn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have ht := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (r : ℝ) + 3 by linarith) htau.le
    simpa only [one_mul] using ht.trans hwidth
  obtain ⟨_, hmarks⟩ := manuscriptMarkedAtom_distinct_labels hr hN P left right seed
    htδ label x hx hrow hxsub haway
  have hM := manuscriptMarkedAtom_rough_multiplicity hr hN P left right seed
    htδ label x hx hrow hxsub haway
  have hcell :
      (∑ ps ∈ (actualPrimeSlotBox slots word).filter List.SortedGT,
        let cy := manuscriptMarkedRoughCoefficient hr P left right seed N precision
          (fun i => ps.getD i.val 0)
        cy * ∑ s ∈ actualSmallRosserSupport N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision),
          manuscriptAtomBeta N precision cy s * test (s * ps.prod)) =
        ∑ ps ∈ (actualPrimeSlotBox slots word).filter List.SortedGT, c * F ps.prod := by
    apply Finset.sum_congr rfl
    intro ps hps
    obtain ⟨hbox, hsort⟩ := Finset.mem_filter.mp hps
    obtain ⟨y, hyps, hy⟩ := manuscriptAtomSlots_vector hr precision tau label ps hbox
    have hyg : (fun i : Fin r => ps.getD i.val 0) = y := by
      funext i
      rw [← hyps, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),
        List.getElem_ofFn]
    have hysort : (List.ofFn y).SortedGT := hyps ▸ hsort
    have hysub := manuscriptAtomSlots_rough_sublist hr precision tau label y hy hmarks hysort
    have heq := manuscriptMarkedRoughCoefficient_eq_on_atom hr P left right seed hends hN htau
      hwidth label x y hx (fun i => (Finset.mem_filter.mp (hy i)).1) haway hxsub hysub
    dsimp only
    rw [hyg, ← heq]
    congr 1
    change _ = ∑ s ∈ manuscriptAtomSmall N precision,
      manuscriptAtomBeta N precision c s * test (s * ps.prod)
    rw [manuscriptAtomSmall, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hs
    · rfl
    · rw [manuscriptAtomBeta_eq_zero c (le_of_not_gt hs), zero_mul]
  rw [hcell, ← Finset.mul_sum, squarefree_box_sum (Nat.le_of_lt hN) htau.le slots
    (atomSlots_subset N precision tau _ _) word horder F, hM, ← mul_div_assoc]
  congr 2
  exact atom_three_groups N precision tau c _ _ word a b d hperm test

/-- The first two groups use the original upper endpoint product. -/
theorem manuscriptAtom_group_bounds (N : ℕ) (precision tau : ℝ) (j₀ j₁ : ℕ)
    (word : List ℕ) {q : ℕ} :
    let T := actualPrimeSlotBox (manuscriptAtomSlots N precision tau j₀ j₁) word
    q ∈ T.image List.prod →
      |actualNormalizedPrimeTupleCoefficient T word.length q| ≤ 1 ∧
        (q : ℝ) ≤ (word.map (fun j => (actualPrimeFineLabelIntegerUpper N tau j : ℝ))).prod := by
  dsimp only
  intro hq
  refine ⟨actualPrimeSlotBox_normalized_abs_le_one _ _ (fun _ _ _ => atomSlots_prime) q, ?_⟩
  obtain ⟨ps, hps, rfl⟩ := Finset.mem_image.mp hq
  have hu := actualPrimeSlotBox_prod_le_upper _ (actualPrimeFineLabelIntegerUpper N tau) word
    (fun j _ _ h => actualPrimeFineLabelFinset_le_integerUpper
      (atomSlots_subset N precision tau j₀ j₁ j h)) ps hps
  rw [show word.map (fun j => (actualPrimeFineLabelIntegerUpper N tau j : ℝ)) =
      (word.map (actualPrimeFineLabelIntegerUpper N tau)).map (fun n : ℕ => (n : ℝ)) by
      simp only [List.map_map, Function.comp_def], actualNatList_cast_prod]
  exact_mod_cast hu

/-- The actual signed small attachment retains the one-bound and uses
only the third endpoint enlarged by the original common beta level. -/
theorem manuscriptAtom_attached_group_bounds (N : ℕ) (precision tau c : ℝ) (j₀ j₁ : ℕ)
    (word : List ℕ) {q : ℕ} :
    let T := actualPrimeSlotBox (manuscriptAtomSlots N precision tau j₀ j₁) word
    let small := manuscriptAtomSmall N precision
    let rough := T.image List.prod
    q ∈ smallRoughModuli small rough →
      |smallRoughRho small rough (actualNormalizedPrimeTupleCoefficient T word.length)
        (manuscriptAtomBeta N precision c) (manuscriptAtomBeta N precision c) q| ≤ 1 ∧
      (q : ℝ) ≤ manuscriptBetaLevel N precision *
        (word.map (fun j => (actualPrimeFineLabelIntegerUpper N tau j : ℝ))).prod := by
  dsimp only
  intro hq
  obtain ⟨⟨s, r⟩, hsr, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hs, hr⟩ := Finset.mem_product.mp hsr
  have hnorm q h := manuscriptAtom_group_bounds N precision tau j₀ j₁ word (q := q) h
  have hlevel := (Finset.mem_filter.mp hs).2
  have hweight (d : ℕ) : |manuscriptAtomBeta N precision c d| ≤ 1 := by
    unfold manuscriptAtomBeta
    split_ifs
    · exact actualSmallRosserMinus_abs_le_one _ _ _ _ _
    · exact actualSmallRosserPlus_abs_le_one _ _ _ _ _
  refine ⟨abs_smallRoughRho_mul_le_one
    (w := manuscriptBetaCutoff N precision)
    (fun _ hd => actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ (Finset.mem_filter.mp hd).1)
    (fun _ hd => atomSlots_product_rough N precision tau j₀ j₁ word hd)
    _ _ _ (fun _ h => (hnorm _ h).1) (fun _ _ => hweight _) (fun _ _ => hweight _) hs hr, ?_⟩
  change ((s * r : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  exact mul_le_mul hlevel.le (hnorm r hr).2 (Nat.cast_nonneg _) (hs0.trans hlevel.le)

end

end ImbalancedChen.P5U6CausalLevelGeometry
