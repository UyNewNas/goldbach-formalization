import ImbalancedChen.P3BActualTaggedRegularMedium

/-! Uniform summation of the eligible original tagged boxes in F043. -/
namespace ImbalancedChen.P3BActualTaggedRegularSum

noncomputable section
open Classical Filter Finset Part3 P3BActualMediumFamily
open scoped BigOperators Topology
open P4AUpperTaggedParityCompiler
  («universe» label primeLabel primeWordLabel rawSupport rawSupport_subset_universe)
open P3BActualTaggedHighRank P3BActualTaggedGroupTensor P3BActualTaggedRegularMedium
open P5Z.ActualComputedWLocalScale (modeScalar_norm_le_log_sq)
open P5Z.U1011OriginalFifteenMediumNumericGates
open Part3.ActualWThreeCapacityRun
open Part3.M001.F041Drappeau20261203 MeasureTheory
open private mapped_word_box rough_box indexed_box physical_indexed_box recover_word primeLabel_nonneg
  from ImbalancedChen.P3BActualTaggedGroupTensor
open private box_eq_pi from ImbalancedChen.P3BActualCompactWeightedSlots

/-- The fixed groups and their original complete-scale length tests. -/
structure LegalPartition (N : ℕ) (tau L ζ : ℝ) (d : MediumAtom) (key : Key) where
  first : List (Fin (word key).length)
  second : List (Fin (word key).length)
  third : List (Fin (word key).length)
  perm : (List.finRange (word key).length).Perm (first ++ second ++ third)
  sizes :
    let a := slotEndpoint N tau key first
    let b := slotEndpoint N tau key second
    let c := L * slotEndpoint N tau key third
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a*b*c < N ∧ NumericGates N d.scale d.U a b c (ζ/2000)

/-- Exactly those active original tags with constant history on the
whole squarefree word box and some legal fixed partition of its slots. -/
def eligibleCells (N cap : ℕ) (w z tau L ζ : ℝ) (d : MediumAtom)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : Finset Key :=
  (highCells keep tag N cap w z tau).filter fun key =>
    regularBox N cap w z tau tag key ∧ Nonempty (LegalPartition N tau L ζ d key)

/-- Actual eligible cells after putting the physical prime carrier directly
in each bin. Only the history test and the fixed length tests remain. -/
def physicalEligibleCells (N cap : ℕ) (w z tau L ζ : ℝ) (d : MediumAtom)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : Finset Key :=
  (highCells keep tag N cap w z tau).filter fun key =>
    physicalRegularBox N cap w z tau tag key ∧ Nonempty (LegalPartition N tau L ζ d key)

private theorem physical_filter_regular (N cap : ℕ) (w z tau L ζ : ℝ) (d : MediumAtom)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    (physicalEligibleCells N cap w z tau L ζ d keep tag).filter
      (regularBox N cap w z tau tag) = eligibleCells N cap w z tau L ζ d keep tag := by
  ext key
  simp only [physicalEligibleCells, eligibleCells, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩,
    fun h => ⟨⟨h.1, regularBox_physical h.2.1, h.2.2⟩, h.2.1⟩⟩

private def rankBound (ω : ℝ) : ℕ := ⌈1 / ω⌉₊

private def labelBound (tau : ℝ) : ℕ := ⌈(19/96:ℝ)/tau⌉₊ + 1

private def wordBank (r B : ℕ) : Finset (List ℕ) :=
  (range (r+1)).biUnion fun k => (Fintype.piFinset (fun _ : Fin k => range B)).image List.ofFn

private theorem mem_wordBank {r B : ℕ} {xs : List ℕ}
    (hl : xs.length ≤ r) (h : ∀ j ∈ xs, j < B) : xs ∈ wordBank r B := by
  apply mem_biUnion.mpr
  refine ⟨xs.length, mem_range.mpr (Nat.lt_succ_of_le hl), mem_image.mpr ?_⟩
  refine ⟨xs.get, Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, List.ofFn_get xs⟩
  exact h _ (List.get_mem _ _)

private theorem box_eq_unindexed (N : ℕ) (tau w : ℝ) (key : Key) :
    actualPrimeSlotBox (indexedBins N tau w key) (List.finRange (word key).length) =
      actualPrimeSlotBox (roughBin N tau w) (word key) :=
  (box_eq_pi (indexedBins N tau w key)).trans (indexed_box N tau w key).symm

private theorem retained_box {N cap e : ℕ} (hN : 1 < N)
    {w z tau : ℝ} (ht : 0 < tau)
    {keep : List ℕ → Bool} {tag : ℕ → List Bool} {key : Key}
    (hr : e ∈ rawSupport keep N cap w z) (he : label tag N tau e = key) :
    ∃ ps ∈ actualPrimeSlotBox (indexedBins N tau w key) (List.finRange (word key).length),
      ps.prod = e ∧ ps.map (fun p => (primeLabel N tau p).toNat) = word key ∧
      ∀ p ∈ ps, p ∈ roughPrimeUniverse N cap w z := by
  obtain ⟨leaf, hleaf, hprod⟩ :=
    (mem_oddFirstExitRetainedModuli keep (fun _ => 1) (roughPrimeUniverse N cap w z) e).mp hr
  have hsub := mem_oddFirstExitRetainedLeaves_selected_reverse_sublist keep (fun _ => 1)
    (roughPrimeUniverse N cap w z) leaf hleaf
  let ps := leaf.selected.reverse
  have hp : ps.prod = e := by simpa only [ps, List.prod_reverse] using hprod
  have hprime (p : ℕ) (hm : p ∈ ps) : p.Prime := mem_roughPrimeUniverse_prime (hsub.subset hm)
  have hsort := ((roughPrimeUniverse_pairwise_gt N cap w z).sublist hsub).imp (fun h => h.le)
  have hcanon : ps = e.primeFactorsList.reverse := ((Nat.primeFactorsList_unique hp hprime).trans
    (List.reverse_perm e.primeFactorsList).symm).eq_of_pairwise'
      hsort (Nat.primeFactorsList_sorted e).reverse.pairwise
  have hword : ps.map (fun p => (primeLabel N tau p).toNat) = word key := by
    rw [hcanon, ← he]
    simp only [word, label, primeWordLabel, P2LowerFiniteCellRounding.label,
      List.map_map, Function.comp_def]
  have hf := mapped_word_box hN ht ps
    (fun p hm => ⟨hprime p hm, mem_roughPrimeUniverse_not_dvd (hsub.subset hm)⟩)
  rw [hword] at hf
  refine ⟨ps, ?_, hp, hword, fun _ hm => hsub.subset hm⟩
  rw [box_eq_unindexed]
  exact (rough_box N tau w (word key) ps).mpr
    ⟨hf, fun _ hm => mem_roughPrimeUniverse_lower (hsub.subset hm)⟩

private theorem word_injective {N cap : ℕ} (hN : 2 ≤ N) {w z tau L ζ : ℝ}
    (ht : 0 < tau) (d : MediumAtom) (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    Set.InjOn word (physicalEligibleCells N cap w z tau L ζ d keep tag : Set Key) := by
  intro k₁ hk₁ k₂ hk₂ heq
  obtain ⟨ha₁, _, _⟩ := mem_filter.mp hk₁
  obtain ⟨ha₂, hreg₂, _⟩ := mem_filter.mp hk₂
  obtain ⟨e₁, hr₁, he₁, _⟩ := high_cell_upper_endpoint hN ht ha₁
  obtain ⟨e₂, _, he₂, _⟩ := high_cell_upper_endpoint hN ht ha₂
  obtain ⟨ps, hs, hprod, _, hcarrier⟩ := retained_box (by omega : 1 < N) ht hr₁ he₁
  have hs₂ : ps ∈ actualPrimeSlotBox (physicalIndexedBins N cap w z tau k₂)
      (List.finRange (word k₂).length) := by
    apply (physical_indexed_box N cap w z tau k₂ ps).mpr
    rw [box_eq_unindexed] at hs
    rw [← heq]
    exact ⟨((rough_box N tau w (word k₁) ps).mp hs).1, hcarrier⟩
  have htag := hreg₂ ps hs₂ (by
    rw [hprod]
    exact P2LowerFiniteCellRounding.universe_squarefree _ _ _ _
      (rawSupport_subset_universe keep N cap w z hr₁))
  rw [hprod] at htag
  have hrec₁ : (word k₁).map Int.ofNat = k₁.2 := by
    rw [← he₁]
    exact recover_word (by omega : 1 < N) ht
  have hrec₂ : (word k₂).map Int.ofNat = k₂.2 := by
    rw [← he₂]
    exact recover_word (by omega : 1 < N) ht
  exact Prod.ext ((congrArg Prod.fst he₁).symm.trans htag)
    (hrec₁.symm.trans ((congrArg (List.map Int.ofNat) heq).trans hrec₂))

private theorem slotBox_product_le_legal_partition {N : ℕ} {w tau L ζ : ℝ}
    {d : MediumAtom} {key : Key} {ps : List ℕ} (hL : 1 ≤ L)
    (hs : ps ∈ actualPrimeSlotBox (indexedBins N tau w key)
      (List.finRange (word key).length)) (partition : LegalPartition N tau L ζ d key) :
    (ps.prod:ℝ) ≤
      slotEndpoint N tau key partition.first * slotEndpoint N tau key partition.second *
        (L * slotEndpoint N tau key partition.third) := by
  let upper (i : Fin (word key).length) := actualPrimeFineLabelIntegerUpper N tau ((word key).get i)
  let B := indexedBins N tau w key
  have hP : (ps.prod:ℝ) ≤ wp (fun i => (upper i:ℝ)) (List.finRange (word key).length) := by
    have h := actualPrimeSlotBox_prod_le_upper B upper _
      (fun _ _ _ hp => actualPrimeFineLabelFinset_le_integerUpper (mem_filter.mp hp).1) ps hs
    have hr : (ps.prod:ℝ) ≤ (((List.finRange (word key).length).map upper).prod:ℕ) := by
      exact_mod_cast h
    simpa only [wp, ← actualNatList_cast_prod, List.map_map, Function.comp_def] using hr
  have hgroups : wp (fun i => (upper i:ℝ)) (List.finRange (word key).length) =
      slotEndpoint N tau key partition.first * slotEndpoint N tau key partition.second *
        slotEndpoint N tau key partition.third := by
    have h := (partition.perm.map (fun i => (upper i:ℝ))).prod_eq
    simpa only [wp, slotEndpoint, upper, List.map_append, List.prod_append] using h
  have hEnd3 : 0 ≤ slotEndpoint N tau key partition.third := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact Nat.cast_nonneg _
  have h1 := partition.sizes.1
  have h2 := partition.sizes.2.1
  rw [hgroups] at hP
  exact hP.trans (mul_le_mul_of_nonneg_left (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hEnd3)
    (mul_nonneg (zero_le_one.trans h1) (zero_le_one.trans h2)))

/-- Every raw witness to the actual tagged word lies below the product
of any legal complete-scale partition of that word. -/
theorem raw_modulus_le_legal_partition {N cap q : ℕ} (hN : 1 < N)
    {w z tau L ζ : ℝ} (ht : 0 < tau) (hL : 1 ≤ L)
    {d : MediumAtom} {keep : List ℕ → Bool} {tag : ℕ → List Bool}
    (hq : q ∈ rawSupport keep N cap w z)
    (p : LegalPartition N tau L ζ d (label tag N tau q)) :
    (q:ℝ) ≤ slotEndpoint N tau (label tag N tau q) p.first *
      slotEndpoint N tau (label tag N tau q) p.second *
      (L * slotEndpoint N tau (label tag N tau q) p.third) := by
  obtain ⟨ps, hs, hprod, _, _⟩ := retained_box (tag := tag) hN ht hq rfl
  simpa only [hprod] using slotBox_product_le_legal_partition hL hs p

private theorem retained_rank_and_labels {N cap : ℕ} (hN : 2 ≤ N)
    {ω tau L ζ : ℝ} (hω : 0 < ω) (ht : 0 < tau) (hL : 1 ≤ L)
    (d : MediumAtom) (keep : List ℕ → Bool) (tag : ℕ → List Bool) {key : Key}
    (hk : key ∈ highCells keep tag N cap ((N:ℝ)^ω) ((N:ℝ)^(19/96:ℝ)) tau)
    (partition : LegalPartition N tau L ζ d key) :
    (word key).length ≤ rankBound ω ∧ ∀ j ∈ word key, j < labelBound tau := by
  let w := (N:ℝ)^ω
  let z := (N:ℝ)^(19/96:ℝ)
  obtain ⟨e, hraw, he, _⟩ := high_cell_upper_endpoint hN ht hk
  obtain ⟨ps, hs, hprod, hword, hpr⟩ := retained_box (by omega : 1 < N) ht hraw he
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp := zero_lt_one.trans hNr
  have hlen : ps.length = (word key).length := by rw [← hword, List.length_map]
  have heN : (ps.prod:ℝ) < N :=
    (slotBox_product_le_legal_partition hL hs partition).trans_lt partition.sizes.2.2.2.1
  have hsmall : (N:ℝ)^(ω*((word key).length:ℝ)) ≤ (ps.prod:ℝ) := by
    have h := List.prod_map_le_prod_map₀ (s := ps) (fun _ => w) (fun p => (p:ℝ))
      (fun _ _ => by dsimp only [w]; positivity) (fun p hp => mem_roughPrimeUniverse_lower (hpr p hp))
    rw [Real.rpow_mul hNp.le, Real.rpow_natCast]
    simpa only [w, List.map_const', List.prod_replicate, hlen, actualNatList_cast_prod] using h
  have hPow : (N:ℝ)^(ω*((word key).length:ℝ)) < (N:ℝ)^(1:ℝ) := by
    simpa only [Real.rpow_one] using hsmall.trans_lt heN
  have hRank := (Real.rpow_lt_rpow_left_iff hNr).mp hPow
  refine ⟨?_, ?_⟩
  · have h := (lt_div_iff₀ hω).mpr (by simpa only [mul_comm] using hRank)
    exact_mod_cast (h.le.trans (Nat.le_ceil (1 / ω)))
  · intro j hj
    rw [← hword] at hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    have hp' := hpr p hp
    have hLp := Real.log_le_log (by exact_mod_cast (mem_roughPrimeUniverse_prime hp').pos)
      (mem_roughPrimeUniverse_upper hp').le
    change Real.log (p:ℝ) ≤ Real.log ((N:ℝ)^(19/96:ℝ)) at hLp
    rw [Real.log_rpow hNp] at hLp
    have hcoord := (div_le_iff₀ (Real.log_pos hNr)).mpr hLp
    have hdiv := div_le_div_of_nonneg_right hcoord ht.le
    have hf := Int.floor_le ((Real.log (p:ℝ)/Real.log (N:ℝ))/tau)
    have hcast : ((primeLabel N tau p).toNat : ℝ) = (primeLabel N tau p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (primeLabel_nonneg (by omega : 1 < N)
        (mem_roughPrimeUniverse_prime hp') ht)
    have hj : ((primeLabel N tau p).toNat : ℝ) ≤ ⌈(19/96:ℝ)/tau⌉₊ := by
      rw [hcast]
      exact hf.trans (hdiv.trans (Nat.le_ceil _))
    exact Nat.lt_succ_of_le (by exact_mod_cast hj)

private theorem eligible_card {N cap : ℕ} (hN : 2 ≤ N) {ω tau L ζ : ℝ}
    (hω : 0 < ω) (ht : 0 < tau) (hL : 1 ≤ L) (d : MediumAtom)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    (physicalEligibleCells N cap ((N:ℝ)^ω) ((N:ℝ)^(19/96:ℝ)) tau L ζ d keep tag).card ≤
      (wordBank (rankBound ω) (labelBound tau)).card := by
  apply card_le_card_of_injOn word
  · intro key hk
    obtain ⟨ha, _, ⟨p⟩⟩ := mem_filter.mp hk
    obtain ⟨hl, ht⟩ := retained_rank_and_labels hN hω ht hL d keep tag ha p
    exact mem_wordBank hl ht
  · exact word_injective hN ht d keep tag

private theorem partition_scalar_le {N : ℕ} {tau L ζ : ℝ} {d : MediumAtom} {key : Key}
    (R : ℕ) (h : (word key).length ≤ R) (p : LegalPartition N tau L ζ d key) :
    ‖(actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹ *
      (p.first.length.factorial : ℂ) * p.second.length.factorial * p.third.length.factorial‖ ≤
      (R.factorial:ℝ)^3 := by
  have hp := p.perm.length_eq
  simp only [List.length_finRange, List.length_append] at hp
  have hM : 0 < actualPrimeFineWordMultiplicity (word key) :=
    prod_pos (fun _ _ => Nat.factorial_pos _)
  have hM1 : (1:ℝ) ≤ actualPrimeFineWordMultiplicity (word key) := by exact_mod_cast hM
  have hf₁ : (p.first.length.factorial:ℝ) ≤ R.factorial := by
    exact_mod_cast Nat.factorial_le (show p.first.length ≤ R by omega)
  have hf₂ : (p.second.length.factorial:ℝ) ≤ R.factorial := by
    exact_mod_cast Nat.factorial_le (show p.second.length ≤ R by omega)
  have hf₃ : (p.third.length.factorial:ℝ) ≤ R.factorial := by
    exact_mod_cast Nat.factorial_le (show p.third.length ≤ R by omega)
  simp only [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ 1 * (R.factorial:ℝ) * R.factorial * R.factorial :=
      mul_le_mul (mul_le_mul (mul_le_mul (inv_le_one_of_one_le₀ hM1) hf₁ (by positivity) zero_le_one)
        hf₂ (by positivity) (by positivity)) hf₃ (by positivity) (by positivity)
    _ = _ := by ring


/-- Uniform signed saving on the entire eligible part of the actual
occupied F040 modes. No bound for the number of tags, word rank or
group scalar is supplied by the caller. -/
private theorem eventually_selected_physical_cells_occupied_medium_modes
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ ω ell : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hgap : 1/(1+κ) < 1-trim-width) (hω : 0 < ω) (hell : 0 ≤ ell)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (select : ℕ → Key → Prop) (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N : ℝ)^ω
      let z := (N : ℝ)^(19/96:ℝ)
      let L := (N : ℝ)^ell
      ∀ s : Row K b trim width ζ, s.N = N →
        ‖s.modeScalar * ∑ owner ∈ s.ownerBank,
          ∑ key ∈ (physicalEligibleCells N (cap N) w z tau L ζ
            (s.ownerAtom owner) (keep N) (tag N)).filter (select N),
            regularCellError N (cap N) w z tau L ζ (tag N) key (s.ownerAtom owner)‖ ≤
          D * N / Real.log N ^ A := by
  let Cbank : ℝ := ((wordBank (rankBound ω) (labelBound tau)).card : ℝ) + 1
  let Cfac : ℝ := ((rankBound ω).factorial:ℝ)^3
  have hCbank : 0 < Cbank := by dsimp [Cbank]; positivity
  have hCfac : 0 < Cfac := by dsimp [Cfac]; positivity
  obtain ⟨D, hD, hSave⟩ := eventually_tagged_physical_cell_owner_saving K hK (b := b)
    hwidth hζ hζmax hκ hκmax hgap hω cap ht (fun N => (N:ℝ)^ell) keep tag
    J hJ t khol RM RH lambda RE inputs (A+2)
  refine ⟨36*13*(Cbank*(D*Cfac)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log, hSave]
    with N hN hlog hSave
  intro w z L s hs
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 1 ≤ L := Real.one_le_rpow hN1 hell
  let S (a : P5Z.HBRightClosedDyadicRoles.Block) :=
    (physicalEligibleCells N (cap N) w z tau L ζ (s.ownerAtom a) (keep N) (tag N)).filter (select N)
  let err (a : P5Z.HBRightClosedDyadicRoles.Block) :=
    ∑ key ∈ S a, regularCellError N (cap N) w z tau L ζ (tag N) key (s.ownerAtom a)
  have howner (a) (ha : a ∈ s.ownerBank) :
      ‖err a‖ ≤ Cbank*((D*Cfac)*N / Real.log N ^ (A+2)) := by
    have hcard : ((S a).card : ℝ) ≤ Cbank := by
      have h := eligible_card (cap := cap N) hN (ζ := ζ) hω ht hL (s.ownerAtom a) (keep N) (tag N)
      have h' : (S a).card ≤ _ := (card_le_card (filter_subset _ _)).trans h
      exact (Nat.cast_le.mpr h').trans (le_add_of_nonneg_right zero_le_one)
    have hcell (key) (hkey : key ∈ S a) :
        ‖regularCellError N (cap N) w z tau L ζ (tag N) key (s.ownerAtom a)‖ ≤
          (D*Cfac)*N / Real.log N ^ (A+2) := by
      obtain ⟨hk, hr, ⟨p⟩⟩ := mem_filter.mp (mem_filter.mp hkey).1
      obtain ⟨h₁, h₂, h₃, hcap, hnum⟩ := p.sizes
      have hrank := (retained_rank_and_labels hN hω ht hL (s.ownerAtom a) (keep N) (tag N) hk p).1
      have hfactor := partition_scalar_le (rankBound ω) hrank p
      have hbound := hSave s hs a ha key hk hr p.first p.second p.third p.perm
        h₁ h₂ h₃ hcap hnum
      exact hbound.trans (by
        gcongr)
    calc
      _ ≤ ∑ _key ∈ S a, (D*Cfac)*N / Real.log N ^ (A+2) :=
        (norm_sum_le _ _).trans (sum_le_sum hcell)
      _ = ((S a).card : ℝ)*((D*Cfac)*N / Real.log N ^ (A+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsum : ‖∑ a ∈ s.ownerBank, err a‖ ≤ 13*(Cbank*((D*Cfac)*N / Real.log N ^ (A+2))) := by
    calc
      _ ≤ ∑ _a ∈ s.ownerBank, Cbank*((D*Cfac)*N / Real.log N ^ (A+2)) :=
        (norm_sum_le _ _).trans (sum_le_sum howner)
      _ = (s.ownerBank.card:ℝ)*(Cbank*((D*Cfac)*N / Real.log N ^ (A+2))) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hlog)
  rw [hs] at hsc
  change ‖s.modeScalar * ∑ owner ∈ s.ownerBank, err owner‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (36*Real.log N ^ 2) * (13*(Cbank*((D*Cfac)*N / Real.log N ^ (A+2)))) :=
      mul_le_mul hsc hsum (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; field_simp


/-- Sum the actual signed F040 contribution over all physically eligible
cells, with the original coefficient, tag, owners and mode scalar. -/
theorem eventually_physical_eligible_cells_occupied_medium_modes
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ ω ell : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hgap : 1/(1+κ) < 1-trim-width) (hω : 0 < ω) (hell : 0 ≤ ell)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N : ℝ)^ω
      let z := (N : ℝ)^(19/96:ℝ)
      let L := (N : ℝ)^ell
      ∀ s : Row K b trim width ζ, s.N = N →
        ‖s.modeScalar * ∑ owner ∈ s.ownerBank,
          ∑ key ∈ physicalEligibleCells N (cap N) w z tau L ζ (s.ownerAtom owner) (keep N) (tag N),
            regularCellError N (cap N) w z tau L ζ (tag N) key (s.ownerAtom owner)‖ ≤
          D * N / Real.log N ^ A := by
  simpa only [Finset.filter_true] using
    eventually_selected_physical_cells_occupied_medium_modes K hK (b := b) (ell := ell)
      hwidth hζ hζmax hκ hκmax hgap hω hell cap ht keep tag (fun _ _ => True)
      J hJ t khol RM RH lambda RE inputs A

/-- Uniform signed saving on the entire eligible part of the actual
occupied F040 modes. No bound for the number of tags, word rank or
group scalar is supplied by the caller. -/
theorem eventually_eligible_cells_occupied_medium_modes
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ ω ell : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hgap : 1/(1+κ) < 1-trim-width) (hω : 0 < ω) (hell : 0 ≤ ell)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N : ℝ)^ω
      let z := (N : ℝ)^(19/96:ℝ)
      let L := (N : ℝ)^ell
      ∀ s : Row K b trim width ζ, s.N = N →
        ‖s.modeScalar * ∑ owner ∈ s.ownerBank,
          ∑ key ∈ eligibleCells N (cap N) w z tau L ζ (s.ownerAtom owner) (keep N) (tag N),
            regularCellError N (cap N) w z tau L ζ (tag N) key (s.ownerAtom owner)‖ ≤
          D * N / Real.log N ^ A := by
  simpa only [physical_filter_regular] using
    eventually_selected_physical_cells_occupied_medium_modes K hK (b := b) (ell := ell)
      hwidth hζ hζmax hκ hκmax hgap hω hell cap ht keep tag
      (fun N => regularBox N (cap N) ((N:ℝ)^ω) ((N:ℝ)^(19/96:ℝ)) tau (tag N))
      J hJ t khol RM RH lambda RE inputs A

end
end ImbalancedChen.P3BActualTaggedRegularSum
