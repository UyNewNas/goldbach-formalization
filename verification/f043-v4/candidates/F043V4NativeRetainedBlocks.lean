import ImbalancedChen.F043V4NativeOwnerBlocks

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE, not kernel accepted.
Exact native sorted block fibre on the original retained support.
Keep squarefreeness and the original strict upper gate in the active
product filter; the whole Cartesian box itself remains unrestricted.
This is a reconstruction using nativeOwner, not an assertion that the
missing historical twoFineOwner source has been recovered.
-/
namespace ImbalancedChen.P5Z.F043V4NativeRetainedBlocks
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open F043V4OwnerInterleavings F043V4NativeOwnerBlocks F043V4RetainedRawRow
open OriginalOrdinaryCommonBetaModel OriginalPresievedRoughPrimeSlots
open OriginalGatedSlotsRetainedSupport OriginalPresievedRoughSlotCoefficient

def blockKeys (N cap m : ℕ) (w Z L : ℝ) : Finset (List (ℕ × ℕ)) :=
  (fixedRoughSupport (ordinaryRetainOdd L) N cap w Z).image
    (canonicalNativeBlocks N cap m w Z)

def blockBox (N cap m : ℕ) (w Z : ℝ) (blocks : List (ℕ × ℕ)) :
    Finset (List ℕ) :=
  actualPrimeSlotBox (ownerAlphabet N cap w Z (nativeOwner N cap m w Z))
    (actualPrimeLabelBlocksWord blocks)

def blockProducts (N cap m : ℕ) (w Z : ℝ) (blocks : List (ℕ × ℕ)) :
    Finset ℕ := (blockBox N cap m w Z blocks).image List.prod

def blockActiveProducts (N cap m : ℕ) (w Z L : ℝ) (blocks : List (ℕ × ℕ)) :
    Finset ℕ :=
  (blockProducts N cap m w Z blocks).filter (fun d => Squarefree d ∧ retainedGate L d)

theorem canonicalSlots_mem_rawBox {N cap d : ℕ} {w Z L : ℝ}
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    canonicalSlots N cap w Z d ∈ rawBox N cap d.primeFactors.card w Z := by
  apply (mem_actualPrimeSlotBox_replicate _ _ _).mpr
  refine ⟨canonicalSlots_length hd, ?_⟩
  intro p hp
  have hu := (List.mem_filter.mp hp).1
  simpa only [← roughPrimeUniverse_toFinset N cap w Z, List.mem_toFinset] using hu

theorem canonicalSlots_mem_blockBox {N cap m d : ℕ} {w Z L : ℝ}
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    canonicalSlots N cap w Z d ∈
      blockBox N cap m w Z (canonicalNativeBlocks N cap m w Z d) := by
  unfold blockBox
  rw [native_blocks_word]
  apply (ownerBox_mem_iff _ _ _ _ _ _ _).mpr
  refine ⟨?_, rfl⟩
  simpa only [canonicalNativeWord, List.length_map, canonicalSlots_length hd] using
    canonicalSlots_mem_rawBox hd

theorem native_raw_squarefree_rank_and_divisor {N cap k d : ℕ} {w Z : ℝ}
    (hd : d ∈ (rawBox N cap k w Z).image List.prod) (hsf : Squarefree d) :
    d.primeFactors.card = k ∧
      d ∈ (roughPrimeUniverse N cap w Z).prod.divisors := by
  obtain ⟨ps, hps, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hlen,hmem⟩ := (mem_actualPrimeSlotBox_replicate _ k ps).mp hps
  have hprime : ∀ p ∈ ps, Nat.Prime p :=
    fun p hp => (mem_roughPrimeFinset.mp (hmem p hp)).2.1
  have hnd := actualPrimeVector_nodup_of_squarefree ps hprime hsf
  have hpsprod : (∏ p ∈ ps.toFinset, p) = ps.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) hnd
  have hpf : ps.prod.primeFactors = ps.toFinset := by
    rw [← hpsprod]
    exact Nat.primeFactors_prod (fun p hp => hprime p (List.mem_toFinset.mp hp))
  have hfullprod : (∏ p ∈ (roughPrimeUniverse N cap w Z).toFinset, p) =
      (roughPrimeUniverse N cap w Z).prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p)
      (roughPrimeUniverse_nodup N cap w Z)
  have hsub : ps.toFinset ⊆ (roughPrimeUniverse N cap w Z).toFinset := by
    intro p hp
    rw [roughPrimeUniverse_toFinset]
    exact hmem p (List.mem_toFinset.mp hp)
  have hdvd : ps.prod ∣ (roughPrimeUniverse N cap w Z).prod := by
    rw [← hpsprod, ← hfullprod]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub
  have hfull0 : (roughPrimeUniverse N cap w Z).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro hp0
    exact (mem_roughPrimeUniverse_prime hp0).ne_zero rfl
  refine ⟨?_, Nat.mem_divisors.mpr ⟨hdvd,hfull0⟩⟩
  rw [hpf, List.toFinset_card_of_nodup hnd, hlen]

/-- Reverse support and exact rank use the original divisor and gate
dictionary; they do not assume that an arbitrary box is retained. -/
theorem block_active_retained_rank {N cap m d : ℕ} {w Z L : ℝ}
    (hL : 1 < L) {blocks : List (ℕ × ℕ)}
    (hd : d ∈ blockActiveProducts N cap m w Z L blocks) :
    d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z ∧
      d.primeFactors.card = (actualPrimeLabelBlocksWord blocks).length := by
  obtain ⟨hp,hsf,hgate⟩ := Finset.mem_filter.mp hd
  obtain ⟨ps,hps,hprod⟩ := Finset.mem_image.mp hp
  have hr := (ownerBox_mem_iff N cap w Z (nativeOwner N cap m w Z)
    (actualPrimeLabelBlocksWord blocks) ps).mp hps
  have hraw : d ∈ (rawBox N cap (actualPrimeLabelBlocksWord blocks).length w Z).image List.prod :=
    Finset.mem_image.mpr ⟨ps,hr.1,hprod⟩
  have hdiv := native_raw_squarefree_rank_and_divisor hraw hsf
  exact ⟨(retained_rough_iff_divisor_upper hL).mpr
    ⟨hdiv.2,hgate.1,hgate.2⟩,hdiv.1⟩

theorem block_key_word_order {N cap m : ℕ} {w Z L : ℝ}
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ))
    {blocks : List (ℕ × ℕ)} (hb : blocks ∈ blockKeys N cap m w Z L) :
    (actualPrimeLabelBlocksWord blocks).Pairwise (· ≥ ·) ∧
      actualPrimeFineLabelBlocksOfWord (actualPrimeLabelBlocksWord blocks) = blocks := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
  rw [native_blocks_word]
  exact ⟨native_word_weak_order N cap m w Z hN hZN d,rfl⟩

theorem active_product_block_key {N cap m d : ℕ} {w Z L : ℝ}
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ)) (hL : 1 < L)
    {blocks : List (ℕ × ℕ)} (hb : blocks ∈ blockKeys N cap m w Z L)
    (hd : d ∈ blockActiveProducts N cap m w Z L blocks) :
    d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z ∧
      canonicalNativeBlocks N cap m w Z d = blocks := by
  have hret := (block_active_retained_rank hL hd).1
  obtain ⟨hp,hsf,hgate⟩ := Finset.mem_filter.mp hd
  obtain ⟨ps,hps,hprod⟩ := Finset.mem_image.mp hp
  have hprime : ∀ p ∈ ps, Nat.Prime p :=
    actualPrimeSlotBox_prime (ownerAlphabet N cap w Z (nativeOwner N cap m w Z)) _
      (fun i hi p hp => (mem_roughPrimeFinset.mp (Finset.mem_filter.mp hp).1).2.1)
      ps hps
  have hcprime : ∀ p ∈ canonicalSlots N cap w Z d, Nat.Prime p :=
    fun p hp => (canonicalSlots_prime_data hp).1
  have hperm : ps.Perm (canonicalSlots N cap w Z d) :=
    (Nat.primeFactorsList_unique (hprod.trans (canonicalSlots_prod hret).symm) hprime).trans
      (Nat.primeFactorsList_unique
        (rfl : (canonicalSlots N cap w Z d).prod = (canonicalSlots N cap w Z d).prod)
        hcprime).symm
  have howner := (ownerBox_mem_iff N cap w Z (nativeOwner N cap m w Z)
    (actualPrimeLabelBlocksWord blocks) ps).mp hps
  have hpermOwner : (actualPrimeLabelBlocksWord blocks).Perm
      (canonicalNativeWord N cap m w Z d) := by
    have hm := hperm.map (nativeOwner N cap m w Z)
    rw [howner.2] at hm
    exact hm
  have hkey := block_key_word_order hN hZN hb
  have hword : actualPrimeLabelBlocksWord blocks = canonicalNativeWord N cap m w Z d :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hba hab)
      hkey.1 (native_word_weak_order N cap m w Z hN hZN d) hpermOwner
  refine ⟨hret,?_⟩
  unfold canonicalNativeBlocks
  rw [← hword]
  exact hkey.2

/-- Bidirectional equality on the SAME original retained rough domain,
not just a covering inclusion. It includes d=1 and zero-length words. -/
theorem retained_block_fibre_eq_active_products {N cap m : ℕ} {w Z L : ℝ}
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ)) (hL : 1 < L)
    {blocks : List (ℕ × ℕ)} (hb : blocks ∈ blockKeys N cap m w Z L) :
    (fixedRoughSupport (ordinaryRetainOdd L) N cap w Z).filter
      (fun d => canonicalNativeBlocks N cap m w Z d = blocks) =
        blockActiveProducts N cap m w Z L blocks := by
  ext d
  constructor
  · intro hd
    obtain ⟨hret,hblocks⟩ := Finset.mem_filter.mp hd
    have hprod : d ∈ blockProducts N cap m w Z blocks := by
      apply Finset.mem_image.mpr
      refine ⟨canonicalSlots N cap w Z d,?_,canonicalSlots_prod hret⟩
      rw [← hblocks]
      exact canonicalSlots_mem_blockBox hret
    have hg := (retained_rough_iff_divisor_upper hL).mp hret
    exact Finset.mem_filter.mpr ⟨hprod,
      fixedRoughSupport_squarefree _ _ _ _ _ hret,⟨hg.2.1,hg.2.2⟩⟩
  · intro hd
    exact Finset.mem_filter.mpr (active_product_block_key hN hZN hL hb hd)

/-- On the actual retained divisor, the canonical block fibre has
exactly the original within-label multiplicity. Cancel only the
nonzero Mobius factor of the SAME residual d. -/
theorem canonical_sorted_fibre_normalized_one {N cap m d : ℕ} {w Z L : ℝ}
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ))
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    (actualPrimeTupleCoefficient
      (blockBox N cap m w Z (canonicalNativeBlocks N cap m w Z d)) d : ℝ) /
      (ownerMres (canonicalNativeWord N cap m w Z d) : ℝ) = 1 := by
  have himage : d ∈ blockProducts N cap m w Z (canonicalNativeBlocks N cap m w Z d) :=
    Finset.mem_image.mpr ⟨canonicalSlots N cap w Z d,
      canonicalSlots_mem_blockBox hd,canonicalSlots_prod hd⟩
  have hdis : (canonicalNativeBlocks N cap m w Z d).Pairwise
      (fun b c => Disjoint
        (ownerAlphabet N cap w Z (nativeOwner N cap m w Z) b.1)
        (ownerAlphabet N cap w Z (nativeOwner N cap m w Z) c.1)) := by
    apply (actualPrimeFineLabelBlocksOfWord_order _
      (native_word_weak_order N cap m w Z hN hZN d)).imp
    intro b c hbc
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Nat.ne_of_gt hbc)
      ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have h := actualPrimeLabelBlocks_moebius_fibre_disjoint
    (ownerAlphabet N cap w Z (nativeOwner N cap m w Z))
    (canonicalNativeBlocks N cap m w Z d) 1 d
    (fun b hb p hp => (mem_roughPrimeFinset.mp (Finset.mem_filter.mp hp).1).2.1) hdis
  change d ∈ (blockBox N cap m w Z (canonicalNativeBlocks N cap m w Z d)).image List.prod at himage
  change ((ArithmeticFunction.moebius (1 * d) : ℝ) * actualPrimeTupleCoefficient
      (blockBox N cap m w Z (canonicalNativeBlocks N cap m w Z d)) d) /
      (actualPrimeLabelBlocksFactorial (canonicalNativeBlocks N cap m w Z d) : ℝ) =
    (if d ∈ (blockBox N cap m w Z (canonicalNativeBlocks N cap m w Z d)).image List.prod
      then (ArithmeticFunction.moebius (1 * d) : ℝ) else 0) at h
  simp only [one_mul, if_pos himage] at h
  rw [native_blocks_factorial N cap m w Z hN hZN d] at h
  have hmu : (ArithmeticFunction.moebius d : ℝ) ≠ 0 := by
    exact_mod_cast (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr
      (fixedRoughSupport_squarefree _ _ _ _ _ hd))
  apply mul_left_cancel₀ hmu
  simpa only [mul_div_assoc, mul_one] using h

/-- The unrestricted owner-order sum and the sorted block normalization
agree at the actual retained d. This is not a repeated-prime estimate. -/
theorem raw_owner_interleavings_eq_sorted_fibre {N cap m d : ℕ} {w Z L : ℝ}
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ))
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    (∑ J ∈ ownerWords N cap d.primeFactors.card w Z (nativeOwner N cap m w Z),
      ((ownerMres J : ℝ) / (d.primeFactors.card.factorial : ℝ)) *
        ownerAtomRawFibre N cap w Z (nativeOwner N cap m w Z) J d) =
    (actualPrimeTupleCoefficient
      (blockBox N cap m w Z (canonicalNativeBlocks N cap m w Z d)) d : ℝ) /
        (ownerMres (canonicalNativeWord N cap m w Z d) : ℝ) := by
  calc
    _ = actualNormalizedPrimeTupleCoefficient (rawBox N cap d.primeFactors.card w Z)
        d.primeFactors.card d :=
      (raw_normalized_fibre_by_Mres N cap d.primeFactors.card w Z
        (nativeOwner N cap m w Z) d).symm
    _ = 1 := actual_rough_original_factorial_normalized hd
    _ = _ := (canonical_sorted_fibre_normalized_one hN hZN hd).symm

#print axioms canonical_sorted_fibre_normalized_one
#print axioms raw_owner_interleavings_eq_sorted_fibre
#print axioms canonicalSlots_mem_rawBox
#print axioms canonicalSlots_mem_blockBox
#print axioms native_raw_squarefree_rank_and_divisor
#print axioms block_active_retained_rank
#print axioms block_key_word_order
#print axioms active_product_block_key
#print axioms retained_block_fibre_eq_active_products
end
end ImbalancedChen.P5Z.F043V4NativeRetainedBlocks
