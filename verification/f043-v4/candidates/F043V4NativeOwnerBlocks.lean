import ImbalancedChen.F043V4OwnerWordInterleavings
import ImbalancedChen.F043V4NativeMesh
import ImbalancedChen.P5ActualNormalizedPrimeLabelCoefficient

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE, not kernel accepted.
Bind the owner map to the actual native half-open mesh, preserving
the physical rough alphabet and every endpoint. The historical
twoFineOwner definition is missing: m=1 is a native two-cell
specialization, not a claim of identity with that missing definition.
-/
namespace ImbalancedChen.P5Z.F043V4NativeOwnerBlocks
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open ImbalancedChen.F043V4.NativeMesh
open F043V4OwnerInterleavings
open OriginalPresievedRoughPrimeSlots OriginalOrdinaryCommonBetaModel

theorem native_owner_exists (N cap m : ℕ) (w Z : ℝ) (hN : 1 < N)
    (hZN : Z ≤ (N : ℝ)) {p : ℕ} (hp : p ∈ roughPrimeFinset N cap w Z) :
    ∃ i : Fin (m+1), p ∈ meshPrimeAlphabet N cap w Z m i := by
  let f : ℕ → ℝ := fun i => (N : ℝ) ^ logPrimeMeshPoint 0 1 m i
  have hP := mem_roughPrimeFinset.mp hp
  have hlow : (1 : ℝ) ≤ p := by exact_mod_cast hP.2.1.one_lt.le
  have hhigh : (p : ℝ) < N := hP.2.2.2.2.trans_le hZN
  have hmem : (p : ℝ) ∈ Set.Ico (f 0) (f (m+1)) := by
    simpa [f, Real.rpow_zero, Real.rpow_one] using
      (show (p : ℝ) ∈ Set.Ico 1 (N : ℝ) from ⟨hlow,hhigh⟩)
  obtain ⟨i,hi,hpi⟩ := Set.mem_iUnion₂.mp
    (Ico_subset_biUnion_Ico (m+1) f hmem)
  refine ⟨⟨i,Finset.mem_range.mp hi⟩,?_⟩
  exact Finset.mem_filter.mpr ⟨hp,hpi.1,hpi.2⟩

theorem native_owner_unique (N cap m : ℕ) (w Z : ℝ) (hN : 1 ≤ N)
    {p : ℕ} {i j : Fin (m+1)}
    (hi : p ∈ meshPrimeAlphabet N cap w Z m i)
    (hj : p ∈ meshPrimeAlphabet N cap w Z m j) : i = j := by
  rw [mesh_alphabet_eq_original_intersection] at hi hj
  by_contra h
  have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
  exact (Finset.disjoint_left.mp
    (actualPrimeFineLabelFinset_disjoint hN (by positivity : 0 ≤ (1/(m+1:ℝ))) hv))
    (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2

def nativeOwner (N cap m : ℕ) (w Z : ℝ) (p : ℕ) : ℕ :=
  if h : ∃ i : Fin (m+1), p ∈ meshPrimeAlphabet N cap w Z m i
  then (Classical.choose h).val else 0

theorem nativeOwner_eq_of_mem (N cap m : ℕ) (w Z : ℝ) (hN : 1 ≤ N)
    {p : ℕ} {i : Fin (m+1)} (hp : p ∈ meshPrimeAlphabet N cap w Z m i) :
    nativeOwner N cap m w Z p = i.val := by
  have h : ∃ j : Fin (m+1), p ∈ meshPrimeAlphabet N cap w Z m j := ⟨i,hp⟩
  unfold nativeOwner
  rw [dif_pos h]
  exact congrArg Fin.val (native_owner_unique N cap m w Z hN
    (Classical.choose_spec h) hp)

/-- The owner fibre equals the real arithmetic alphabet, not a
synthetic cell or a replacement for the strict upper cutoff. -/
theorem native_ownerAlphabet_eq (N cap m : ℕ) (w Z : ℝ) (hN : 1 < N)
    (hZN : Z ≤ (N : ℝ)) (i : Fin (m+1)) :
    ownerAlphabet N cap w Z (nativeOwner N cap m w Z) i.val =
      meshPrimeAlphabet N cap w Z m i := by
  ext p
  constructor
  · intro hp
    obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨j,hj⟩ := native_owner_exists N cap m w Z hN hZN hr
    have he : j.val = i.val :=
      (nativeOwner_eq_of_mem N cap m w Z (le_of_lt hN) hj).symm.trans ho
    have hji : j = i := Fin.ext he
    simpa only [hji] using hj
  · intro hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      nativeOwner_eq_of_mem N cap m w Z (le_of_lt hN) hp⟩

theorem nativeOwner_mono_on_rough (N cap m : ℕ) (w Z : ℝ)
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ)) {p q : ℕ}
    (hp : p ∈ roughPrimeFinset N cap w Z)
    (hq : q ∈ roughPrimeFinset N cap w Z) (hpq : p ≤ q) :
    nativeOwner N cap m w Z p ≤ nativeOwner N cap m w Z q := by
  obtain ⟨i,hi⟩ := native_owner_exists N cap m w Z hN hZN hp
  obtain ⟨j,hj⟩ := native_owner_exists N cap m w Z hN hZN hq
  rw [nativeOwner_eq_of_mem N cap m w Z (le_of_lt hN) hi,
    nativeOwner_eq_of_mem N cap m w Z (le_of_lt hN) hj]
  by_contra hn
  have hji : j.val + 1 ≤ i.val := by omega
  have he := logPrimeMeshPoint_mono (by norm_num : (0:ℝ) ≤ 1) m hji
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hpow := Real.rpow_le_rpow_of_exponent_le hNr he
  have hleft := (Finset.mem_filter.mp hi).2.1
  have hright := (Finset.mem_filter.mp hj).2.2
  have hpqr : (p:ℝ) ≤ q := by exact_mod_cast hpq
  exact (not_lt_of_ge (hpow.trans (hleft.trans hpqr))) hright

def canonicalNativeWord (N cap m : ℕ) (w Z : ℝ) (d : ℕ) : List ℕ :=
  (canonicalSlots N cap w Z d).map (nativeOwner N cap m w Z)

def canonicalNativeBlocks (N cap m : ℕ) (w Z : ℝ) (d : ℕ) : List (ℕ × ℕ) :=
  actualPrimeFineLabelBlocksOfWord (canonicalNativeWord N cap m w Z d)

theorem native_word_weak_order (N cap m : ℕ) (w Z : ℝ) (hN : 1 < N)
    (hZN : Z ≤ (N : ℝ)) (d : ℕ) :
    (canonicalNativeWord N cap m w Z d).Pairwise (· ≥ ·) := by
  have hmap (ps : List ℕ) (hs : ps.Pairwise (· > ·))
      (hr : ∀ p ∈ ps, p ∈ roughPrimeFinset N cap w Z) :
      (ps.map (nativeOwner N cap m w Z)).Pairwise (· ≥ ·) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.pairwise_cons]
      obtain ⟨hp,ht⟩ := List.pairwise_cons.mp hs
      refine ⟨?_, ih ht (fun q hq => hr q (List.mem_cons_of_mem _ hq))⟩
      intro q hq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
      exact nativeOwner_mono_on_rough N cap m w Z hN hZN
        (hr x (List.mem_cons_of_mem _ hx)) (hr p (by simp)) (hp x hx).le
  exact hmap _ (canonicalSlots_descending N cap w Z d)
    (fun p hp => by
      have hu := (List.mem_filter.mp hp).1
      simpa only [← roughPrimeUniverse_toFinset N cap w Z, List.mem_toFinset] using hu)

theorem native_blocks_word (N cap m : ℕ) (w Z : ℝ) (d : ℕ) :
    actualPrimeLabelBlocksWord (canonicalNativeBlocks N cap m w Z d) =
      canonicalNativeWord N cap m w Z d :=
  actualPrimeFineLabelBlocksOfWord_word _

theorem native_blocks_factorial (N cap m : ℕ) (w Z : ℝ) (hN : 1 < N)
    (hZN : Z ≤ (N : ℝ)) (d : ℕ) :
    actualPrimeLabelBlocksFactorial (canonicalNativeBlocks N cap m w Z d) =
      ownerMres (canonicalNativeWord N cap m w Z d) :=
  actualPrimeFineLabelBlocksOfWord_factorial _
    (native_word_weak_order N cap m w Z hN hZN d)

theorem native_blocks_gamma_abs_le_one (N cap m : ℕ) (w Z : ℝ)
    (hN : 1 < N) (hZN : Z ≤ (N : ℝ)) (d x : ℕ) :
    |ActualNormalizedPrimeLabelCoefficient.gamma
      (ownerAlphabet N cap w Z (nativeOwner N cap m w Z))
      (canonicalNativeBlocks N cap m w Z d) x| ≤ 1 := by
  apply ActualNormalizedPrimeLabelCoefficient.gamma_abs_le_one
  · intro b hb p hp
    exact (mem_roughPrimeFinset.mp (Finset.mem_filter.mp hp).1).2.1
  · apply (actualPrimeFineLabelBlocksOfWord_order _
      (native_word_weak_order N cap m w Z hN hZN d)).imp
    intro b c hbc
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have he : b.1 = c.1 :=
      (Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2
    exact (Nat.ne_of_gt hbc) he

#print axioms native_owner_exists
#print axioms native_owner_unique
#print axioms nativeOwner_eq_of_mem
#print axioms native_ownerAlphabet_eq
#print axioms nativeOwner_mono_on_rough
#print axioms native_word_weak_order
#print axioms native_blocks_word
#print axioms native_blocks_factorial
#print axioms native_blocks_gamma_abs_le_one
end
end ImbalancedChen.P5Z.F043V4NativeOwnerBlocks
