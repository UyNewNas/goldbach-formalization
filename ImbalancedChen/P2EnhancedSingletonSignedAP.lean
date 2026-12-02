import ImbalancedChen.P2EnhancedNegativeSingletonBase

/-!
Exact grouping of the three native singleton remainders by the actual
combined modulus. The parent labels, window indices and Rosser signs
are retained in the coefficient on each modulus.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Wu2008DoubleSieve
open P2EnhancedNegativeSingletonBase P2EnhancedSingletonNativeLower
open P2EnhancedTwentyOneSameQWeighted
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

abbrev SingletonAtom (ι : Type*) := Σ _ : ι, Σ _ : Fin 3, Σ _ : ℕ, ℕ

def fullModulus {ι : Type*} (B : ι → ℕ) (a : SingletonAtom ι) : ℕ :=
  (B a.1 * a.2.2.1) * a.2.2.2

def atomRosser (N d cap p : ℕ) (Q z : ℝ) (k : ℕ) : ℝ :=
  actualSmallRosserMinus ((d * p) * N) cap z (Q / ((d * p : ℕ) : ℝ)) k

def singletonAtoms {ι : Type*} (N cap : ℕ) (Q s0 : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) : Finset (SingletonAtom ι) :=
  E.sigma fun j =>
    (univ : Finset (Fin 3)).sigma fun i =>
      (primeWindow (B j * N) (cutoff Q (B j) s0) (cutoff Q (B j) (t i))).sigma fun p =>
        (actualSmallRosserSupport ((B j * p) * N) cap (cutoff Q (B j) s0)).filter
          (fun k => atomRosser N (B j) cap p Q (cutoff Q (B j) s0) k ≠ 0)

def signedWeight {ι : Type*} (N cap : ℕ) (Q s0 : ℝ)
    (B : ι → ℕ) (weight : ι → ℝ) (a : SingletonAtom ι) : ℝ :=
  weight a.1 * atomRosser N (B a.1) cap a.2.2.1 Q (cutoff Q (B a.1) s0) a.2.2.2

def groupedCoeff {ι : Type*} (N cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
    (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ (singletonAtoms N cap Q s0 t E B).filter (fun a => fullModulus B a = m),
    signedWeight N cap Q s0 B weight a

/-- The actual grouped coefficient acts on any test of the physical
modulus, including a test supported only above the classical cutoff. -/
theorem weighted_test_eq_grouped {ι : Type*} (N cap : ℕ) (Q s0 : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (F : ℕ → ℝ) :
    (∑ j ∈ E, weight j * ∑ i : Fin 3,
      ∑ p ∈ primeWindow (B j * N) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)),
        ∑ k ∈ actualSmallRosserSupport ((B j * p) * N) cap (cutoff Q (B j) s0),
          atomRosser N (B j) cap p Q (cutoff Q (B j) s0) k * F ((B j * p) * k)) =
      ∑ m ∈ (singletonAtoms N cap Q s0 t E B).image (fullModulus B),
        groupedCoeff N cap Q s0 t E B weight m * F m := by
  let A := singletonAtoms N cap Q s0 t E B
  let G := fun a : SingletonAtom ι => signedWeight N cap Q s0 B weight a * F (fullModulus B a)
  have hsum : (∑ a ∈ A, G a) =
      ∑ j ∈ E, weight j * ∑ i : Fin 3,
        ∑ p ∈ primeWindow (B j * N) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)),
          ∑ k ∈ actualSmallRosserSupport ((B j * p) * N) cap (cutoff Q (B j) s0),
            atomRosser N (B j) cap p Q (cutoff Q (B j) s0) k * F ((B j * p) * k) := by
    dsimp only [A, singletonAtoms]
    simp only [sum_sigma, mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro p _
    calc
      _ = ∑ k ∈ actualSmallRosserSupport ((B j * p) * N) cap (cutoff Q (B j) s0),
          G ⟨j, i, p, k⟩ := by
        apply sum_subset (filter_subset _ _)
        intro k hk hk'
        have hzero : atomRosser N (B j) cap p Q (cutoff Q (B j) s0) k = 0 := by
          by_contra hn
          exact hk' (mem_filter.mpr ⟨hk, hn⟩)
        simp only [G, signedWeight, hzero, mul_zero, zero_mul]
      _ = _ := by
        apply sum_congr rfl
        intro k _
        simp only [G, signedWeight, fullModulus, mul_assoc]
  rw [← hsum]
  have hf := Finset.sum_fiberwise_of_maps_to (s := A) (t := A.image (fullModulus B))
    (g := fullModulus B) (fun a ha => mem_image_of_mem _ ha) G
  rw [← hf]
  apply sum_congr rfl
  intro m _
  unfold groupedCoeff
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  simp only [G, (mem_filter.mp ha).2]

/-- The exact signed error in the three-count theorem. Each old label is
summed with its own weight, even when products or windows coincide. -/
theorem weighted_remainder_eq_grouped {ι : Type*} (N cap : ℕ) (Q s0 : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) :
    (∑ j ∈ E, weight j * ∑ i : Fin 3, singletonRemainder N (B j) cap Q s0 (t i)) =
      ∑ m ∈ (singletonAtoms N cap Q s0 t E B).image (fullModulus B),
        groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N :=
  weighted_test_eq_grouped N cap Q s0 t E B weight (fun m => primeAPError N m N)

theorem activeAtom_modulus {ι : Type*} {N cap : ℕ} {Q s0 : ℝ} {t : Fin 3 → ℝ}
    {E : Finset ι} {B : ι → ℕ} {a : SingletonAtom ι}
    (ha : a ∈ singletonAtoms N cap Q s0 t E B)
    (hB : ∀ j ∈ E, 0 < B j) (hcop : ∀ j ∈ E, (B j).Coprime N) :
    0 < fullModulus B a ∧ ((fullModulus B a : ℕ) : ℝ) < Q ∧
      (fullModulus B a).Coprime N := by
  obtain ⟨j, i, p, k⟩ := a
  obtain ⟨hj, h⟩ := mem_sigma.mp ha
  obtain ⟨_, h⟩ := mem_sigma.mp h
  obtain ⟨hp, h⟩ := mem_sigma.mp h
  obtain ⟨hk, hactive⟩ := mem_filter.mp h
  obtain ⟨hpp, hc, _, _⟩ := mem_primeWindow.mp hp
  have hd := Nat.mul_pos (hB j hj) hpp.pos
  have hkpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1
    (Nat.pos_of_ne_zero (actualSmallPrimeProduct_ne_zero _ _ _))
  have hkcop := actualSmallRosserSupport_coprime_target _ _ _ hk
  refine ⟨Nat.mul_pos hd hkpos, active_native_modulus_lt hd hactive, ?_⟩
  exact ((hcop j hj).mul_left (hc.of_dvd_right (dvd_mul_left N _))).mul_left
    (hkcop.of_dvd_right (dvd_mul_left N _))

/-- Any cutoff of the actual modulus support preserves the same
coefficient. This is the split into the short and remaining sums. -/
theorem grouped_sum_split {ι : Type*} (N cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
    (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (X : ℝ) :
    (∑ j ∈ E, weight j * ∑ i : Fin 3, singletonRemainder N (B j) cap Q s0 (t i)) =
      (∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter
          (fun m : ℕ => (m : ℝ) ≤ X), groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N) +
        ∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter
          (fun m : ℕ => X < (m : ℝ)), groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N := by
  rw [weighted_remainder_eq_grouped]
  simpa only [not_le] using (sum_filter_add_sum_filter_not
    ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)) (fun m => (m : ℝ) ≤ X)
    (fun m => groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N)).symm

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
