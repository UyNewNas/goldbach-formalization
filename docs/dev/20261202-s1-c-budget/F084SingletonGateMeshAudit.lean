import ImbalancedChen.P2EnhancedSingletonGateMesh

open Finset ImbalancedChen Wu2008DoubleSieve
open ImbalancedChen.P2EnhancedSingletonAffineGate ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open ImbalancedChen.P2EnhancedNativeLowerResidualFactor ImbalancedChen.P2EnhancedSingletonSignedAP
open scoped Classical

example {k r N cap : ℕ} (hN : 1 < N)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (p : ℕ) (q : Fin r → ℕ)
    (hp : p.Prime) (hq : ∀ i, (q i).Prime) (ρ ell s₀ t : ℝ) :
    let B := ∏ i, b i
    let Q := (N : ℝ) ^ ell
    let z := cutoff Q B s₀
    let v := actualPrimeTupleLog N (primeSlots b p q)
    (p ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti q ∧
      lowerRoughWeight ((B * p) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p : ℕ) : ℝ))
        (∏ i, q i) ≠ 0) ↔
      p.Coprime (B * N) ∧ (∀ i, q i < cap ∧ ¬q i ∣ (B * p) * N) ∧
        region (k := k) (r := r) ρ ell s₀ t v := by
  exact arithmetic_iff_region hN b hb p q hp hq ρ ell s₀ t

example {k r N cap : ℕ} (hN : 1 < N)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (hsB : Squarefree (∏ i, b i))
    (p : ℕ) (q : Fin r → ℕ) (hp : p.Prime) (hq : ∀ i, (q i).Prime) (ρ ell s₀ t : ℝ) :
    let B := ∏ i, b i
    let d := ∏ i, q i
    let Q := (N : ℝ) ^ ell
    let z := cutoff Q B s₀
    let v := actualPrimeTupleLog N (primeSlots b p q)
    (if p ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti q then
      lowerRoughWeight ((B * p) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p : ℕ) : ℝ)) d else 0) =
      if Squarefree ((B * p) * d) ∧ ¬p ∣ N ∧ (∀ i, q i < cap ∧ ¬q i ∣ N) ∧
        region (k := k) (r := r) ρ ell s₀ t v then (-1 : ℝ) ^ r else 0 := by
  exact arithmetic_coefficient_eq_sign hN b hb hsB p q hp hq ρ ell s₀ t

example {k r : ℕ} (ρ ell s₀ t : ℝ) (hs : 0 < s₀) (ht : 0 < t) (v : Slot k r → ℝ) :
    region (k := k) (r := r) ρ ell s₀ t v ↔ ∀ g, gateHolds (k := k) ρ ell s₀ t v g := by
  exact region_iff_all_rows (k := k) (r := r) ρ ell s₀ t hs ht v

example {k r n : ℕ} {ρ ell s₀ t : ℝ} (hs : 0 < s₀) (ht : 0 < t)
    {v : Slot k r → ℝ} {j : Grid k r n} (hv : v ∈ logPrimeMeshCell 0 1 n j)
    (hgood : region (k := k) (r := r) ρ ell s₀ t v)
    (hnot : j ∉ innerCells k r n ρ ell s₀ t) : wallReserve (k := k) (r := r) n ρ ell s₀ t v := by
  exact outside_inner_has_wall (k := k) (r := r) hs ht hv hgood hnot

example {k r N cap : ℕ} (hN : 1 < N)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (p : ℕ) (q : Fin r → ℕ)
    (hp : p.Prime) (hq : ∀ i, (q i).Prime) (ρ ell s₀ t : ℝ) (n : ℕ)
    (hell : ell ≤ 1) (hs : 0 < s₀) (ht : 0 < t)
    (ha : let B := ∏ i, b i
      let Q := (N : ℝ) ^ ell
      let z := cutoff Q B s₀
      p ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti q ∧
        lowerRoughWeight ((B * p) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p : ℕ) : ℝ))
          (∏ i, q i) ≠ 0) :
    let v := actualPrimeTupleLog N (primeSlots b p q)
    ∃! j : Grid k r n, v ∈ logPrimeMeshCell 0 1 n j ∧
      (j ∈ innerCells k r n ρ ell s₀ t ∨ wallReserve (k := k) (r := r) n ρ ell s₀ t v) := by
  exact arithmetic_cell_or_wall hN b hb p q hp hq ρ ell s₀ t n hell hs ht ha

example {d N n : ℕ} (hN : 1 < N) (P : Fin d → ℕ)
    (hp : ∀ i, (P i).Prime ∧ ¬P i ∣ N) (j : Fin d → Fin (n + 1)) :
    actualPrimeTupleLog N P ∈ logPrimeMeshCell 0 1 n j ↔
      ∀ i, P i ∈ actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (j i).val := by
  exact mesh_iff_prime_labels hN P hp j

example {ι : Type*} {k r N cap X : ℕ} (hN : 1 < N)
    (E : Finset ι) (b : ι → Fin k → ℕ) (p : ι → ℕ) (q : ι → Fin r → ℕ)
    (weight : ι → ℝ) (ρ ell s₀ t : ℝ) (n : ℕ) (hell : ell ≤ 1) (hs : 0 < s₀) (ht : 0 < t)
    (hb : ∀ j ∈ E, ∀ i, 0 < b j i) (hp : ∀ j ∈ E, (p j).Prime) (hq : ∀ j ∈ E, ∀ i, (q j i).Prime)
    (ha : ∀ j ∈ E, let B := ∏ i, b j i
      let Q := (N : ℝ) ^ ell
      let z := cutoff Q B s₀
      p j ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti (q j) ∧
        lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p j : ℕ) : ℝ))
          (∏ i, q j i) ≠ 0) :
    let values := fun j : ι =>
      let B := ∏ i, b j i
      let d := ∏ i, q j i
      let Q := (N : ℝ) ^ ell
      weight j * (lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) (cutoff Q B s₀)
        (Q / ((B * p j : ℕ) : ℝ)) d *
          singletonCellSmallTest N cap X d.primeFactors.card Q ((N : ℝ) ^ ρ) ((B * p j) * d))
    let inner := innerCells k r n ρ ell s₀ t
    ∃ assign : ι → Grid k r n,
      (∀ j ∈ E, actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)) ∈ logPrimeMeshCell 0 1 n (assign j)) ∧
      (∀ j ∈ E, assign j ∉ inner → wallReserve (k := k) (r := r) n ρ ell s₀ t
        (actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)))) ∧
      (∑ j ∈ E, values j) =
        (∑ g ∈ inner, ∑ j ∈ E.filter (fun j => assign j = g), values j) +
          ∑ j ∈ E.filter (fun j => assign j ∉ inner), values j := by
  exact signed_rows_inner_plus_crossing (X := X) hN E b p q weight ρ ell s₀ t n hell hs ht hb hp hq ha

/-- Apply the original coefficient identity on a complete fine-label
cell, with the target mask supplied by the same alphabet as the tensor. -/
example {k r N cap n : ℕ} (hN : 1 < N) (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ)
    (hsB : Squarefree (∏ i, b i)) (ρ ell s₀ t : ℝ) (j : Grid k r n)
    (hj : j ∈ innerCells k r n ρ ell s₀ t)
    (hB : ∀ i, primeSlots b p q i ∈ actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (j i).val) :
    let B := ∏ i, b i
    let d := ∏ i, q i
    let Q := (N : ℝ) ^ ell
    let z := cutoff Q B s₀
    (if p ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti q then
      lowerRoughWeight ((B * p) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p : ℕ) : ℝ)) d else 0) =
      if Squarefree ((B * p) * d) ∧ (∀ i, q i < cap) then (-1 : ℝ) ^ r else 0 := by
  dsimp only
  have hP (i : Slot k r) : (primeSlots b p q i).Prime ∧ ¬primeSlots b p q i ∣ N :=
    ⟨(mem_actualPrimeFineLabelFinset.mp (hB i)).1, (mem_actualPrimeFineLabelFinset.mp (hB i)).2.1⟩
  have hb (i : Fin k) : 0 < b i := by
    simpa only [primeSlots_old] using (hP (oldSlot (r := r) i)).1.pos
  have hp : p.Prime ∧ ¬p ∣ N := by simpa only [primeSlots_inserted] using hP (insertedSlot k r)
  have hq (i : Fin r) : (q i).Prime ∧ ¬q i ∣ N := by
    simpa only [primeSlots_rough] using hP (roughSlot k i)
  have hv := (mesh_iff_prime_labels hN (primeSlots b p q) hP j).mpr hB
  have hreg := (mem_filter.mp hj).2 _ hv
  have hqN : ∀ i, ¬q i ∣ N := fun i => (hq i).2
  rw [arithmetic_coefficient_eq_sign hN b hb hsB p q hp.1 (fun i => (hq i).1) ρ ell s₀ t]
  simp [hp.2, hreg, hqN]

#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.arithmetic_iff_region
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.arithmetic_coefficient_eq_sign
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.region_iff_all_rows
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.outside_inner_has_wall
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.arithmetic_cell_or_wall
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.mesh_iff_prime_labels
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.signed_rows_inner_plus_crossing
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.long_remainder_eq_rough_small
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.marked_singleton_cell_native_tensor
