import ImbalancedChen.P2EnhancedSingletonWholeCellCarrier

noncomputable section

open Finset ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonAffineGate ImbalancedChen.P2EnhancedSingletonSignedAP
open ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open scoped Classical

example {k r n N d : ℕ} (g : Grid k r n) :
    d ∈ singletonCellResidualProducts N g ↔
      Squarefree d ∧ d.primeFactors.card = r ∧
        ∀ i : Fin r, singletonRoughSlots d r i ∈
          actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (g (roughSlot k i)).val :=
  mem_singletonCellResidualProducts g

example {ι : Type} {k r N cap X n : ℕ}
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
          if Squarefree m then weight j * (-1 : ℝ) ^ r * singletonCellSmallTest N cap X r Q w m else 0 :=
  singleton_whole_cell_eq_marked_prime_boxes (X := X) hN ρ ell s₀ t i E b weight g hg hb hsf hcap assign

example {k r n : ℕ} {ρ ell s₀ t : ℝ}
    {g : Grid k r n} (hg : g ∈ innerCells k r n ρ ell s₀ t) :
    StrictAnti (fun i : Fin r => (g (roughSlot k i)).val) :=
  whole_cell_residual_labels_strictAnti hg

example {ι : Type} {k r N cap X n : ℕ}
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
              (if Squarefree (a * b' * d) then singletonCellSmallTest N cap X r Q w (a * b' * d) else 0) :=
  singleton_whole_cell_eq_native_tensor_of_parent_box (X := X) hN ρ ell s₀ t i E b weight g hg hb hsf hcap
    assign D A upper selected rest c

example {k r n : ℕ} (N : ℕ) (g : Grid k r n)
    (W : Fin k → Finset ℕ) :
    let P := actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n)
    let label := fun i : Fin k => (g (oldSlot (r := r) i)).val
    (∀ i, P (label i) ⊆ W i) →
    ((Fintype.piFinset W).filter (fun b => ∀ i, b i ∈ P (label i))).image List.ofFn =
      actualPrimeSlotBox P (List.ofFn label) :=
  singleton_parent_box_image N g W

#print axioms mem_singletonCellResidualProducts
#print axioms singleton_whole_cell_eq_marked_prime_boxes
#print axioms whole_cell_residual_labels_strictAnti
#print axioms singleton_whole_cell_eq_native_tensor_of_parent_box
#print axioms singleton_parent_box_image

end
