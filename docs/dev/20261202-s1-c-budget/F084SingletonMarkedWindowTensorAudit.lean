import ImbalancedChen.P2EnhancedSingletonMarkedWindowTensor

noncomputable section

open Finset ImbalancedChen Wu2008DoubleSieve
open ImbalancedChen.P2EnhancedSingletonAffineGate ImbalancedChen.P2EnhancedSingletonSignedAP
open ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open scoped Classical

example {k : ℕ} (W : Fin k → Finset ℕ) (F : ℕ → ℝ) :
    (∑ d ∈ (boxConvolutionSupport W).filter Squarefree, (convolutionCoeff W d : ℝ) * F d) =
      ∑ b ∈ (Fintype.piFinset W).filter (fun b => Squarefree (∏ j, b j)), F (∏ j, b j) :=
  singleton_marked_parent_squarefree_fibres W F

example {k r N n : ℕ} (hN : 1 ≤ N)
    (g : Grid k r n) (W : Fin k → Finset ℕ) (group : List (Slot k r)) (d : ℕ) :
    |singletonMarkedWindowGamma N g W group d| ≤ 1 :=
  singletonMarkedWindowGamma_abs_le_one hN g W group d

example {k r n N : ℕ}
    (g : Grid k r n) (W : Fin k → Finset ℕ) (group : List (Slot k r)) (d : ℕ)
    (hd : singletonMarkedWindowGamma N g W group d ≠ 0) :
    let τ := logPrimeMeshStep 0 1 n
    let upper := fun s : Slot k r => Nat.ceil ((N : ℝ) ^ (τ * (((g s).val : ℝ) + 1)))
    0 < d ∧ d.Coprime N ∧ d ≤ (group.map upper).prod :=
  singletonMarkedWindowGamma_support g W group d hd

example {k r N cap X n : ℕ}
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
        (-1 : ℝ) ^ r * (if Squarefree ps.prod then singletonCellSmallTest N cap X r Q w ps.prod else 0) :=
  singleton_whole_cell_eq_original_window_box (X := X) hN ρ ell s₀ t i W g hg hprime assign

example {k r n : ℕ} {ρ ell s₀ t : ℝ}
    (g : Grid k r n) (hg : g ∈ innerCells k r n ρ ell s₀ t) :
    actualPrimeFineWordMultiplicity (List.ofFn (fun i : Fin r => (g (roughSlot k i)).val)) = 1 :=
  singleton_whole_cell_residual_factorial_eq_one g hg

example {k r N cap X n : ℕ}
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
              (if Squarefree (a * b * d) then singletonCellSmallTest N cap X r Q w (a * b * d) else 0) :=
  singleton_whole_cell_eq_original_window_tensor (X := X) hN ρ ell s₀ t i W g hg hprime assign
    D A upper selected rest

#print axioms singleton_marked_parent_squarefree_fibres
#print axioms singletonMarkedWindowGamma_abs_le_one
#print axioms singletonMarkedWindowGamma_support
#print axioms singleton_whole_cell_eq_original_window_box
#print axioms singleton_whole_cell_residual_factorial_eq_one
#print axioms singleton_whole_cell_eq_original_window_tensor

end
