import ImbalancedChen.P2EnhancedSingletonWholeCellLower

noncomputable section

open Finset Filter ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonAffineGate ImbalancedChen.P2EnhancedSingletonSignedAP
open ImbalancedChen.P2EnhancedNativeLowerResidualFactor ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open ImbalancedChen.P2EnhancedSingletonBaseIntegral (singletonBase)
open ImbalancedChen.P2EnhancedTwentyOneManuscript (manuscriptSingle)
open ImbalancedChen.P5Z.OriginalOrdinaryBetaRegroup (roughSupport)
open Wu2008DoubleSieve
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical Topology

example {ι : Type*} (N cap X : ℕ) (Q s0 : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) :
    |∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter (fun m => m ≤ X),
      groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N| ≤
      ∑ a ∈ (singletonAtoms N cap Q s0 t E B).filter (fun a => fullModulus B a ≤ X),
        |signedWeight N cap Q s0 B weight a * primeAPError N (fullModulus B a) N| :=
  grouped_short_abs_le_atom_abs_sum N cap X Q s0 t E B weight

example {ι : Type*} {rank : ℕ} {rho W U : ℝ}
    (hrho : 0 < rho) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
        (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (slot : ι → Fin rank → ℕ)
        (R : Finset (SingletonAtom ι)),
        let w := (N : ℝ) ^ rho
        let X := panModulusCutoff N D
        Q ≤ (N : ℝ) → Set.InjOn slot (E : Set ι) →
        (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) →
        (∀ j ∈ E, ∀ i, w ≤ slot j i) →
        (∀ j ∈ E, RoughPrimeSupportedAt w (B j)) →
        (∀ j ∈ E, w ≤ cutoff Q (B j) s0) →
        (∀ j ∈ E, |weight j| ≤ W) →
        (∀ a ∈ R, a ∈ singletonAtoms N cap Q s0 t E B ∧
          a.2.2.2 ∈ roughSupport ((B a.1 * a.2.2.1) * N) cap w (cutoff Q (B a.1) s0)) →
        (|∑ a ∈ R,
          let m := fullModulus B a
          let z := cutoff Q (B a.1) s0
          let m₀ := (B a.1 * a.2.2.1)
          let d := a.2.2.2
          weight a.1 * lowerRoughWeight (m₀ * N) cap w z (Q / (m₀ : ℝ)) d *
            (singletonCellSignedCount N cap d.primeFactors.card Q w m -
              logarithmicIntegral N / Nat.totient m *
                singletonCellSmallDensity N cap d.primeFactors.card w (Q / (m : ℝ)) -
              singletonCellSmallTest N cap X d.primeFactors.card Q w m)| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U) ∧
        (|∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter (fun m => m ≤ X),
          groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U) :=
  short_native_rough_rows_log_saving_with_grouped (ι := ι) (rank := rank) hrho hW hU

example {ι : Type} {k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ : ℝ) (hell : ell < 1) (hs : 0 < s₀)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) (hgate : ∀ i, 2 ≤ s₀ * (1 - 1 / t i))
    (eps : ℝ) (heps : 0 < eps) :
    let J := Fin 3 × Fin (⌊1 / ρ⌋₊ + 1)
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
      ∀ (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ),
      let B := fun j => ∏ u, b j u
      let Q := (N : ℝ) ^ ell
      let w := (N : ℝ) ^ ρ
      let X := panModulusCutoff N D
      let R := fun u : J => (singletonRoughAtoms N cap Q s₀ w t E B).filter
        (fun a => a.2.1 = u.1 ∧ a.2.2.2.primeFactors.card = u.2.val)
      let F := singletonRoughLongValue N cap X Q s₀ w B weight
      Set.InjOn b (E : Set ι) →
      (∀ j ∈ E, |weight j| ≤ 1) →
      (∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N ∧ w ≤ (b j u : ℝ)) →
      (∀ j ∈ E, w ≤ cutoff Q (B j) s₀) →
      (∃ assign : (u : J) → SingletonAtom ι → Grid k u.2.val n,
        (∀ u a, a ∈ R u → actualPrimeTupleLog N
          (primeSlots (b a.1) a.2.2.1 (singletonRoughSlots a.2.2.2 u.2.val)) ∈
            logPrimeMeshCell 0 1 n (assign u a)) ∧
        let inner := fun u : J => innerCells k u.2.val n ρ ell s₀ (t u.1)
        let cross := ∑ u : J, ∑ a ∈ (R u).filter (fun a => assign u a ∉ inner u), F a
        (∑ m ∈ ((singletonAtoms N cap Q s₀ t E B).image (fullModulus B)).filter (fun m => X < m),
          groupedCoeff N cap Q s₀ t E B weight m * primeAPError N m N) =
          (∑ u : J, ∑ g ∈ inner u, ∑ a ∈ (R u).filter (fun a => assign u a = g), F a) + cross ∧
        |cross| ≤ eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ))) ∧
      (|∑ m ∈ ((singletonAtoms N cap Q s₀ t E B).image (fullModulus B)).filter (fun m => m ≤ X),
        groupedCoeff N cap Q s₀ t E B weight m * primeAPError N m N| ≤
        eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ))) :=
  exists_singleton_grouped_short_and_long_cells (ι := ι) (k := k) hρ hρ₁ ell s₀ hell hs t ht hgate eps heps

example {ι : Type} {k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ : ℝ) (hell : ell < 1) (hs : 0 < s₀) (hs₅ : s₀ ≤ 5)
    (t : Fin 3 → ℝ) (ht : ∀ i, 2 ≤ t i ∧ t i ≤ s₀ ∧ 2 ≤ s₀ * (1 - 1 / t i))
    (epsMain epsError : ℝ) (hepsMain : 0 < epsMain) (hepsError : 0 < epsError) :
    let J := Fin 3 × Fin (⌊1 / ρ⌋₊ + 1)
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
      ∀ (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ),
      let B := fun j => ∏ u, b j u
      let Q := (N : ℝ) ^ ell
      let w := (N : ℝ) ^ ρ
      let X := panModulusCutoff N D
      let R := fun u : J => (singletonRoughAtoms N cap Q s₀ w t E B).filter
        (fun a => a.2.1 = u.1 ∧ a.2.2.2.primeFactors.card = u.2.val)
      let F := singletonRoughLongValue N cap X Q s₀ w B weight
      Set.InjOn b (E : Set ι) →
      (∀ j ∈ E, 0 ≤ weight j ∧ weight j ≤ 1 ∧ 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N ∧ w ≤ (b j u : ℝ)) →
      (∀ j ∈ E, w ≤ cutoff Q (B j) s₀ ∧ cutoff Q (B j) s₀ ≤ (cap : ℝ)) →
      ∃ assign : (u : J) → SingletonAtom ι → Grid k u.2.val n,
        (∀ u a, a ∈ R u → actualPrimeTupleLog N
          (primeSlots (b a.1) a.2.2.1 (singletonRoughSlots a.2.2.2 u.2.val)) ∈
            logPrimeMeshCell 0 1 n (assign u a)) ∧
        let inner := fun u : J => innerCells k u.2.val n ρ ell s₀ (t u.1)
        ((∑ i : Fin 3, singletonBase s₀ (t i)) - epsMain) *
          (4 * logarithmicIntegral N * ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
            ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) +
          (∑ u : J, ∑ g ∈ inner u, ∑ a ∈ (R u).filter (fun a => assign u a = g), F a) -
          epsError * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) ≤
        ∑ j ∈ E, weight j * ∑ i : Fin 3,
          manuscriptSingle N (B j) (cutoff Q (B j) s₀) (cutoff Q (B j) (t i)) :=
  three_negative_singletons_with_whole_cell_remainder (ι := ι) (k := k) hρ hρ₁ ell s₀ hell hs hs₅ t ht
    epsMain epsError hepsMain hepsError

#print axioms grouped_short_abs_le_atom_abs_sum
#print axioms short_native_rough_rows_log_saving_with_grouped
#print axioms exists_singleton_grouped_short_and_long_cells
#print axioms three_negative_singletons_with_whole_cell_remainder

end
