import ImbalancedChen.P2EnhancedSingletonCrossingLong

noncomputable section

open Finset ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonAffineGate ImbalancedChen.P2EnhancedSingletonSignedAP
open ImbalancedChen.P2EnhancedNativeLowerResidualFactor ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open Wu2008DoubleSieve
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

example {ι : Type} (N cap X : ℕ) (Q s₀ w : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
    (hB : ∀ j ∈ E, RoughPrimeSupportedAt w (B j)) (hw : ∀ j ∈ E, w ≤ cutoff Q (B j) s₀) :
    (∑ m ∈ ((singletonAtoms N cap Q s₀ t E B).image (fullModulus B)).filter (fun m => X < m),
      groupedCoeff N cap Q s₀ t E B weight m * primeAPError N m N) =
      ∑ a ∈ singletonRoughAtoms N cap Q s₀ w t E B, singletonRoughLongValue N cap X Q s₀ w B weight a :=
  long_remainder_eq_sum_roughAtoms N cap X Q s₀ w t E B weight hB hw

example {ι : Type} {k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ : ℝ) (hell : ell < 1) (hs : 0 < s₀)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) (hgate : ∀ i, 2 ≤ s₀ * (1 - 1 / t i))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, ∀ i : Fin 3,
      ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
        ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
        ∀ (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ)
          (R : Finset (SingletonAtom ι)),
        let B := fun j => ∏ u, b j u
        let Q := (N : ℝ) ^ ell
        let w := (N : ℝ) ^ ρ
        let p := fun (a : SingletonAtom ι) => a.2.2.1
        let d := fun (a : SingletonAtom ι) => a.2.2.2
        let coeff := fun (a : SingletonAtom ι) =>
          lowerRoughWeight ((B a.1 * p a) * N) cap w (cutoff Q (B a.1) s₀)
            (Q / ((B a.1 * p a : ℕ) : ℝ)) (d a)
        Set.InjOn b (E : Set ι) →
        (∀ j ∈ E, |weight j| ≤ 1) →
        (∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N ∧ w ≤ (b j u : ℝ)) →
        (∀ j ∈ E, w ≤ cutoff Q (B j) s₀) →
        (∀ a ∈ R, a.2.1 = i ∧ a ∈ singletonAtoms N cap Q s₀ t E B ∧
          (d a).primeFactors.card = r ∧ coeff a ≠ 0) →
        ∀ assign : SingletonAtom ι → Grid k r n,
        (∀ a ∈ R, actualPrimeTupleLog N (primeSlots (b a.1) (p a) (singletonRoughSlots (d a) r)) ∈
          logPrimeMeshCell 0 1 n (assign a)) →
        |∑ a ∈ R.filter (fun a => assign a ∉ innerCells k r n ρ ell s₀ (t i)),
          weight a.1 * coeff a * singletonCellSmallTest N cap (panModulusCutoff N D)
            (d a).primeFactors.card Q w (fullModulus B a)| ≤
          eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) :=
  exists_singleton_actual_crossing_long_abs_le (ι := ι) (k := k) hρ hρ₁ ell s₀ hell hs t ht hgate eps heps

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
      ∃ assign : (u : J) → SingletonAtom ι → Grid k u.2.val n,
        (∀ u a, a ∈ R u → actualPrimeTupleLog N
          (primeSlots (b a.1) a.2.2.1 (singletonRoughSlots a.2.2.2 u.2.val)) ∈
            logPrimeMeshCell 0 1 n (assign u a)) ∧
        let inner := fun u : J => innerCells k u.2.val n ρ ell s₀ (t u.1)
        let cross := ∑ u : J, ∑ a ∈ (R u).filter (fun a => assign u a ∉ inner u), F a
        (∑ m ∈ ((singletonAtoms N cap Q s₀ t E B).image (fullModulus B)).filter (fun m => X < m),
          groupedCoeff N cap Q s₀ t E B weight m * primeAPError N m N) =
          (∑ u : J, ∑ g ∈ inner u, ∑ a ∈ (R u).filter (fun a => assign u a = g), F a) + cross ∧
        |cross| ≤ eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) :=
  exists_singleton_long_grouped_eq_cells_add_crossing (ι := ι) (k := k) hρ hρ₁ ell s₀ hell hs t ht hgate eps heps

#print axioms long_remainder_eq_sum_roughAtoms
#print axioms exists_singleton_actual_crossing_long_abs_le
#print axioms exists_singleton_long_grouped_eq_cells_add_crossing

end
