import ImbalancedChen.P2EnhancedSingletonSignedSupport
import ImbalancedChen.P2EnhancedSingletonSignedShort

open Finset Filter Wu2008DoubleSieve ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonSignedAP ImbalancedChen.P2EnhancedNegativeSingletonBase
open ImbalancedChen.P2EnhancedSingletonBaseIntegral ImbalancedChen.P2EnhancedTwentyOneManuscript
open ImbalancedChen.P2EnhancedTwentyOneSameQWeighted ImbalancedChen.P2EnhancedSelectedSortedDwellMerge
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open scoped Classical Topology

example {ι : Type*} (N cap : ℕ) (Q s0 : ℝ)
    (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (t : Fin 3 → ℝ) (m : ℕ) :
    groupedCoeff N cap Q s0 t E B weight m =
      ∑ a ∈ (singletonAtoms N cap Q s0 t E B).filter
          (fun a => (B a.1 * a.2.2.1) * a.2.2.2 = m),
        weight a.1 *
          actualSmallRosserMinus ((B a.1 * a.2.2.1) * N) cap (cutoff Q (B a.1) s0)
            (Q / ((B a.1 * a.2.2.1 : ℕ) : ℝ)) a.2.2.2 :=
  rfl

example {ι : Type*} (N cap : ℕ) (Q s0 : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) :
    (∑ j ∈ E, weight j * ∑ i : Fin 3, singletonRemainder N (B j) cap Q s0 (t i)) =
      ∑ m ∈ (singletonAtoms N cap Q s0 t E B).image (fullModulus B),
        groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N := by
  exact weighted_remainder_eq_grouped N cap Q s0 t E B weight

example {ι : Type*} {N cap : ℕ} {Q s0 : ℝ} {t : Fin 3 → ℝ}
    {E : Finset ι} {B : ι → ℕ} {a : SingletonAtom ι}
    (ha : a ∈ singletonAtoms N cap Q s0 t E B)
    (hB : ∀ j ∈ E, 0 < B j) (hcop : ∀ j ∈ E, (B j).Coprime N) :
    0 < fullModulus B a ∧ ((fullModulus B a : ℕ) : ℝ) < Q ∧
      (fullModulus B a).Coprime N := by
  exact activeAtom_modulus ha hB hcop

example {ι : Type*} (N cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
    (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (X : ℝ) :
    (∑ j ∈ E, weight j * ∑ i : Fin 3, singletonRemainder N (B j) cap Q s0 (t i)) =
      (∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter
          (fun m : ℕ => (m : ℝ) ≤ X), groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N) +
        ∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter
          (fun m : ℕ => X < (m : ℝ)), groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N := by
  exact grouped_sum_split N cap Q s0 t E B weight X

example {ι : Type*} {N cap : ℕ} {Q D s0 : ℝ} {t : Fin 3 → ℝ}
    {E : Finset ι} {B : ι → ℕ} {a : SingletonAtom ι}
    (ha : a ∈ singletonAtoms N cap Q s0 t E B) (hQD : Q ≤ D)
    (old : List ℕ) (S : ℕ → Prop) (hB : old.prod = B a.1) (hBsf : Squarefree (B a.1))
    (hR : 1 < Q / (B a.1 : ℝ)) (ht : 2 ≤ t a.2.1) (ht0 : t a.2.1 ≤ s0)
    (hgate : 2 ≤ s0 * (1 - 1 / t a.2.1))
    (holdPrime : ∀ p ∈ old, p.Prime) (holdSort : old.Pairwise (· ≥ ·))
    (holdWell : actualDwellSupport D old) (hgates : RemainingSquares D old S)
    (hselected : ∀ p, S p → p ∈ old) :
    let m := fullModulus B a
    let v := m.primeFactorsList.reverse
    actualDwellSupport D v ∧ Squarefree m ∧ v.Pairwise (· > ·) ∧
      selected v S = selected old S ∧
      actualDwellSupport (D / ((selected old S).prod : ℝ)) (remaining v S) ∧
      (remaining v S).prod = (remaining old S).prod * (a.2.2.1 * a.2.2.2) := by
  exact activeAtom_full_and_selected ha hQD old S hB hBsf hR ht ht0 hgate
    holdPrime holdSort holdWell hgates hselected

example {ι : Type*} {rank N cap m : ℕ} {eta W Q s0 : ℝ}
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
    (slot : ι → Fin rank → ℕ) (hslots : Set.InjOn slot (E : Set ι))
    (hN : 1 < N) (hm : 0 < m) (hmN : m ≤ N) (heta : 0 < eta) (hW : 0 ≤ W)
    (hprod : ∀ j ∈ E, (∏ i, slot j i) = B j)
    (hprime : ∀ j ∈ E, ∀ i, (slot j i).Prime)
    (hold : ∀ j ∈ E, ∀ i, (N : ℝ) ^ eta ≤ slot j i)
    (hcut : ∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0)
    (hweight : ∀ j ∈ E, |weight j| ≤ W) :
    |groupedCoeff N cap Q s0 t E B weight m| ≤
      W * (3 * ⌊1 / eta⌋₊ ^ rank * ⌊1 / eta⌋₊ : ℕ) := by
  exact groupedCoeff_abs_le_marked (cap := cap) t E B weight slot hslots hN hm hmN heta hW
    hprod hprime hold hcut hweight

example {ι : Type*} {rank : ℕ} {eta W U : ℝ}
    (heta : 0 < eta) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
        (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (slot : ι → Fin rank → ℕ),
        Q ≤ (N : ℝ) → Set.InjOn slot (E : Set ι) →
        (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) →
        (∀ j ∈ E, ∀ i, (N : ℝ) ^ eta ≤ slot j i) →
        (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0) →
        (∀ j ∈ E, |weight j| ≤ W) →
        |∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter
              (fun m => m ≤ panModulusCutoff N D),
            groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U := by
  exact short_marked_singleton_log_saving (ι := ι) (rank := rank) heta hW hU

example {ι : Type*} {rank : ℕ}
    {eta epsilon W U : ℝ} (heta : 0 < eta) (heps : 0 < epsilon) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧
      ∀ N cap : ℕ, T ≤ N → Even N →
        ∀ (Q s0 : ℝ) (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
          (slot : ι → Fin rank → ℕ),
        Q ≤ (N : ℝ) → s0 ≤ 5 →
        (∀ i, 2 ≤ t i ∧ t i ≤ s0 ∧ 2 ≤ s0 * (1 - 1 / t i)) →
        (∀ j ∈ E, 0 < B j ∧ 0 ≤ weight j ∧ 1 < Q / (B j : ℝ)) →
        (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0 ∧ cutoff Q (B j) s0 ≤ cap) →
        (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
        Set.InjOn slot (E : Set ι) → (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) → (∀ j ∈ E, weight j ≤ W) →
        ((∑ i : Fin 3, singletonBase s0 (t i)) - epsilon) *
          (4 * logarithmicIntegral N * ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
            ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) +
          (∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter
              (fun m => panModulusCutoff N D < m),
            groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N) -
          C * (N : ℝ) / Real.log (N : ℝ) ^ U ≤
        ∑ j ∈ E, weight j * ∑ i : Fin 3,
          manuscriptSingle N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)) := by
  exact three_negative_singletons_with_long_remainder (ι := ι) (rank := rank) heta heps hW hU

#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.weighted_remainder_eq_grouped
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.activeAtom_modulus
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.grouped_sum_split
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.activeAtom_full_and_selected
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.groupedCoeff_abs_le_marked
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.short_marked_singleton_log_saving
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.three_negative_singletons_with_long_remainder
#print axioms AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.richert418
