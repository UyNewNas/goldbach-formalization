import ImbalancedChen.P2EnhancedSingletonRoughEndpoints
import ImbalancedChen.P2EnhancedSingletonSignedShort

open Finset Wu2008DoubleSieve ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonSignedAP ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open ImbalancedChen.P2EnhancedSingletonBaseIntegral ImbalancedChen.P2EnhancedTwentyOneManuscript
open ImbalancedChen.P2EnhancedSelectedSortedDwellMerge
open ImbalancedChen.P5Z.OriginalOrdinaryBetaRegroup ImbalancedChen.P2EnhancedNativeLowerResidualFactor
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open scoped Classical

example (N cap : ℕ) {w Z : ℝ} (hwZ : w ≤ Z) :
    actualSmallRosserSupport N cap Z =
      smallRoughModuli (actualSmallRosserSupport N cap w) (roughSupport N cap w Z) := by
  exact nativeSupport_eq_products N cap hwZ

example (N cap : ℕ) {w Z : ℝ} (hwZ : w ≤ Z)
    (L : ℝ) (F : ℕ → ℝ) :
    (∑ q ∈ actualSmallRosserSupport N cap Z, actualSmallRosserMinus N cap Z L q * F q) =
      ∑ d ∈ roughSupport N cap w Z, lowerRoughWeight N cap w Z L d *
        ∑ e ∈ actualSmallRosserSupport N cap w, lowerResidualSmallWeight N cap w L d e * F (e * d) := by
  exact native_lower_test_residual_factor N cap hwZ L F

example {N cap r : ℕ} {w Z L : ℝ}
    (hwZ : w ≤ Z) (hr : r ∈ roughSupport N cap w Z)
    (h : lowerRoughWeight N cap w Z L r ≠ 0) :
    actualSmallRosserMinus N cap Z L r = lowerRoughWeight N cap w Z L r := by
  exact native_lower_at_active_rough hwZ hr h

example (N cap d : ℕ) {w z Q : ℝ}
    (hd : RoughPrimeSupportedAt w d) (hwz : w ≤ z) (F : ℕ → ℝ) :
    (∑ k ∈ actualSmallRosserSupport (d * N) cap z,
      actualSmallRosserMinus (d * N) cap z (Q / (d : ℝ)) k * F (d * k)) =
      ∑ r ∈ roughSupport (d * N) cap w z,
        lowerRoughWeight (d * N) cap w z (Q / (d : ℝ)) r *
          ∑ e ∈ actualSmallRosserSupport N cap w,
            (if Even r.primeFactors.card then actualSmallRosserMinus N cap w (Q / ((d * r : ℕ) : ℝ)) e
              else actualSmallRosserPlus N cap w (Q / ((d * r : ℕ) : ℝ)) e) * F ((d * r) * e) := by
  exact child_native_test_eq_rough_small N cap d hd hwz F

example {ι : Type*} {N cap p r : ℕ} {Q s0 w : ℝ}
    {t : Fin 3 → ℝ} {E : Finset ι} {B : ι → ℕ} {j : ι} {i : Fin 3}
    (hj : j ∈ E) (hp : p ∈ primeWindow (B j * N) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)))
    (hw : w ≤ cutoff Q (B j) s0)
    (hr : r ∈ roughSupport ((B j * p) * N) cap w (cutoff Q (B j) s0))
    (ha : lowerRoughWeight ((B j * p) * N) cap w (cutoff Q (B j) s0)
      (Q / ((B j * p : ℕ) : ℝ)) r ≠ 0) :
    (⟨j, i, p, r⟩ : SingletonAtom ι) ∈ singletonAtoms N cap Q s0 t E B := by
  exact active_rough_mem_singletonAtoms hj hp hw hr ha

example {ι : Type*} (N cap X : ℕ) (Q s0 w : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
    (hB : ∀ j ∈ E, RoughPrimeSupportedAt w (B j))
    (hw : ∀ j ∈ E, w ≤ cutoff Q (B j) s0) :
    (∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter (fun m => X < m),
      groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N) =
      ∑ j ∈ E, weight j * ∑ i : Fin 3, singletonSplitTest N (B j) cap Q s0 (t i) w
        (fun m => if X < m then primeAPError N m N else 0) := by
  exact long_remainder_eq_rough_small N cap X Q s0 w t E B weight hB hw

example {ι : Type*} {N cap p r : ℕ}
    {Q s0 x rho tau lam cover : ℝ} {t : Fin 3 → ℝ} {E : Finset ι} {B : ι → ℕ} {j : ι} {i : Fin 3}
    (hj : j ∈ E) (hp : p ∈ primeWindow (B j * N) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)))
    (hx : 1 < x) (hrho : 0 < rho) (htau : 0 ≤ tau) (hlam : lam ≤ 5 / 8)
    (hw : x ^ rho ≤ cutoff Q (B j) s0) (hQ : Q ≤ x ^ lam)
    (hBrough : RoughPrimeSupportedAt (x ^ rho) (B j))
    (hr : r ∈ roughSupport ((B j * p) * N) cap (x ^ rho) (cutoff Q (B j) s0))
    (ha : lowerRoughWeight ((B j * p) * N) cap (x ^ rho) (cutoff Q (B j) s0)
      (Q / ((B j * p : ℕ) : ℝ)) r ≠ 0)
    (old : List ℕ) (S : ℕ → Prop) (hB : old.prod = B j) (hBsf : Squarefree (B j))
    (hR : 1 < Q / (B j : ℝ)) (ht : 2 ≤ t i) (ht0 : t i ≤ s0) (hgate : 2 ≤ s0 * (1 - 1 / t i))
    (holdPrime : ∀ q ∈ old, q.Prime) (holdSort : old.Pairwise (· ≥ ·))
    (holdWell : actualDwellSupport (x ^ lam) old) (hgates : RemainingSquares (x ^ lam) old S)
    (hselected : ∀ q, S q → q ∈ old)
    (upper : ℕ → ℕ)
    (hsize : ∀ q ∈ (B j * p * r).primeFactorsList.reverse,
      q ≤ upper q ∧ (upper q : ℝ) ≤ x ^ tau * (q : ℝ))
    (hbudget : lam + tau * ((actualRoughVectorRankBound rho : ℝ) + 1) ≤ cover) :
    let v := (B j * p * r).primeFactorsList.reverse
    let A := ((selected old S).map upper).prod
    v.length ≤ actualRoughVectorRankBound rho ∧
      actualDwellSupport (x ^ cover) (v.map upper) ∧
      0 < A ∧ actualDwellSupport (x ^ cover / (A : ℝ)) ((remaining v S).map upper) := by
  exact active_rough_endpoint_support hj hp hx hrho htau hlam hw hQ hBrough hr ha
    old S hB hBsf hR ht ht0 hgate holdPrime holdSort holdWell hgates hselected upper hsize hbudget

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
          (∑ j ∈ E, weight j * ∑ i : Fin 3,
            singletonSplitTest N (B j) cap Q s0 (t i) ((N : ℝ) ^ eta)
              (fun m => if panModulusCutoff N D < m then primeAPError N m N else 0)) -
          C * (N : ℝ) / Real.log (N : ℝ) ^ U ≤
        ∑ j ∈ E, weight j * ∑ i : Fin 3,
          manuscriptSingle N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)) := by
  obtain ⟨D, hD, C, hC, T, hT, h⟩ :=
    three_negative_singletons_with_long_remainder (ι := ι) (rank := rank) heta heps hW hU
  refine ⟨D, hD, C, hC, T, hT, ?_⟩
  intro N cap hN he Q s0 t E B weight slot hQN hs ht hB hcut hold hslots hprod hp hcop hweight
  rw [← long_remainder_eq_rough_small N cap (panModulusCutoff N D) Q s0 ((N : ℝ) ^ eta)
    t E B weight (fun j hj => ⟨(hB j hj).1.ne', hold j hj⟩) (fun j hj => (hcut j hj).1)]
  exact h N cap hN he Q s0 t E B weight slot hQN hs ht hB hcut hold hslots hprod hp hcop hweight

#print axioms ImbalancedChen.P5Z.OriginalOrdinaryBetaRegroup.nativeSupport_eq_products
#print axioms ImbalancedChen.P2EnhancedNativeLowerResidualFactor.native_lower_test_residual_factor
#print axioms ImbalancedChen.P2EnhancedNativeLowerResidualFactor.native_lower_at_active_rough
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.child_native_test_eq_rough_small
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.active_rough_mem_singletonAtoms
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.long_remainder_eq_rough_small
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.active_rough_endpoint_support
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.weighted_remainder_eq_grouped
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.three_negative_singletons_with_long_remainder
#print axioms ImbalancedChen.OriginalSelectedEndpointQuotientInflation20261026b.selected_endpoint_quotient_support
