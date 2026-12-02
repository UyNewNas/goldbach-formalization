import ImbalancedChen.P2EnhancedSingletonCrossingShort

open Finset Filter ImbalancedChen Wu2008DoubleSieve
open ImbalancedChen.P2EnhancedSingletonSignedAP ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open ImbalancedChen.P2EnhancedNativeLowerResidualFactor
open ImbalancedChen.P5Z.OriginalOrdinaryBetaRegroup
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open scoped Classical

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
        (∑ a ∈ (singletonAtoms N cap Q s0 t E B).filter
              (fun a => fullModulus B a ≤ panModulusCutoff N D),
            |signedWeight N cap Q s0 B weight a * primeAPError N (fullModulus B a) N|) ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U := by
  exact short_marked_singleton_atom_abs_sum_log_saving (ι := ι) (rank := rank) heta hW hU

example {N d cap p r e : ℕ} {Q z w : ℝ}
    (hd : RoughPrimeSupportedAt w (d * p)) (hwz : w ≤ z)
    (hr : r ∈ roughSupport ((d * p) * N) cap w z) (he : e ∈ actualSmallRosserSupport N cap w) :
    atomRosser N d cap p Q z (r * e) =
      lowerRoughWeight ((d * p) * N) cap w z (Q / ((d * p : ℕ) : ℝ)) r *
        lowerResidualSmallWeight N cap w (Q / ((d * p : ℕ) : ℝ)) r e := by
  exact atomRosser_eq_rough_mul_small hd hwz hr he

example
    (N cap rank : ℕ) (Q w : ℝ) (m : ℕ) (hm : RoughPrimeSupportedAt w m) :
    singletonCellUncutTest N cap rank Q w m =
      singletonCellSignedCount N cap rank Q w m -
      logarithmicIntegral N / Nat.totient m * singletonCellSmallDensity N cap rank w (Q / (m : ℝ)) := by
  exact singletonCellUncutTest_eq_count_sub_centre N cap rank Q w m hm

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
        |∑ a ∈ R,
          let m := fullModulus B a
          let z := cutoff Q (B a.1) s0
          let m₀ := (B a.1 * a.2.2.1)
          let d := a.2.2.2
          weight a.1 * lowerRoughWeight (m₀ * N) cap w z (Q / (m₀ : ℝ)) d *
            (singletonCellSignedCount N cap d.primeFactors.card Q w m -
              logarithmicIntegral N / Nat.totient m *
                singletonCellSmallDensity N cap d.primeFactors.card w (Q / (m : ℝ)) -
              singletonCellSmallTest N cap X d.primeFactors.card Q w m)| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U := by
  exact short_native_rough_rows_log_saving (ι := ι) (rank := rank) hrho hW hU

#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.short_marked_singleton_atom_abs_sum_log_saving
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.short_marked_singleton_log_saving
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.three_negative_singletons_with_long_remainder
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.atomRosser_eq_rough_mul_small
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonCellUncutTest_eq_count_sub_centre
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.short_native_rough_rows_log_saving
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.exists_singleton_crossing_uncut_centre_le
