import ImbalancedChen.P2EnhancedSingletonSignedAP
import ImbalancedChen.P2EnhancedNativeLowerResidualFactor

/-!
The long signed singleton error on the exact rough and small carriers.
All inserted and marked primes lie on or above the common cutoff, so the
small prime universe depends on N alone. The small level and parity retain
the original rough state.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P5Z.OriginalOrdinaryBetaRegroup P2EnhancedNativeLowerResidualFactor
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

private theorem small_product_ignores_rough_mask {N cap d : ℕ} {w : ℝ}
    (hd : RoughPrimeSupportedAt w d) :
    actualSmallPrimeProduct (d * N) cap w = actualSmallPrimeProduct N cap w := by
  unfold actualSmallPrimeProduct
  congr 1
  ext q
  simp only [mem_actualSmallPrimeFinset]
  constructor
  · rintro ⟨hcap, hp, hcop, hw⟩
    exact ⟨hcap, hp, fun h => hcop (h.trans (dvd_mul_left N d)), hw⟩
  · rintro ⟨hcap, hp, hcop, hw⟩
    have hq : ¬ q ∣ d := fun h =>
      (not_lt_of_ge (hd.2 q (Nat.mem_primeFactors.mpr ⟨hp, h, hd.1⟩))) hw
    exact ⟨hcap, hp, fun h => (hp.dvd_mul.mp h).elim hq hcop, hw⟩

/-- The split native atom has its original coefficient, also when the
small factor is selected as part of a restricted rough-state test. -/
theorem atomRosser_eq_rough_mul_small {N d cap p r e : ℕ} {Q z w : ℝ}
    (hd : RoughPrimeSupportedAt w (d * p)) (hwz : w ≤ z)
    (hr : r ∈ roughSupport ((d * p) * N) cap w z) (he : e ∈ actualSmallRosserSupport N cap w) :
    atomRosser N d cap p Q z (r * e) =
      lowerRoughWeight ((d * p) * N) cap w z (Q / ((d * p : ℕ) : ℝ)) r *
        lowerResidualSmallWeight N cap w (Q / ((d * p : ℕ) : ℝ)) r e := by
  have hm := small_product_ignores_rough_mask (N := N) (cap := cap) hd
  have he' : e ∈ actualSmallRosserSupport ((d * p) * N) cap w := by
    simpa only [actualSmallRosserSupport, hm] using he
  have h := native_lower_residual_factor_on_support (L := Q / ((d * p : ℕ) : ℝ)) hwz he' hr
  simpa only [atomRosser, Nat.mul_comm e r, lowerResidualSmallWeight, actualSmallRosserMinus,
    actualSmallRosserPlus, hm] using h

/-- A child-level exact split with the common small support. The residual
level is `Q/(d*r)` and the physical modulus is `(d*r)*e`. -/
theorem child_native_test_eq_rough_small (N cap d : ℕ) {w z Q : ℝ}
    (hd : RoughPrimeSupportedAt w d) (hwz : w ≤ z) (F : ℕ → ℝ) :
    (∑ k ∈ actualSmallRosserSupport (d * N) cap z,
      actualSmallRosserMinus (d * N) cap z (Q / (d : ℝ)) k * F (d * k)) =
      ∑ r ∈ roughSupport (d * N) cap w z,
        lowerRoughWeight (d * N) cap w z (Q / (d : ℝ)) r *
          ∑ e ∈ actualSmallRosserSupport N cap w,
            (if Even r.primeFactors.card then actualSmallRosserMinus N cap w (Q / ((d * r : ℕ) : ℝ)) e
              else actualSmallRosserPlus N cap w (Q / ((d * r : ℕ) : ℝ)) e) * F ((d * r) * e) := by
  rw [native_lower_test_residual_factor (d * N) cap hwz (Q / (d : ℝ)) (fun k => F (d * k))]
  have hm := small_product_ignores_rough_mask (N := N) (cap := cap) hd
  have hs : actualSmallRosserSupport (d * N) cap w = actualSmallRosserSupport N cap w :=
    congrArg Nat.divisors hm
  rw [hs]
  apply sum_congr rfl
  intro r _
  congr 1
  apply sum_congr rfl
  intro e _
  simp only [lowerResidualSmallWeight, actualSmallRosserMinus, actualSmallRosserPlus, hm,
    Nat.cast_mul, div_div, Nat.mul_assoc, Nat.mul_comm e r]

/-- One singleton window acting on the exact rough and small indices. -/
def singletonSplitTest (N d cap : ℕ) (Q s0 t w : ℝ) (F : ℕ → ℝ) : ℝ :=
  let z := cutoff Q d s0
  ∑ p ∈ primeWindow (d * N) z (cutoff Q d t),
    ∑ r ∈ roughSupport ((d * p) * N) cap w z,
      lowerRoughWeight ((d * p) * N) cap w z (Q / ((d * p : ℕ) : ℝ)) r *
        ∑ e ∈ actualSmallRosserSupport N cap w,
          (if Even r.primeFactors.card then actualSmallRosserMinus N cap w (Q / ((d * p * r : ℕ) : ℝ)) e
            else actualSmallRosserPlus N cap w (Q / ((d * p * r : ℕ) : ℝ)) e) * F ((d * p * r) * e)

/-- The rough part has the native singleton's square support and strict
modulus bound, by applying the earlier results to the small factor one. -/
theorem active_rough_mem_singletonAtoms {ι : Type*} {N cap p r : ℕ} {Q s0 w : ℝ}
    {t : Fin 3 → ℝ} {E : Finset ι} {B : ι → ℕ} {j : ι} {i : Fin 3}
    (hj : j ∈ E) (hp : p ∈ primeWindow (B j * N) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)))
    (hw : w ≤ cutoff Q (B j) s0)
    (hr : r ∈ roughSupport ((B j * p) * N) cap w (cutoff Q (B j) s0))
    (ha : lowerRoughWeight ((B j * p) * N) cap w (cutoff Q (B j) s0)
      (Q / ((B j * p : ℕ) : ℝ)) r ≠ 0) :
    (⟨j, i, p, r⟩ : SingletonAtom ι) ∈ singletonAtoms N cap Q s0 t E B := by
  have hn : atomRosser N (B j) cap p Q (cutoff Q (B j) s0) r ≠ 0 := by
    unfold atomRosser
    rwa [native_lower_at_active_rough hw hr ha]
  exact mem_sigma.mpr ⟨hj, mem_sigma.mpr ⟨mem_univ _, mem_sigma.mpr ⟨hp,
    mem_filter.mpr ⟨(actualSmallRosserMinus_active hn).1, hn⟩⟩⟩⟩

/-- Disintegration of the same physical coefficient for each modulus
test. The old labels, window indices and physical rough masks all stay. -/
theorem grouped_test_eq_rough_small {ι : Type*} (N cap : ℕ) (Q s0 w : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (F : ℕ → ℝ)
    (hB : ∀ j ∈ E, RoughPrimeSupportedAt w (B j))
    (hw : ∀ j ∈ E, w ≤ cutoff Q (B j) s0) :
    (∑ m ∈ (singletonAtoms N cap Q s0 t E B).image (fullModulus B),
      groupedCoeff N cap Q s0 t E B weight m * F m) =
      ∑ j ∈ E, weight j * ∑ i : Fin 3, singletonSplitTest N (B j) cap Q s0 (t i) w F := by
  rw [← weighted_test_eq_grouped N cap Q s0 t E B weight F]
  apply sum_congr rfl
  intro j hj
  congr 1
  apply sum_congr rfl
  intro i _
  unfold singletonSplitTest
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpp, _, hz, _⟩ := mem_primeWindow.mp hp
  have hBp : RoughPrimeSupportedAt w (B j * p) := by
    refine ⟨mul_ne_zero (hB j hj).1 hpp.ne_zero, ?_⟩
    intro q hq
    rw [Nat.primeFactors_mul (hB j hj).1 hpp.ne_zero, hpp.primeFactors, mem_union, mem_singleton] at hq
    rcases hq with hq | rfl
    · exact (hB j hj).2 q hq
    · exact (hw j hj).trans hz
  exact child_native_test_eq_rough_small N cap (B j * p) hBp (hw j hj) F

/-- The complementary sum in the three-count lower bound, expressed on
its actual rough states and common small carrier. The cutoff applies to
the complete modulus inside the exact signed test. -/
theorem long_remainder_eq_rough_small {ι : Type*} (N cap X : ℕ) (Q s0 w : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
    (hB : ∀ j ∈ E, RoughPrimeSupportedAt w (B j))
    (hw : ∀ j ∈ E, w ≤ cutoff Q (B j) s0) :
    (∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter (fun m => X < m),
      groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N) =
      ∑ j ∈ E, weight j * ∑ i : Fin 3, singletonSplitTest N (B j) cap Q s0 (t i) w
        (fun m => if X < m then primeAPError N m N else 0) := by
  rw [sum_filter]
  simpa only [mul_ite, mul_zero] using grouped_test_eq_rough_small N cap Q s0 w t E B weight
    (fun m => if X < m then primeAPError N m N else 0) hB hw

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
