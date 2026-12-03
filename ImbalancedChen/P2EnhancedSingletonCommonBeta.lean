import ImbalancedChen.P2EnhancedSingletonNativeLower
import ImbalancedChen.P2EnhancedNativeLowerResidualFactor
import MathlibNt.Wu2008DoubleSieve.BoxMassTheta
import ImbalancedChen.ActualLowerFirstExitDensityProjection
import ImbalancedChen.OrdinaryRosserFirstExitPolicy

/-!
An independent small Rosser pair for the original negative singleton
lower sieve. The rough factor retains its literal native level. The
same attached physical coefficient has a pointwise minorant and a
uniform lower comparison with the full native density.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset P2EnhancedNativeLowerResidualFactor P2EnhancedSingletonNativeLower Wu2008DoubleSieve
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open P5Z.OriginalOrdinaryBetaRegroup
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open scoped Classical

/-- The even retention test of the original lower Rosser policy. -/
def singletonRetainEven (R : ℝ) (pre : List ℕ) : Bool :=
  decide (ordinaryRosserPrefixAdmissible true R pre)

private theorem singletonRetainEven_policy (R : ℝ) :
    evenFirstExitPolicy (singletonRetainEven R) = ordinaryParityRosserPolicy true R := rfl

/-- The parity-safe retained coefficient is exactly the native lower
rough weight, including its zeros and its strict residual level. -/
theorem singletonRetainEven_eq_native_lower_rough (M cap : ℕ) (w z R : ℝ)
    (hR : 1 < R) (hzR : z ≤ R) (d : ℕ) :
    fixedEvenRoughCoefficient (singletonRetainEven R) M cap w z d = lowerRoughWeight M cap w z R d := by
  rw [fixedEvenRoughCoefficient, singletonRetainEven_policy,
    firstExitRetainedCoefficient_ordinaryParityRosser true R hR _
      (roughPrimeUniverse_pairwise_gt M cap w z)
      (fun _ hp => mem_roughPrimeUniverse_prime hp)
      (fun _ _ hp => (mem_roughPrimeUniverse.mp hp).2.2.2.2.trans_le hzR)]
  have hprod : (roughPrimeUniverse M cap w z).prod = roughProduct M cap w z := by
    unfold roughProduct
    rw [← roughPrimeUniverse_toFinset M cap w z, List.prod_toFinset id (roughPrimeUniverse_nodup M cap w z),
      List.map_id]
  rw [ordinaryRosserWeight, if_pos rfl, hprod, lowerRoughWeight]

/-- The unpresieved retained density is the literal ordinary lower Rosser
density on the full target-deleted prime support. -/
theorem singletonRetainEven_full_density (M cap : ℕ) (z R : ℝ)
    (hR : 1 < R) (hzR : z ≤ R) :
    reciprocalTotientDensity (fixedEvenRoughSupport (singletonRetainEven R) M cap 0 z)
      (fixedEvenRoughCoefficient (singletonRetainEven R) M cap 0 z) =
        actualSmallRosserMinusDensity M cap z R := by
  rw [← evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity, evenFirstExitRetainedPolynomial,
    singletonRetainEven_policy]
  simpa only [if_true] using
    firstExitRetainedPolynomial_ordinaryParityRosser_eq_actualDensity true M cap z R hR (fun _ => hzR)

/-- At an active native rough factor the common physical coefficient is
the original rough weight times the fixed small weight of the same parity. -/
theorem singleton_common_beta_at_native_factors {M cap d e : ℕ} {w z R B : ℝ}
    (hR : 1 < R) (hzR : z ≤ R) (he : e ∈ actualSmallRosserSupport M cap w)
    (hd : lowerRoughWeight M cap w z R d ≠ 0) :
    actualLowerSmallRoughRho (singletonRetainEven R) M cap w z B (e * d) =
      lowerRoughWeight M cap w z R d *
        (if Even d.primeFactors.card then actualSmallRosserMinus M cap w B e
          else actualSmallRosserPlus M cap w B e) := by
  have hcoeff := singletonRetainEven_eq_native_lower_rough M cap w z R hR hzR d
  have hdS : d ∈ fixedEvenRoughSupport (singletonRetainEven R) M cap w z := by
    by_contra hn
    have hz : fixedEvenRoughCoefficient (singletonRetainEven R) M cap w z d = 0 := by
      change d ∉ firstExitRetainedModuli (evenFirstExitPolicy (singletonRetainEven R))
        (roughPrimeUniverse M cap w z) at hn
      unfold fixedEvenRoughCoefficient firstExitRetainedCoefficient
      rw [if_neg hn, Int.cast_zero]
    exact hd (hcoeff.symm.trans hz)
  unfold actualLowerSmallRoughRho
  rw [smallRoughRho_mul (fun _ h => actualSmallRosserSupport_smallPrimeSupportedAt M cap w h)
    (fun _ h => fixedEvenRoughSupport_roughPrimeSupportedAt (singletonRetainEven R) M cap w z h)
    _ _ _ he hdS]
  simp only [smallRoughPairCoefficient, hcoeff]
  have hsign : lowerRoughWeight M cap w z R d = (-1 : ℝ) ^ d.primeFactors.card := by
    rw [lowerRoughWeight, lowerWeight_apply, if_pos (lowerWeight_active hd)]
  rw [hsign, neg_one_pow_eq_ite]
  by_cases hr : Even d.primeFactors.card <;> simp [hr, signAttachedCoefficient]

/-- The attached coefficient keeps the original rough level R with one
small level B supplied independently of the rough divisor. Its active
child modulus is strictly below R times B. -/
theorem singleton_common_beta_modulus_lt {M cap q : ℕ} {w z R B : ℝ}
    (hR : 1 < R) (hzR : z ≤ R)
    (hq : actualLowerSmallRoughRho (singletonRetainEven R) M cap w z B q ≠ 0) :
    (q : ℝ) < R * B := by
  obtain ⟨e, he, d, hd, rfl, heB, hactive⟩ :=
    actualLowerSmallRoughRho_ne_zero_factors (singletonRetainEven R) M cap w z B hq
  rw [singletonRetainEven_eq_native_lower_rough M cap w z R hR hzR d] at hactive
  have hdR := (lowerWeight_active hactive).2.1
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (fixedEvenRoughSupport_squarefree (singletonRetainEven R) M cap w z hd).ne_zero)
  rw [Nat.cast_mul, mul_comm R B]
  exact (mul_lt_mul_of_pos_right heB hd0).trans
    (mul_lt_mul_of_pos_left hdR ((Nat.cast_nonneg e).trans_lt heB))

/-- One fixed precision gives a common small pair for all later marked
masks, all child cutoffs in the given power interval, and all native
residual levels. The same physical coefficient minorizes the true
sifted indicator and loses only the prescribed fraction of the native
lower density scale. -/
theorem exists_singleton_common_beta_minorant_density (rMin rMax reserve epsilonMax : ℝ)
    (hrMin : 0 < rMin) (hrange : rMin ≤ rMax) (hreserve : 0 < reserve) (hMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 8 ∧ epsilon < epsilonMax ∧ epsilon ^ 2 ≤ rMin ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ M cap : ℕ, 0 < M → Even M →
        ∀ r ∈ Set.Icc rMin rMax, ∀ R : ℝ,
          let w := (N : ℝ) ^ (epsilon ^ 2)
          let z := (N : ℝ) ^ r
          let B := (N : ℝ) ^ epsilon
          let S := actualLowerSmallRoughModuli (singletonRetainEven R) M cap w z
          let rho := actualLowerSmallRoughRho (singletonRetainEven R) M cap w z B
          z ≤ (cap : ℝ) → 1 < R → z ≤ R →
          (∀ n : ℤ, physicalDivisorSum S rho n.natAbs ≤ actualSmallRoughIndicator M z n) ∧
          (∀ q, |rho q| ≤ 1) ∧
          (∀ q, rho q ≠ 0 → (q : ℝ) < R * B) ∧
          actualSmallRosserMinusDensity M cap z R - reserve * singularSeries M / Real.log (N : ℝ) ≤
            physicalDensitySum S rho := by
  obtain ⟨epsilon, he, he8, heMax, heMin, D₀, _, hBound⟩ :=
    exists_actualLowerSmallRoughRho_density_error_le_normalized_reserve_uniform
      rMin rMax reserve epsilonMax hrMin hrange hreserve hMax
  refine ⟨epsilon, he, he8, heMax, heMin, max 2 (Nat.ceil D₀), le_max_left _ _, ?_⟩
  intro N hN M cap hM hEven r hr R w z B S rho hcap hR hzR
  have hND : D₀ ≤ (N : ℝ) := (Nat.le_ceil D₀).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hwz : w ≤ z := Real.rpow_le_rpow_of_exponent_le hN1.le (heMin.trans hr.1)
  have hnon : 0 ≤ 1 - epsilon := by linarith
  have hwB : w ≤ B := Real.rpow_le_rpow_of_exponent_le hN1.le (by nlinarith [mul_nonneg he.le hnon])
  have hB1 : 1 < B := Real.one_lt_rpow hN1 he
  refine ⟨actualLowerSmallRoughRho_minorant _ M cap w z B hB1 hwB hwz hcap,
    actualLowerSmallRoughRho_abs_le_one _ M cap w z B, fun q => singleton_common_beta_modulus_lt hR hzR, ?_⟩
  have herror := (hBound (N : ℝ) hND M cap hM hEven (hwz.trans hcap) r hr (singletonRetainEven R)).2
  have hproj := fixedEvenRoughDensity_presieveProjection (singletonRetainEven R) M cap w z hwz
  rw [singletonRetainEven_full_density M cap z R hR hzR] at hproj
  change actualSmallRosserMinusDensity M cap z R - reserve * singularSeries M / Real.log (N : ℝ) ≤
    physicalDensitySum S rho
  dsimp only [w, z, B, S, rho] at herror hproj ⊢
  linarith only [herror, hproj]

/-- The signed AP error on the same common-beta coefficient used for
the lower count and its reciprocal-totient density. -/
def singletonCommonBetaRemainder (N d cap : ℕ) (w z R B : ℝ) : ℝ :=
  ∑ e ∈ actualLowerSmallRoughModuli (singletonRetainEven R) (d * N) cap w z,
    actualLowerSmallRoughRho (singletonRetainEven R) (d * N) cap w z B e * primeAPError N (d * e) N

/-- The original child sieve count admits the common-beta coefficient
with an explicit density allowance. Its signed remainder uses the same
physical moduli and the marked target `(d*N)`. -/
theorem exists_singleton_common_beta_child_lower (rMin rMax reserve epsilonMax : ℝ)
    (hrMin : 0 < rMin) (hrange : rMin ≤ rMax) (hreserve : 0 < reserve) (hMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 8 ∧ epsilon < epsilonMax ∧ epsilon ^ 2 ≤ rMin ∧
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → ∀ d cap : ℕ, 0 < d →
        ∀ r ∈ Set.Icc rMin rMax, ∀ R : ℝ,
          let w := (N : ℝ) ^ (epsilon ^ 2)
          let z := (N : ℝ) ^ r
          let B := (N : ℝ) ^ epsilon
          z ≤ (cap : ℝ) → 1 < R → z ≤ R →
          logarithmicIntegral N / (Nat.totient d : ℝ) *
            (actualSmallRosserMinusDensity (d * N) cap z R -
              reserve * singularSeries (d * N) / Real.log (N : ℝ)) +
                singletonCommonBetaRemainder N d cap w z R B ≤
            (sieveCount N d (d * N) z : ℝ) := by
  obtain ⟨epsilon, he, he8, heMax, heMin, N₁, _, hCoef⟩ :=
    exists_singleton_common_beta_minorant_density rMin rMax reserve epsilonMax hrMin hrange hreserve hMax
  refine ⟨epsilon, he, he8, heMax, heMin, max 4 N₁, le_max_left _ _, ?_⟩
  intro N hN hEven d cap hd r hr R w z B hcap hR hzR
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hM : 0 < d * N := Nat.mul_pos hd (by omega)
  obtain ⟨hPoint, _, _, hDensity⟩ := hCoef N ((le_max_right _ _).trans hN) (d * N) cap hM (hEven.mul_left d)
    r hr R hcap hR hzR
  let S := actualLowerSmallRoughModuli (singletonRetainEven R) (d * N) cap w z
  let rho := actualLowerSmallRoughRho (singletonRetainEven R) (d * N) cap w z B
  have hcop (q : ℕ) (hq : q ∈ S) : d.Coprime q :=
    ((actualLowerSmallRoughModuli_coprime_target _ _ _ _ _ hq).of_dvd_right (dvd_mul_right d N)).symm
  have hweight (n : ℕ) : physicalDivisorSum S rho n ≤ (if Sifted (d * N) n z then 1 else 0) := by
    have hiff : (∀ p : ℕ, p.Prime ∧ ¬p ∣ d * N ∧ (p : ℝ) < z → ¬(p : ℤ) ∣ (n : ℤ)) ↔
        Sifted (d * N) n z := by
      simp only [Int.natCast_dvd, Sifted]
      constructor
      · intro h p hp hc hz
        exact h p ⟨hp, hp.coprime_iff_not_dvd.mp hc, hz⟩
      · intro h p hp
        exact h p hp.1 (hp.1.coprime_iff_not_dvd.mpr hp.2.1) hp.2.2
    have hs := hPoint (n : ℤ)
    change physicalDivisorSum S rho (n : ℤ).natAbs ≤ actualSmallRoughIndicator (d * N) z n at hs
    by_cases hf : Sifted (d * N) n z
    · simpa only [Int.natAbs_natCast, actualSmallRoughIndicator, if_pos (hiff.mpr hf), if_pos hf] using hs
    · simpa only [Int.natAbs_natCast, actualSmallRoughIndicator, if_neg (fun h => hf (hiff.mp h)), if_neg hf]
        using hs
  have hCount := physical_density_add_remainder_le_sieveCount N d z S rho hcop hweight
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNreal
  have hli : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ (N : ℝ) / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN4)
  have hfactor : 0 ≤ logarithmicIntegral N / (Nat.totient d : ℝ) :=
    div_nonneg hli (Nat.cast_nonneg _)
  exact (add_le_add (mul_le_mul_of_nonneg_left hDensity hfactor) le_rfl).trans hCount

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
