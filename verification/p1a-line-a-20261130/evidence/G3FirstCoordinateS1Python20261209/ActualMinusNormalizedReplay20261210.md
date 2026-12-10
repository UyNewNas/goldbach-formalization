# G3 S1 actual arithmetic residual isolated replay — 2026-12-10

Status: ISOLATED_ACTUAL_PROVIDER_REPLAY_PASS. Not full module acceptance; complete imported object provenance and independent leanchecker replay remain open.
Base b767e8af74fb8a580bca2d2cf2beba01dcbe7e54. Original source blobs: pointwise 9a3d8fa76d1762fb0d0013a84e56bcd7c43962bf; harmonic envelope 65a7e9493d3c9a147ad6c7840f81224a5b065069; lower tail 470c7dbc14a5cf3069ea503583634a202f3a1892; upper tail f9e66919ebbf068c9f60ee2d3777d83d2b38c11c. Exact existing declarations extracted, original namespace and noncomputable sections retained; only imports consolidated and unused open of absent moving-scale namespace omitted. No new mathematical statement, no substitute hypotheses. Reused historical import cut (ActualTBridgeRepair). Existing G19 runtime objects read-only, no changes to G19. Task 974b0344e57546888be545a425444118 exit 0, elapsed 8.118s, requested 2 CPU and 4096 MiB, timeout 90s. Command lean /workspace/g3-actual-minus-replay-20261210.zYF3bg/ActualMinusReplay.lean with LEAN_PATH=/workspace/g19-runtime/lib plus existing Mathlib package object roots. No bulk build.

## Replay source
```lean
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDensityBoundingSieveBridge
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147LowerFiniteFactor
import MathlibNt.SieveTheory.LiLiuPrereqWFAnalytic
import MathlibNt.SieveTheory.LiLiuGoldbachB8RosserFactor
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLiteralAllDepthLowerRosserExact
import ImbalancedChen.ActualSmallEulerNormalization
import ImbalancedChen.ActualLowerRosserBoundaryExpansion
import ImbalancedChen.RoughPowerParameters
namespace ImbalancedChen.P1OriginalSmallCutoffActualTail

noncomputable section
open scoped Classical BigOperators
open Filter Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem root_covers_actual_cutoff (y R t : ℝ) (hy : 1 < y) (hyR : y ≤ R)
    (ht : 2 ≤ t) (hpower : y ^ t ≤ R) :
    2 ≤ Nat.ceil R ∧ y ≤ (Nat.ceil R : ℝ) ^ (1 / t) ∧
      2 ≤ Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t)) := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have ht0 : 0 < t := by linarith
  have hD : 2 ≤ Nat.ceil R := by
    have h1 : (1 : ℕ) < Nat.ceil R := Nat.lt_ceil.mpr (by simpa using hy.trans_le hyR)
    omega
  have hcancel : t * (1 / t) = (1 : ℝ) := by field_simp [ht0.ne']
  have hroot : (y ^ t) ^ (1 / t) = y := by
    rw [← Real.rpow_mul hy0.le, hcancel, Real.rpow_one]
  have hcover : y ≤ (Nat.ceil R : ℝ) ^ (1 / t) := by
    rw [← hroot]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hy0.le _)
      (hpower.trans (Nat.le_ceil R)) (by positivity)
  have hz : 2 ≤ Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t)) := by
    have h1 : (1 : ℕ) < Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t)) :=
      Nat.lt_ceil.mpr (by simpa using hy.trans_le hcover)
    omega
  exact ⟨hD, hcover, hz⟩

theorem actual_suzuki_cutoff_all_primes (N : ℕ) (hEven : Even N)
    (y R t : ℝ) (hcover : y ≤ (Nat.ceil R : ℝ) ^ (1 / t)) :
    ∀ p ∈ (goldbachB8PlusBoundingSieve N hEven y).prodPrimes.primeFactors,
      p < Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t)) := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ goldbachB10ProdPrimes N y :=
    (Nat.mem_primeFactors_of_ne_zero
      (goldbachB8PlusBoundingSieve N hEven y).prodPrimes_ne_zero).mp hp |>.2
  exact Nat.lt_ceil.mpr ((prime_dvd_goldbachB10ProdPrimes_lt hprime hpdvd).trans_le hcover)

theorem actual_suzukiVProduct_eq_euler (N cap : ℕ) (hEven : Even N)
    (y R t : ℝ) (hcap : y ≤ (cap : ℝ))
    (hcover : y ≤ (Nat.ceil R : ℝ) ^ (1 / t)) :
    suzukiVProduct (goldbachB8PlusBoundingSieve N hEven y)
      (Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t)) : ℝ) = actualSmallEulerProduct N cap y := by
  rw [suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt]
  · exact (actualSmallEulerProduct_eq_b8_sieveProductPrimeFactors N cap hEven y hcap).symm
  · intro p hp
    exact_mod_cast actual_suzuki_cutoff_all_primes N hEven y R t hcover p hp

/-- Genuine pinned exponential control of the ACTUAL Suzuki parity sum,
uniform in the depth, target and actual finite prime carrier.  The power
budget is explicit; it is not replaced by a fixed-positive-exponent bound. -/
theorem exists_actual_goldbachT_exp_bound :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 2 ≤ K ∧
      ∀ N cap : ℕ, ∀ hEven : Even N, ∀ y R t : ℝ, ∀ depth : ℕ,
        y ≤ (cap : ℝ) → 1 < y → y ≤ R → 2 ≤ t → y ^ t ≤ R →
        t ^ 13 ≤ Real.log (Nat.ceil R : ℝ) →
        Real.exp 1 ≤ Real.log (Nat.ceil R : ℝ) → 1 ≤ depth →
        suzukiActualT (goldbachB8PlusBoundingSieve N hEven y) depth (Nat.ceil R)
            (Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t))) ≤
          actualSmallEulerProduct N cap y *
            (A * Real.exp (-t) + B * Real.exp (Real.sqrt K) * Real.exp (-t) *
              (Real.log (Nat.ceil R : ℝ)) ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨A, B, hA, hB, hsource⟩ :=
    LiLiuPrereqWF.SmallRosser.exists_actualT_exp_bound
  obtain ⟨K0, _hK0, hlocal⟩ :=
    exists_goldbachB8PlusBoundingSieve_dimensionOneLocalProductBound
  let K : ℝ := max 2 K0
  have hK : 2 ≤ K := le_max_left _ _
  have hK0 : K0 ≤ K := le_max_right _ _
  refine ⟨A, B, K, hA, hB, hK, ?_⟩
  intro N cap hEven y R t depth hcap hy hyR ht hpower hbudget hlog hdepth
  obtain ⟨hD, hcover, hz⟩ := root_covers_actual_cutoff y R t hy hyR ht hpower
  have hlocal' : HasDimensionOneLocalProductBound (goldbachB8PlusBoundingSieve N hEven y) K :=
    HasDimensionOneLocalProductBound.mono (hlocal N hEven y) hK0
  have hdom : t ∈ KappaOneModel.parityDomain 2 depth := by
    unfold KappaOneModel.parityDomain
    split_ifs <;> simp only [Set.mem_Ioi, Set.mem_Ici] <;> linarith
  have h := hsource (goldbachB8PlusBoundingSieve N hEven y) K depth (Nat.ceil R) t
    hK hlocal' hdepth hD ht hdom hbudget hlog hz
  rw [actual_suzukiVProduct_eq_euler N cap hEven y R t hcap hcover] at h
  exact h


end
end ImbalancedChen.P1OriginalSmallCutoffActualTail
namespace ImbalancedChen.P1OriginalSmallCutoffActualLowerTail
noncomputable section
open scoped Classical List BigOperators
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open P1OriginalSmallCutoffActualTail

/-- The actual deficit from the same target-deleted Euler product. -/
def lowerDeficit (N cap : ℕ) (y R : ℝ) : ℝ :=
  actualSmallEulerProduct N cap y - actualSmallRosserMinusDensity N cap y R

/-- The same cutoff is essential for exact baseline cancellation. -/
theorem actualMinus_sub_eq_deficit_sub (N cap : ℕ) (y Rold Rnew : ℝ) :
    actualSmallRosserMinusDensity N cap y Rnew - actualSmallRosserMinusDensity N cap y Rold =
      lowerDeficit N cap y Rold - lowerDeficit N cap y Rnew := by
  unfold lowerDeficit
  ring

theorem lowerDeficit_nonneg (N cap : ℕ) (hEven : Even N) (y R : ℝ)
    (hcap : y ≤ (cap : ℝ)) (hy : 1 < y) (hyR : y ≤ R) :
    0 ≤ lowerDeficit N cap y R := by
  have hratio := actualSmallRosserMinusDensity_ratio_le_selected_boundary N cap hEven y R hcap
    (hy.trans_le hyR)
    (fun p hp => (mem_actualSmallPrimeFinset.mp hp).2.2.2.trans_le hyR)
    ∅ (fun _ => ∅) (by simp) (by simp)
  have hV := actualSmallEulerProduct_pos N cap y hEven
  have hbound : actualSmallRosserMinusDensity N cap y R / actualSmallEulerProduct N cap y ≤ 1 := by
    simpa using hratio
  unfold lowerDeficit
  apply sub_nonneg.mpr
  simpa only [one_mul] using (div_le_iff₀ hV).mp hbound

theorem abs_actualMinus_sub_le_deficits (N cap : ℕ) (hEven : Even N)
    (y Rold Rnew : ℝ) (hcap : y ≤ (cap : ℝ)) (hy : 1 < y)
    (hold : y ≤ Rold) (hnew : y ≤ Rnew) :
    |actualSmallRosserMinusDensity N cap y Rnew - actualSmallRosserMinusDensity N cap y Rold| ≤
      lowerDeficit N cap y Rold + lowerDeficit N cap y Rnew := by
  rw [actualMinus_sub_eq_deficit_sub]
  have ho := lowerDeficit_nonneg N cap hEven y Rold hcap hy hold
  have hn := lowerDeficit_nonneg N cap hEven y Rnew hcap hy hnew
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For the signed saving upper bound only the old deficit is needed.
No monotonicity of the finite lower weights or the two levels is asserted. -/
theorem actualMinus_sub_le_old_deficit (N cap : ℕ) (hEven : Even N)
    (y Rold Rnew : ℝ) (hcap : y ≤ (cap : ℝ)) (hy : 1 < y) (hnew : y ≤ Rnew) :
    actualSmallRosserMinusDensity N cap y Rnew - actualSmallRosserMinusDensity N cap y Rold ≤
      lowerDeficit N cap y Rold := by
  rw [actualMinus_sub_eq_deficit_sub]
  exact sub_le_self _ (lowerDeficit_nonneg N cap hEven y Rnew hcap hy hnew)

/-- Exact finite lower-source identity at any smaller legal auxiliary t.
R, ceil R, the actual coefficient and the actual cutoff y are unchanged. -/
theorem lowerDeficit_eq_actualT (N cap : ℕ) (hEven : Even N)
    (y R t : ℝ) (hcap : y ≤ (cap : ℝ)) (hy : 1 < y) (hyR : y ≤ R)
    (ht : 2 ≤ t) (hpower : y ^ t ≤ R) :
    lowerDeficit N cap y R =
      suzukiActualT (goldbachB8PlusBoundingSieve N hEven y)
        (2 * ((suzukiSupportedBelow (goldbachB8PlusBoundingSieve N hEven y)
          (Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t)))).card + 1))
        (Nat.ceil R) (Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t))) := by
  let S := goldbachB8PlusBoundingSieve N hEven y
  let D : ℕ := Nat.ceil R
  let z : ℕ := Nat.ceil ((D : ℝ) ^ (1 / t))
  obtain ⟨hD, hcover, _hz⟩ := root_covers_actual_cutoff y R t hy hyR ht hpower
  have hcut : ∀ p ∈ S.prodPrimes.primeFactors, p < z :=
    actual_suzuki_cutoff_all_primes N hEven y R t hcover
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hinv : 1 / t ≤ (1 : ℝ) := (div_le_iff₀ (by linarith : 0 < t)).mpr (by linarith)
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hDreal hinv
  have hmain := actualSmallRosserMinusDensity_eq_b8_mainSum_natCeil N cap hEven y R hcap
  rw [mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hcut,
    lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported S (by omega : 1 < D) hzD,
    sourceDiscreteEuler_eq_suzukiVProduct_nat S z,
    actual_suzukiVProduct_eq_euler N cap hEven y R t hcap hcover] at hmain
  change actualSmallRosserMinusDensity N cap y R = actualSmallEulerProduct N cap y -
    suzukiActualT (goldbachB8PlusBoundingSieve N hEven y)
      (2 * ((suzukiSupportedBelow (goldbachB8PlusBoundingSieve N hEven y)
        (Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t)))).card + 1))
      (Nat.ceil R) (Nat.ceil ((Nat.ceil R : ℝ) ^ (1 / t))) at hmain
  unfold lowerDeficit
  linarith only [hmain]

/-- The two pieces are the proved source tail and the actual explicit source
error. This notation carries no asymptotic or summability assertion. -/
def tailEnvelope (A B K R t : ℝ) : ℝ :=
  A * Real.exp (-t) + B * Real.exp (Real.sqrt K) * Real.exp (-t) *
    (Real.log (Nat.ceil R : ℝ)) ^ (-(1 / 3 : ℝ))

/-- Genuine all-target, all-cutoff lower deficit bound, reusing the upper
task's pinned actual-T supplier. No analytic supplier is assumed by the caller. -/
theorem exists_actualMinus_deficit_exp_bound :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 2 ≤ K ∧
      ∀ N cap : ℕ, Even N → ∀ y R t : ℝ,
        y ≤ (cap : ℝ) → 1 < y → y ≤ R → 2 ≤ t → y ^ t ≤ R →
        t ^ 13 ≤ Real.log (Nat.ceil R : ℝ) →
        Real.exp 1 ≤ Real.log (Nat.ceil R : ℝ) →
        0 ≤ lowerDeficit N cap y R ∧
          lowerDeficit N cap y R ≤ actualSmallEulerProduct N cap y * tailEnvelope A B K R t := by
  obtain ⟨A, B, K, hA, hB, hK, hsource⟩ := exists_actual_goldbachT_exp_bound
  refine ⟨A, B, K, hA, hB, hK, ?_⟩
  intro N cap hEven y R t hcap hy hyR ht hpower hbudget hlog
  refine ⟨lowerDeficit_nonneg N cap hEven y R hcap hy hyR, ?_⟩
  rw [lowerDeficit_eq_actualT N cap hEven y R t hcap hy hyR ht hpower]
  exact hsource N cap hEven y R t _ hcap hy hyR ht hpower hbudget hlog (by omega)

/-- Same-cutoff signed difference with its exactly cancelled Euler baseline.
The auxiliary parameters may move with N, y and the residual levels. -/
theorem exists_actualMinus_pair_exp_bound :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 2 ≤ K ∧
      ∀ N cap : ℕ, Even N → ∀ y Rold Rnew told tnew : ℝ,
        y ≤ (cap : ℝ) → 1 < y → y ≤ Rold → y ≤ Rnew →
        2 ≤ told → 2 ≤ tnew → y ^ told ≤ Rold → y ^ tnew ≤ Rnew →
        told ^ 13 ≤ Real.log (Nat.ceil Rold : ℝ) →
        tnew ^ 13 ≤ Real.log (Nat.ceil Rnew : ℝ) →
        Real.exp 1 ≤ Real.log (Nat.ceil Rold : ℝ) →
        Real.exp 1 ≤ Real.log (Nat.ceil Rnew : ℝ) →
        |actualSmallRosserMinusDensity N cap y Rnew - actualSmallRosserMinusDensity N cap y Rold| ≤
          actualSmallEulerProduct N cap y *
            (tailEnvelope A B K Rold told + tailEnvelope A B K Rnew tnew) := by
  obtain ⟨A, B, K, hA, hB, hK, hbound⟩ := exists_actualMinus_deficit_exp_bound
  refine ⟨A, B, K, hA, hB, hK, ?_⟩
  intro N cap hEven y Rold Rnew told tnew hcap hy hold hnew htold htnew
    hpowerOld hpowerNew hbudgetOld hbudgetNew hlogOld hlogNew
  have ho := hbound N cap hEven y Rold told hcap hy hold htold hpowerOld hbudgetOld hlogOld
  have hn := hbound N cap hEven y Rnew tnew hcap hy hnew htnew hpowerNew hbudgetNew hlogNew
  calc
    _ ≤ lowerDeficit N cap y Rold + lowerDeficit N cap y Rnew :=
      abs_actualMinus_sub_le_deficits N cap hEven y Rold Rnew hcap hy hold hnew
    _ ≤ actualSmallEulerProduct N cap y * tailEnvelope A B K Rold told +
        actualSmallEulerProduct N cap y * tailEnvelope A B K Rnew tnew := add_le_add ho.2 hn.2
    _ = _ := by ring

def sourceBudget (y R t : ℝ) : Prop :=
  2 ≤ t ∧ y ^ t ≤ R ∧ t ^ 13 ≤ Real.log (Nat.ceil R : ℝ) ∧
    Real.exp 1 ≤ Real.log (Nat.ceil R : ℝ)


end
end ImbalancedChen.P1OriginalSmallCutoffActualLowerTail
namespace ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope
noncomputable section
theorem tailEnvelope_le_uniform_exp
    (A B K R t T : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : T ≤ t) (hlog : 1 ≤ Real.log (Nat.ceil R : ℝ)) :
    P1OriginalSmallCutoffActualLowerTail.tailEnvelope A B K R t ≤
      (A + B * Real.exp (Real.sqrt K)) * Real.exp (-T) := by
  have he : Real.exp (-t) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)
  have hp : (Real.log (Nat.ceil R : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog (by norm_num)
  have hBexp : 0 ≤ B * Real.exp (Real.sqrt K) := by positivity
  unfold P1OriginalSmallCutoffActualLowerTail.tailEnvelope
  calc
    _ ≤ A * Real.exp (-t) + B * Real.exp (Real.sqrt K) * Real.exp (-t) := by
      apply add_le_add le_rfl
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
        (mul_nonneg hBexp (Real.exp_pos _).le)
    _ ≤ A * Real.exp (-T) + B * Real.exp (Real.sqrt K) * Real.exp (-T) :=
      add_le_add (mul_le_mul_of_nonneg_left he hA)
        (mul_le_mul_of_nonneg_left he hBexp)
    _ = _ := by ring


end
end ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope
namespace ImbalancedChen.P1FifthMiddleNormalizedPointwise

noncomputable section
open Filter Topology
open P1OriginalFifthMovingHarmonicEnvelope
open P1OriginalSmallCutoffActualLowerTail

def logCoordinate (N : ℕ) (y : ℝ) : ℝ := Real.log y / Real.log (N : ℝ)

def tupleBudget (omega : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  omega / (2 * logCoordinate N y)

/-- Cubic exponential decay pays the Euler 1/x and leaves two powers of x. -/
theorem exp_inverse_div_le_quadratic (omega x : ℝ)
    (homega : 0 < omega) (hx : 0 < x) :
    Real.exp (-(omega / (2 * x))) / x ≤ 48 * x ^ 2 / omega ^ 3 := by
  let u : ℝ := omega / (2 * x)
  have hu : 0 < u := by dsimp [u]; positivity
  have hp := Real.pow_div_factorial_le_exp u hu.le 3
  norm_num at hp
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-u)).le
  have hc : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hc] at hm
  have he : Real.exp (-u) ≤ 6 / u ^ 3 := by
    apply (le_div_iff₀ (pow_pos hu 3)).mpr
    nlinarith only [hm]
  calc
    _ ≤ (6 / u ^ 3) / x := div_le_div_of_nonneg_right he hx.le
    _ = _ := by
      dsimp [u]
      field_simp [homega.ne', hx.ne']
      <;> ring

/-- The genuine Euler normalization supplier gives exactly E/x. -/
theorem exists_actualEuler_normalized_logCoordinate_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ N cap : ℕ, 1 < N → Even N →
      ∀ y : ℝ, 4 ≤ y → y ≤ (cap : ℝ) →
      actualSmallEulerProduct N cap y * |Real.log (N : ℝ) / singularSeries N| ≤
        E / logCoordinate N y := by
  obtain ⟨E, hE, hEuler⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  refine ⟨E, hE, ?_⟩
  intro N cap hN hEven y hy hcap
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN := Real.log_pos hn
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hscale : 0 ≤ Real.log (N : ℝ) / singularSeries N :=
    div_nonneg hlogN.le (singularSeries_pos N).le
  rw [abs_of_nonneg hscale]
  calc
    _ ≤ (E * singularSeries N / Real.log y) *
        (Real.log (N : ℝ) / singularSeries N) :=
      mul_le_mul_of_nonneg_right (hEuler N cap (by omega) hEven y hy hcap) hscale
    _ = _ := by
      unfold logCoordinate
      field_simp [hlogN.ne', hlogy.ne', (singularSeries_pos N).ne']
      <;> ring

/-- Generic envelope bound: BOTH the A exp(-T) main deficit and the
B log(ceil R)^(-1/3) explicit error are included. -/
theorem exists_normalizedTailPair_quadratic_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ A B K omega : ℝ, 0 ≤ A → 0 ≤ B → 0 < omega →
      ∀ N cap : ℕ, 1 < N → Even N → ∀ y Rold Rnew : ℝ,
      4 ≤ y → y ≤ (cap : ℝ) →
      1 ≤ Real.log (Nat.ceil Rold : ℝ) → 1 ≤ Real.log (Nat.ceil Rnew : ℝ) →
      |Real.log (N : ℝ) / singularSeries N| *
        (actualSmallEulerProduct N cap y *
          (tailEnvelope A B K Rold (tupleBudget omega N y) +
            tailEnvelope A B K Rnew (tupleBudget omega N y))) ≤
        (96 * E * (A + B * Real.exp (Real.sqrt K)) / omega ^ 3) *
          (logCoordinate N y) ^ 2 := by
  obtain ⟨E, hE, hEuler⟩ := exists_actualEuler_normalized_logCoordinate_bound
  refine ⟨E, hE, ?_⟩
  intro A B K omega hA hB homega N cap hN hEven y Rold Rnew hy hcap hlo hln
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 < logCoordinate N y :=
    div_pos (Real.log_pos (by linarith : 1 < y)) (Real.log_pos hn)
  have hold := tailEnvelope_le_uniform_exp A B K Rold
    (tupleBudget omega N y) (tupleBudget omega N y) hA hB le_rfl hlo
  have hnew := tailEnvelope_le_uniform_exp A B K Rnew
    (tupleBudget omega N y) (tupleBudget omega N y) hA hB le_rfl hln
  have hV := (actualSmallEulerProduct_pos N cap y hEven).le
  have he := hEuler N cap hN hEven y hy hcap
  have hP : 0 ≤ A + B * Real.exp (Real.sqrt K) := by positivity
  calc
    _ ≤ |Real.log (N : ℝ) / singularSeries N| *
        (actualSmallEulerProduct N cap y *
          (2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-tupleBudget omega N y))) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hV
      linarith [hold, hnew]
    _ = (actualSmallEulerProduct N cap y * |Real.log (N : ℝ) / singularSeries N|) *
        (2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-tupleBudget omega N y)) := by ring
    _ ≤ (E / logCoordinate N y) *
        (2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-tupleBudget omega N y)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = (2 * E * (A + B * Real.exp (Real.sqrt K))) *
        (Real.exp (-(omega / (2 * logCoordinate N y))) / logCoordinate N y) := by
      unfold tupleBudget
      ring
    _ ≤ (2 * E * (A + B * Real.exp (Real.sqrt K))) *
        (48 * (logCoordinate N y) ^ 2 / omega ^ 3) :=
      mul_le_mul_of_nonneg_left (exp_inverse_div_le_quadratic omega _ homega hx) (by positivity)
    _ = _ := by ring

/-- The actual same-cutoff lower residual pair, with an absolute constant
chosen before omega,N,y and both arbitrary physical residual levels. -/
theorem exists_actualMinus_normalized_quadratic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ omega : ℝ, 0 < omega →
      ∀ N cap : ℕ, 1 < N → Even N → ∀ y Rold Rnew : ℝ,
      4 ≤ y → y ≤ (cap : ℝ) →
      sourceBudget y Rold (tupleBudget omega N y) →
      sourceBudget y Rnew (tupleBudget omega N y) →
      |(actualSmallRosserMinusDensity N cap y Rnew -
          actualSmallRosserMinusDensity N cap y Rold) * Real.log (N : ℝ) / singularSeries N| ≤
        (C / omega ^ 3) * (logCoordinate N y) ^ 2 := by
  obtain ⟨A, B, K, hA, hB, _hK, hsource⟩ := exists_actualMinus_pair_exp_bound
  obtain ⟨E, hE, hnorm⟩ := exists_normalizedTailPair_quadratic_bound
  refine ⟨96 * E * (A + B * Real.exp (Real.sqrt K)), by positivity, ?_⟩
  intro omega homega N cap hN hEven y Rold Rnew hy hcap ho hn
  have hyPower : y ≤ y ^ tupleBudget omega N y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ y) (by linarith [ho.1] : 1 ≤ tupleBudget omega N y)
  have hb := hsource N cap hEven y Rold Rnew
    (tupleBudget omega N y) (tupleBudget omega N y)
    hcap (by linarith) (hyPower.trans ho.2.1) (hyPower.trans hn.2.1)
    ho.1 hn.1 ho.2.1 hn.2.1 ho.2.2.1 hn.2.2.1 ho.2.2.2 hn.2.2.2
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 1))
  calc
    _ = |Real.log (N : ℝ) / singularSeries N| *
        |actualSmallRosserMinusDensity N cap y Rnew - actualSmallRosserMinusDensity N cap y Rold| := by
      rw [mul_div_assoc, abs_mul]
      ring
    _ ≤ |Real.log (N : ℝ) / singularSeries N| *
        (actualSmallEulerProduct N cap y *
          (tailEnvelope A B K Rold (tupleBudget omega N y) +
            tailEnvelope A B K Rnew (tupleBudget omega N y))) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ ≤ _ := hnorm A B K omega hA.le hB.le homega N cap hN hEven
      y Rold Rnew hy hcap (he.trans ho.2.2.2) (he.trans hn.2.2.2)


end
end ImbalancedChen.P1FifthMiddleNormalizedPointwise
#print axioms ImbalancedChen.P1OriginalSmallCutoffActualTail.exists_actual_goldbachT_exp_bound
#print axioms ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.lowerDeficit_eq_actualT
#print axioms ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_pair_exp_bound
#print axioms ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualMinus_normalized_quadratic_bound
```

## Actual output
```text
Lean (version 4.33.0-rc1, x86_64-unknown-linux-gnu, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
14389a6daeeeb0e5911774ce17a38f4eb468ec45de3a71d592006cbd641df906  /workspace/g19-runtime/lib/MathlibNt/SieveTheory/LinearSieve/Suzuki/SuzukiDensityBoundingSieveBridge.olean
792b76d6f268149d6e47d69a8aa916fb1fc5968b3c5902f1beff31b24f03e2bc  /workspace/g19-runtime/lib/MathlibNt/SieveTheory/LinearSieve/Suzuki/SuzukiLemma147LowerFiniteFactor.olean
e158dd2985d04c92d58b5f2b1fdbcdd864e1d678828f633e135469430eb3e2e3  /workspace/g19-runtime/lib/MathlibNt/SieveTheory/LiLiuPrereqWFAnalytic.olean
aca2b3f37c43c90ac13a524ef59aa7037f1dc149deef0bc3569dc5d32539b219  /workspace/g19-runtime/lib/MathlibNt/SieveTheory/LiLiuGoldbachB8RosserFactor.olean
b896bc25fdd5aec817674ee01d08276b4ab69de2ba2b9605036457980080caea  /workspace/g19-runtime/lib/MathlibNt/SieveTheory/LinearSieve/Suzuki/SuzukiLiteralAllDepthLowerRosserExact.olean
5c59c3c4df5c90f0f502e5a2801abb22b92878fc2e465fabd1c36f55647e130c  /workspace/g19-runtime/lib/ImbalancedChen/ActualSmallEulerNormalization.olean
0e9eb57f32bac504d507b53f6a9a55a8f6d4f420371d8b145dea138d295d5a1f  /workspace/g19-runtime/lib/ImbalancedChen/ActualLowerRosserBoundaryExpansion.olean
6cafd6acb50172071484dc349f8d37abff4d0a86d89a356ab6ec2c3ccae50bc1  /workspace/g19-runtime/lib/ImbalancedChen/RoughPowerParameters.olean
REPLAY=/workspace/g3-actual-minus-replay-20261210.zYF3bg/ActualMinusReplay.lean
7f27e5cded589b5e74f2883069cf06acd40e0673adb13a5ff3f1442debadd1fb  /workspace/g3-actual-minus-replay-20261210.zYF3bg/ActualMinusReplay.lean
/workspace/g3-actual-minus-replay-20261210.zYF3bg/ActualMinusReplay.lean:306:6: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-minus-replay-20261210.zYF3bg/ActualMinusReplay.lean:330:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-minus-replay-20261210.zYF3bg/ActualMinusReplay.lean:330:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
'ImbalancedChen.P1OriginalSmallCutoffActualTail.exists_actual_goldbachT_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.lowerDeficit_eq_actualT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_pair_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualMinus_normalized_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Terminal delta
Actual Suzuki T exponential supplier, finite lower deficit identity, actual residual pair bound and normalized actual residual bound all re-elaborated, with only propext, Classical.choice, Quot.sound in printed axiom closures. Prior scalar, Euler and paired-envelope checks not counted again. No newly closed F/S1 formula or new finite numerical coverage. Next indispensable node: existing eventually_middle_physical_parameters (moving scale source budgets and log-four cutoff), then existing exists_eventually_actualMinus_middle_quadratic_bound. Do not extend scope or introduce an extra assumption. G3 remains OPEN.
