# G3 S1 actual positive-cutoff supplier and zero-cutoff Cauchy replay — 2026-12-10

Status: ISOLATED_ACTUAL_PROVIDER_REPLAY_PASS. Not complete module or G3/F/S1 root acceptance. Full transitive source/object provenance and independent leanchecker verification remain open.

Base 71ada36ab36029637bccf3c4d1e95f63f61d01dd. Reused historical Mean.lean /workspace/g3-s1-positive-mean-20261209.Uc2XwA/Mean.lean SHA256 236fd798efe14a9c42ac62f95fbdf5aa092588bbd0a91df621d10227f0438840, 232730 bytes. Task 29e49c39b57e4d58bdb18dfc5790e89b matched seven actual supplier declarations: tendsto_actualSaving_sub_smallRemainder, tendsto_positiveCorrection, tendsto_positiveCellCorrection, tendsto_original_box_ownCubeMinus, actualSaving_eq_positive_add_smallRemainder (source blob 686dcd4d05dc547bab0d6fa17f60adabc18b30f2); selectedIntegral and cellIntegral_eq_gated_difference (00ccbe1c6746950c7acf12030e15b8e497e48cad). Other historical declarations not exhaustively source-matched. Historical FullIntegrabilityConditionalRepair was not used: zero-cutoff consumer must use actual positive mean, not conditional surrogate. Prepend original Mathlib.Topology.MetricSpace.Cauchy import; append verbatim namespace prefix from P1OriginalFifthZeroCutoffLimit blob 1dfe6c3c26d72e86c7307884cd79ed59e87e9f69 through exists_selectedIntegral_zero_cutoff_limit, restore scope closures and add three fully qualified axiom checks. Original statement/conditions unchanged. No assumption of positive-cutoff mean or zero-cutoff limit.

Task 39d11b53f6e8410a9a3bbb6877ea7c5f, exit 0, elapsed 65.228s, 2 CPUs, 4096 MiB, timeout 180s. Command lean /workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean with LEAN_PATH=/workspace/c-f086-enhanced-seed-positive-base-20261209/lib:/workspace/g19-runtime/lib:existing Mathlib package roots, read-only. Result source SHA256 d31d653be3d38e8a23fe3b2fbbbd17669cec93aa924f77e37c1b3d3521147f8d, 239294 bytes. Source cat task c79aadc4ed0c420bba85942db78c5680 complete. All 101 printed axiom reports only propext, Classical.choice, Quot.sound. Zero error diagnostics; linter warnings remain. No C/G19 mutation, no added mathematical assumptions.

## Exact replay
```lean
import Mathlib.Topology.MetricSpace.Cauchy
import ImbalancedChen.RoughAbsoluteDensity
import ImbalancedChen.ActualPrimeBoxMass
import ImbalancedChen.HistoricalThirdCoarsePolicy
import ImbalancedChen.FirstExitFrontierTupleReindex
import ImbalancedChen.FinitePrimeGeometryCore
import Mathlib.Tactic.FinCases
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDensityBoundingSieveBridge
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147LowerFiniteFactor
import MathlibNt.SieveTheory.LiLiuPrereqWFAnalytic
import MathlibNt.SieveTheory.LiLiuGoldbachB8RosserFactor
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLiteralAllDepthLowerRosserExact
import ImbalancedChen.ActualSmallEulerNormalization
import ImbalancedChen.ActualLowerRosserBoundaryExpansion
import ImbalancedChen.RoughPowerParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Mathlib.NumberTheory.Harmonic.Bounds
import ImbalancedChen.P1OriginalCoarseContinuationCells
import ImbalancedChen.ActualFrozenOwnCubeDensity
import Mathlib.Topology.Order.LiminfLimsup
import ImbalancedChen.ActualPrimeIcoCellTestFunctions
import ImbalancedChen.ActualRosserResidualDensity
import ImbalancedChen.MovingWeightTransport
import ImbalancedChen.RosserContinuousSourceUniformity
import ImbalancedChen.ActualExtendedThirdLowerFactorRegularity
import ImbalancedChen.FirstExitHistoricalLevels
import ImbalancedChen.FirstExitCandidateGeometry
namespace ImbalancedChen
noncomputable section
open Filter Topology
open scoped Classical BigOperators
namespace P1OriginalSmallCutoffActualTail
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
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

end P1OriginalSmallCutoffActualTail
namespace P1OriginalSmallCutoffActualLowerTail
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open P1OriginalSmallCutoffActualTail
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

def tailEnvelope (A B K R t : ℝ) : ℝ :=
  A * Real.exp (-t) + B * Real.exp (Real.sqrt K) * Real.exp (-t) *
    (Real.log (Nat.ceil R : ℝ)) ^ (-(1 / 3 : ℝ))

def sourceBudget (y R t : ℝ) : Prop :=
  2 ≤ t ∧ y ^ t ≤ R ∧ t ^ 13 ≤ Real.log (Nat.ceil R : ℝ) ∧
    Real.exp 1 ≤ Real.log (Nat.ceil R : ℝ)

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

end P1OriginalSmallCutoffActualLowerTail
namespace P1OriginalFifthMovingHarmonicEnvelope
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

end P1OriginalFifthMovingHarmonicEnvelope
namespace P1OriginalFifthMovingScaleLimit
def movingBudget (N : ℕ) : ℝ := 8 * Real.log (Real.log (N : ℝ))

def movingCutoff (omega : ℝ) (N : ℕ) : ℝ :=
  omega / (16 * Real.log (Real.log (N : ℝ)))

abbrev evenTargets : Filter ℕ :=
  atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}

private theorem tendsto_log_nat :
    Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_loglog_nat :
    Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

theorem movingCutoff_tendsto_zero (omega : ℝ) :
    Tendsto (movingCutoff omega) atTop (𝓝 0) := by
  exact (tendsto_loglog_nat.const_mul_atTop
    (by norm_num : (0 : ℝ) < 16)).const_div_atTop omega

/-- All source-budget inequalities are established from logarithmic growth.
They are uniform in the enumeration cap and do not mention prime tuples. -/
theorem eventually_moving_scale_budgets (omega : ℝ) (homega : 0 < omega) :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ 0 < movingCutoff omega N ∧ movingCutoff omega N ≤ omega / 6 ∧
      2 ≤ movingBudget N ∧ movingCutoff omega N * movingBudget N ≤ omega / 2 ∧
      (movingBudget N) ^ 13 ≤ (omega / 2) * Real.log (N : ℝ) ∧
      Real.exp 1 ≤ (omega / 2) * Real.log (N : ℝ) := by
  have hp : Tendsto (fun x : ℝ => (8 * Real.log x) ^ 13 / x)
      atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => (Real.log x) ^ 13 / x)
        atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 13 one_ne_zero
    convert h.const_mul ((8 : ℝ) ^ 13) using 1 <;> try simp only [mul_zero]
    funext x
    ring
  have hpower := (hp.comp tendsto_log_nat).eventually
    (gt_mem_nhds (half_pos homega))
  have hlog := (tendsto_log_nat.const_mul_atTop (half_pos homega)).eventually
    (eventually_ge_atTop (Real.exp 1))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hpower, hlog,
    tendsto_loglog_nat.eventually (eventually_ge_atTop 1)] with N hN hpN hlN hllN
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hll : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hprod : movingCutoff omega N * movingBudget N = omega / 2 := by
    unfold movingCutoff movingBudget
    field_simp [hll.ne']
    <;> ring
  refine ⟨hN, div_pos homega (by positivity), ?_, ?_, hprod.le, ?_, hlN⟩
  · unfold movingCutoff
    apply (div_le_iff₀ (by positivity : 0 < 16 * Real.log (Real.log (N : ℝ)))).mpr
    have hm := mul_le_mul_of_nonneg_left hllN homega.le
    nlinarith
  · unfold movingBudget
    linarith
  · exact ((div_lt_iff₀ hlogN).mp hpN).le

end P1OriginalFifthMovingScaleLimit
namespace P1FifthMiddleNormalizedPointwise
open P1OriginalFifthMovingHarmonicEnvelope P1OriginalFifthMovingScaleLimit P1OriginalSmallCutoffActualLowerTail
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

theorem eventually_log_four_lt_movingCutoff_mul_log
    (omega : ℝ) (homega : 0 < omega) :
    ∀ᶠ N : ℕ in atTop,
      Real.log 4 < movingCutoff omega N * Real.log (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) /
      Real.log (N : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp hlog
  have hfour : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hsmall := hratio.eventually (gt_mem_nhds
    (div_pos homega (mul_pos (by norm_num : (0 : ℝ) < 16) hfour)))
  filter_upwards [hsmall, eventually_moving_scale_budgets omega homega]
    with N hs hb
  obtain ⟨hN, _ha0, _ha, hT, _haT, _hbudget, _hsourceLog⟩ := hb
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hll : 0 < Real.log (Real.log (N : ℝ)) := by
    unfold movingBudget at hT
    linarith
  have hm := (div_lt_div_iff₀ hlogN (by positivity : 0 < 16 * Real.log (4 : ℝ))).mp hs
  rw [movingCutoff, div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by positivity : 0 < 16 * Real.log (Real.log (N : ℝ)))).mpr
  nlinarith only [hm]

theorem eventually_middle_physical_parameters (omega : ℝ) (homega : 0 < omega) :
    ∀ᶠ N : ℕ in atTop, 1 < N ∧ ∀ y Rold Rnew a : ℝ,
      0 < y → a ≤ omega / 6 →
      movingCutoff omega N ≤ logCoordinate N y → logCoordinate N y < a →
      (N : ℝ) ^ (omega / 2) ≤ Rold → (N : ℝ) ^ (omega / 2) ≤ Rnew →
      4 ≤ y ∧ sourceBudget y Rold (tupleBudget omega N y) ∧
        sourceBudget y Rnew (tupleBudget omega N y) ∧ y ^ 2 < Rold ∧ y ^ 2 < Rnew := by
  filter_upwards [eventually_moving_scale_budgets omega homega,
    eventually_log_four_lt_movingCutoff_mul_log omega homega] with N hb hf
  obtain ⟨hN, ha0, _ha, hL, _haL, hLbudget, hSourceLog⟩ := hb
  have hN' : 1 < N := by omega
  refine ⟨hN', ?_⟩
  intro y Rold Rnew a hy ha hmiddle hsmall hold hnew
  have hn : (1 : ℝ) < N := by exact_mod_cast hN'
  have hn0 : (0 : ℝ) < N := by linarith
  have hlogN := Real.log_pos hn
  have hx : 0 < logCoordinate N y := ha0.trans_le hmiddle
  have hlogy : Real.log (4 : ℝ) < Real.log y :=
    hf.trans_le ((le_div_iff₀ hlogN).mp hmiddle)
  have hy4 : 4 ≤ y := by
    have hh := Real.exp_lt_exp.mpr hlogy
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_log hy] at hh
    exact hh.le
  have hlogy0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hT : 2 < tupleBudget omega N y := by
    unfold tupleBudget
    apply (lt_div_iff₀ (by positivity : 0 < 2 * logCoordinate N y)).mpr
    linarith
  have hll : 0 < Real.log (Real.log (N : ℝ)) := by
    unfold movingBudget at hL
    linarith
  have hprod : movingCutoff omega N * movingBudget N = omega / 2 := by
    unfold movingCutoff movingBudget
    field_simp [hll.ne']
    <;> ring
  have hTL : tupleBudget omega N y ≤ movingBudget N := by
    have hm := mul_le_mul_of_nonneg_right hmiddle (show 0 ≤ movingBudget N by linarith)
    rw [hprod] at hm
    unfold tupleBudget
    apply (div_le_iff₀ (by positivity : 0 < 2 * logCoordinate N y)).mpr
    nlinarith only [hm]
  have hTbudget : (tupleBudget omega N y) ^ 13 ≤ (omega / 2) * Real.log (N : ℝ) :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ tupleBudget omega N y) hTL 13).trans hLbudget
  have hpower : y ^ tupleBudget omega N y = (N : ℝ) ^ (omega / 2) := by
    rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hn0]
    congr 1
    unfold tupleBudget logCoordinate
    field_simp [hlogN.ne', hlogy0.ne']
    <;> ring
  have hlogR : ∀ R : ℝ, (N : ℝ) ^ (omega / 2) ≤ R →
      (omega / 2) * Real.log (N : ℝ) ≤ Real.log (Nat.ceil R : ℝ) := by
    intro R hR
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hn0 (omega / 2))
      (hR.trans (Nat.le_ceil R))
    simpa only [Real.log_rpow hn0] using hh
  have hbo : sourceBudget y Rold (tupleBudget omega N y) :=
    ⟨hT.le, hpower.le.trans hold, hTbudget.trans (hlogR Rold hold),
      hSourceLog.trans (hlogR Rold hold)⟩
  have hbn : sourceBudget y Rnew (tupleBudget omega N y) :=
    ⟨hT.le, hpower.le.trans hnew, hTbudget.trans (hlogR Rnew hnew),
      hSourceLog.trans (hlogR Rnew hnew)⟩
  have hsquare : y ^ 2 < (N : ℝ) ^ (omega / 2) := by
    rw [← hpower]
    simpa only [Real.rpow_two] using
      Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < y) hT
  exact ⟨hy4, hbo, hbn, hsquare.trans_le hold, hsquare.trans_le hnew⟩

theorem exists_eventually_actualMinus_middle_quadratic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ omega : ℝ, 0 < omega →
      ∀ᶠ N : ℕ in atTop, ∀ cap : ℕ, Even N → ∀ y Rold Rnew a : ℝ,
      0 < y → y ≤ (cap : ℝ) → a ≤ omega / 6 →
      movingCutoff omega N ≤ logCoordinate N y → logCoordinate N y < a →
      (N : ℝ) ^ (omega / 2) ≤ Rold → (N : ℝ) ^ (omega / 2) ≤ Rnew →
      |(actualSmallRosserMinusDensity N cap y Rnew -
          actualSmallRosserMinusDensity N cap y Rold) * Real.log (N : ℝ) / singularSeries N| ≤
        (C / omega ^ 3) * (logCoordinate N y) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_actualMinus_normalized_quadratic_bound
  refine ⟨C, hC, ?_⟩
  intro omega homega
  filter_upwards [eventually_middle_physical_parameters omega homega] with N hparameters
  intro cap hEven y Rold Rnew a hy hcap ha hmiddle hsmall hold hnew
  obtain ⟨hy4, ho, hn, _hgo, _hgn⟩ := hparameters.2
    y Rold Rnew a hy ha hmiddle hsmall hold hnew
  exact hbound omega homega N cap hparameters.1 hEven y Rold Rnew hy4 hcap ho hn

#print axioms exp_inverse_div_le_quadratic
#print axioms exists_actualEuler_normalized_logCoordinate_bound
#print axioms exists_normalizedTailPair_quadratic_bound
#print axioms exists_actualMinus_normalized_quadratic_bound
#print axioms eventually_log_four_lt_movingCutoff_mul_log
#print axioms eventually_middle_physical_parameters
#print axioms exists_eventually_actualMinus_middle_quadratic_bound
end P1FifthMiddleNormalizedPointwise
#print axioms exists_actualSmallEulerProduct_le_singularSeries_log
#print axioms actualSmallRosserMinusDensity_ratio_le_selected_boundary
#print axioms P1OriginalSmallCutoffActualLowerTail.actualMinus_sub_eq_deficit_sub
#print axioms P1OriginalSmallCutoffActualLowerTail.lowerDeficit_nonneg
#print axioms P1OriginalSmallCutoffActualLowerTail.abs_actualMinus_sub_le_deficits
#print axioms P1OriginalSmallCutoffActualLowerTail.actualMinus_sub_le_old_deficit
#print axioms P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_pair_exp_bound
#print axioms P1OriginalFifthMovingHarmonicEnvelope.tailEnvelope_le_uniform_exp
#print axioms P1OriginalFifthMovingScaleLimit.movingCutoff_tendsto_zero
#print axioms P1OriginalFifthMovingScaleLimit.eventually_moving_scale_budgets
#print axioms MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.exists_actualT_exp_bound
#print axioms P1OriginalSmallCutoffActualTail.root_covers_actual_cutoff
#print axioms P1OriginalSmallCutoffActualTail.actual_suzuki_cutoff_all_primes
#print axioms P1OriginalSmallCutoffActualTail.actual_suzukiVProduct_eq_euler
#print axioms P1OriginalSmallCutoffActualTail.exists_actual_goldbachT_exp_bound
#print axioms P1OriginalSmallCutoffActualLowerTail.lowerDeficit_eq_actualT
#print axioms P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_deficit_exp_bound

open Set
open scoped List
theorem historicalPrefixProject_comp {α : Type*} {r d e : ℕ}
    (hrd : r ≤ d) (hde : d ≤ e) (t : Fin e → α) :
    historicalPrefixProject hrd (historicalPrefixProject hde t) =
      historicalPrefixProject (hrd.trans hde) t := by
  funext i
  rfl

namespace HistoricalThirdCoarse.P1ActualTuple
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
private theorem singleton_admissible_iff (Q : ℝ) (p : ℕ) (hp : 0 < p) :
    ordinaryRosserPrefixAdmissible false Q [p] ↔ (p : ℝ) ^ 3 < Q := by
  have hsq : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  have hprod : (p : ℝ) ≤ (p : ℝ) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) p)
    simpa only [mul_one, pow_succ, mul_comm] using hm
  have hc : UpperAdmissibleSet Q [p].toFinset ↔ (p : ℝ) ^ 3 < Q := by
    simp [UpperAdmissibleSet, Finset.filter_singleton, pow_succ, mul_comm]
  simp only [ordinaryRosserPrefixAdmissible, Bool.false_eq_true, if_false,
    List.prod_cons, List.prod_nil, mul_one]
  rw [hc]
  exact ⟨fun h => h.2, fun h => ⟨hprod.trans_lt h, h⟩⟩

/-- The first label stop belongs to the actual parent admission. -/
theorem parent_two_iff (e chi : ℝ) (m : ℕ) (omega N : ℝ)
    (p : Fin 3 → ℕ) (hp0 : 0 < p 0) :
    FirstExitValidSelection (policy e chi m omega N) [] true (List.ofFn p).dropLast ↔
      (p 0 : ℝ) ^ 3 < N ^ initial e ∧ firstStop e m N [p 0] := by
  have hdrop : (List.ofFn p).dropLast = [p 0, p 1] := by simp [List.ofFn_succ]
  rw [hdrop]
  simp only [FirstExitValidSelection, Bool.not_true, Bool.not_false, policy_even,
    and_true]
  rw [policy_through_two e chi m omega N false [p 0] (by simp)]
  simp [initialPolicy, oddFirstExitPolicy, singleton_admissible_iff _ _ hp0]

end HistoricalThirdCoarse.P1ActualTuple
namespace HistoricalThirdCoarse.P1OriginalCoarseFifth
def thirdHistory (p : Fin 5 → ℕ) : List ℕ := [p 2, p 1, p 0]

def thirdOwner {m : ℕ} (j : Fin 5 → Fin (m + 1)) : Cell m :=
  historicalPrefixProject (by omega : 3 ≤ 5) j

def thirdCoordinates (t : Fin 5 → ℝ) : Fin 3 → ℝ :=
  historicalPrefixProject (by omega : 3 ≤ 5) t

theorem thirdHistory_log (N : ℕ) (p : Fin 5 → ℕ) :
    primeHistoryLogCoordinates (N : ℝ) 3 (thirdHistory p) =
      thirdCoordinates (actualPrimeTupleLog N p) := by
  funext i
  fin_cases i <;> simp [thirdHistory, thirdCoordinates, historicalPrefixProject,
    primeHistoryLogCoordinates, primeHistoryTuple, actualPrimeTupleLog]

theorem thirdHistory_active_iff_log {N : ℕ} (hN : 1 < N)
    (omega : ℝ) (p : Fin 5 → ℕ) (hpos : ∀ i, 0 < p i) :
    active omega (N : ℝ) (thirdHistory p) ↔ omega ≤ actualPrimeTupleLog N p 2 := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  rw [thirdHistory, active_triple, ← actualPrimeTupleLog_rpow hN p hpos 2,
    Real.rpow_le_rpow_left_iff hNr]

/-- The fourth selection is even and always retained by the ORIGINAL
policy. The singleton still includes firstStop at the initial level. -/
theorem original_parent_valid_iff (e chi : ℝ) (m : ℕ) (omega N : ℝ)
    (p : Fin 5 → ℕ) (hprime : ∀ i, Nat.Prime (p i)) (hsort : StrictAnti p) :
    FirstExitValidSelection (policy e chi m omega N) [] true (List.ofFn p).dropLast ↔
      firstStop e m N [p 0] ∧
        (p 0 : ℝ) ^ 3 < N ^ initial e ∧
        (p 0 : ℝ) ^ 3 < rawLevel e chi m omega N (thirdHistory p) ∧
        (p 0 : ℝ) * p 1 * (p 2 : ℝ) ^ 3 < rawLevel e chi m omega N (thirdHistory p) := by
  have hdrop : (List.ofFn p).dropLast = [p 0, p 1, p 2, p 3] := by
    simp [List.ofFn_succ]
  have hv : FirstExitValidSelection (policy e chi m omega N)
        [] true (List.ofFn p).dropLast ↔
      FirstExitValidSelection (policy e chi m omega N) [] true [p 0, p 1] ∧
        policy e chi m omega N false (thirdHistory p) = true := by
    rw [hdrop]
    simp [FirstExitValidSelection, policy_even, thirdHistory, and_assoc]
  let q : Fin 3 → ℕ := ![p 0, p 1, p 2]
  have hf : FirstExitValidSelection (policy e chi m omega N) [] true [p 0, p 1] ↔
      (p 0 : ℝ) ^ 3 < N ^ initial e ∧ firstStop e m N [p 0] := by
    simpa [q, List.ofFn_succ] using
      P1ActualTuple.parent_two_iff e chi m omega N q (hprime 0).pos
  rw [hv, hf]
  have ht := policy_third_iff e chi m omega N (p 0) (p 1) (p 2) (hprime 2).pos
    (hsort (by decide : (1 : Fin 5) < 2)) (hsort (by decide : (0 : Fin 5) < 1))
  change (policy e chi m omega N false (thirdHistory p) = true) ↔
    ((p 0 : ℝ) ^ 3 < rawLevel e chi m omega N (thirdHistory p) ∧
      (p 0 : ℝ) * p 1 * (p 2 : ℝ) ^ 3 < rawLevel e chi m omega N (thirdHistory p)) at ht
  rw [ht]
  tauto

def firstLabelRegion (e : ℝ) (m : ℕ) : Set (Fin 5 → ℝ) :=
  {t | ∃ i : Fin (m + 1),
    logPrimeMeshPoint 0 (19 / 96) m i.val ≤ t 0 ∧
    t 0 < logPrimeMeshPoint 0 (19 / 96) m (i.val + 1) ∧
    logPrimeMeshPoint 0 (19 / 96) m (i.val + 1) ≤ VariableEnvelope.extendedFirstStop - 4 * e}

theorem firstStop_iff_log (e : ℝ) (m N : ℕ) (p : Fin 5 → ℕ) :
    firstStop e m (N : ℝ) [p 0] ↔ actualPrimeTupleLog N p ∈ firstLabelRegion e m := by
  simp [firstStop, firstLabelRegion, primeHistoryLogCoordinates,
    primeHistoryTuple, actualPrimeTupleLog]

def thirdCellExponent (e chi : ℝ) (m : ℕ) (j : Fin 5 → Fin (m + 1)) : ℝ :=
  if thirdOwner j ∈ cells e chi m then levelExponent e (box m (thirdOwner j)) else initial e

def currentExponent (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (j : Fin 5 → Fin (m + 1)) (t : Fin 5 → ℝ) : ℝ :=
  if omega ≤ t 2 then thirdCellExponent e chi m j else initial e

theorem thirdHistory_on_projected_cell (m N : ℕ)
    (j : Fin 5 → Fin (m + 1)) (p : Fin 5 → ℕ)
    (ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    primeHistoryLogCoordinates (N : ℝ) 3 (thirdHistory p) ∈
      logPrimeMeshCell 0 (19 / 96) m (thirdOwner j) := by
  rw [thirdHistory_log]
  exact mem_logPrimeMeshCell_historicalPrefixProject (by omega : 3 ≤ 5) ht

/-- An unselected projected owner is outside ALL selected third cells,
including at internal half-open mesh boundaries. -/
theorem thirdHistory_outside_selected_cells (e chi : ℝ) (m N : ℕ)
    (j : Fin 5 → Fin (m + 1)) (hj : thirdOwner j ∉ cells e chi m)
    (p : Fin 5 → ℕ)
    (ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    ∀ q ∈ cells e chi m, primeHistoryLogCoordinates (N : ℝ) 3 (thirdHistory p) ∉
      logPrimeMeshCell 0 (19 / 96) m q := by
  intro q hq hmem
  have heq := logPrimeMeshCell_unique (by norm_num : (0 : ℝ) ≤ 19 / 96)
    hmem (thirdHistory_on_projected_cell m N j p ht)
  exact hj (heq ▸ hq)

/-- The actual raw level is computed on this same fifth owner, with an
inclusive rough activation and the original initial fallback. -/
theorem rawLevel_on_fifth_cell (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (N : ℕ) (hN : 1 < N) (p : Fin 5 → ℕ) (hpos : ∀ i, 0 < p i)
    (j : Fin 5 → Fin (m + 1))
    (ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    rawLevel e chi m omega (N : ℝ) (thirdHistory p) =
      (N : ℝ) ^ currentExponent e chi m omega j (actualPrimeTupleLog N p) := by
  have ha := thirdHistory_active_iff_log hN omega p hpos
  by_cases hr : omega ≤ actualPrimeTupleLog N p 2
  · by_cases hj : thirdOwner j ∈ cells e chi m
    · rw [rawLevel_on_cell e chi m omega (N : ℝ) (thirdHistory p) (ha.mpr hr)
        (thirdOwner j) hj (thirdHistory_on_projected_cell m N j p ht)]
      simp only [currentExponent, if_pos hr, thirdCellExponent, if_pos hj]
    · rw [rawLevel_outside e chi m omega (N : ℝ) (thirdHistory p)
        (thirdHistory_outside_selected_cells e chi m N j hj p ht)]
      simp only [currentExponent, if_pos hr, thirdCellExponent, if_neg hj]
  · rw [rawLevel_inactive e chi m omega (N : ℝ) (thirdHistory p) (fun h => hr (ha.mp h))]
    simp only [currentExponent, if_neg hr]

/-- Seven parent rows retain BOTH first cubes and the raw third cube.
The first-label stop is an additional original policy condition. -/
def jointRegion (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (j : Fin 5 → Fin (m + 1)) : Set (Fin 5 → ℝ) :=
  {t | t ∈ firstLabelRegion e m ∧ t ∈ primeAffineGateRegion historicalUnorderedThirdGateForms
    (historicalUnorderedThirdGateBounds (initial e) (currentExponent e chi m omega j t))}

theorem mem_jointRegion (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (j : Fin 5 → Fin (m + 1)) (t : Fin 5 → ℝ) :
    t ∈ jointRegion e chi m omega j ↔
      t ∈ firstLabelRegion e m ∧ StrictAnti t ∧ 3 * t 0 < initial e ∧
        3 * t 0 < currentExponent e chi m omega j t ∧
        t 0 + t 1 + 3 * t 2 < currentExponent e chi m omega j t := by
  simp only [jointRegion, Set.mem_setOf_eq, mem_historicalUnorderedThirdGateRegion]

def candidates (e chi : ℝ) (m : ℕ) (omega : ℝ) (N cap : ℕ) : Finset (Fin 5 → ℕ) :=
  firstExitFrontierTuples 4 (policy e chi m omega (N : ℝ))
    (roughPrimeUniverse N cap 0 ((N : ℝ) ^ (19 / 96 : ℝ)))

/-- This is the original first-stop tree, not D.upperThirdPolicy. There
is NO fifth own-cube admission premise in this candidate dictionary. -/
theorem mem_candidates_iff_log_on_cell (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ))
    (p : Fin 5 → ℕ) (j : Fin 5 → Fin (m + 1))
    (ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    p ∈ candidates e chi m omega N cap ↔
      (∀ i, Nat.Prime (p i) ∧ ¬p i ∣ N ∧ 0 ≤ (p i : ℝ) ∧
        (p i : ℝ) < (N : ℝ) ^ (19 / 96 : ℝ)) ∧
      actualPrimeTupleLog N p ∈ jointRegion e chi m omega j := by
  rw [candidates, mem_actualPrimeFrontierTuples_iff_of_cutoff_le_cap 4 _ N cap 0 _ hcap]
  constructor
  · rintro ⟨hsort, hp, hv⟩
    have hpos : ∀ i, 0 < p i := fun i => (hp i).1.pos
    have hc := (original_parent_valid_iff e chi m omega (N : ℝ) p
      (fun i => (hp i).1) hsort).mp hv
    rw [rawLevel_on_fifth_cell e chi m omega N hN p hpos j ht] at hc
    have hlog := (historicalUnorderedThird_cube_tests_iff_log hN (initial e)
      (currentExponent e chi m omega j (actualPrimeTupleLog N p)) p hpos).mp hc.2
    exact ⟨hp, (mem_jointRegion e chi m omega j _).mpr
      ⟨(firstStop_iff_log e m N p).mp hc.1,
        (actualPrimeTupleLog_strictAnti_iff hN p hpos).mpr hsort, hlog⟩⟩
  · rintro ⟨hp, hg⟩
    have hpos : ∀ i, 0 < p i := fun i => (hp i).1.pos
    have hh := (mem_jointRegion e chi m omega j _).mp hg
    have hsort := (actualPrimeTupleLog_strictAnti_iff hN p hpos).mp hh.2.1
    refine ⟨hsort, hp, (original_parent_valid_iff e chi m omega (N : ℝ) p
      (fun i => (hp i).1) hsort).mpr ⟨(firstStop_iff_log e m N p).mpr hh.1, ?_⟩⟩
    rw [rawLevel_on_fifth_cell e chi m omega N hN p hpos j ht]
    exact (historicalUnorderedThird_cube_tests_iff_log hN (initial e)
      (currentExponent e chi m omega j (actualPrimeTupleLog N p)) p hpos).mpr hh.2.2

end HistoricalThirdCoarse.P1OriginalCoarseFifth
namespace P1OriginalCoarseFifthContinuation
open HistoricalThirdCoarse
abbrev Label4 (m : ℕ) := Fin 4 → Fin (m + 1)
abbrev Label5 (m : ℕ) := Fin 5 → Fin (m + 1)

/-- Fifth tables are fixed before N. Whole-cell activation is checked at the
projected third lower endpoint, retaining equality at the rough boundary. -/
def selectedFifthCells (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) : Finset (Label5 m) :=
  J5.filter fun j =>
    historicalPrefixProject (by omega : 3 ≤ 5) j ∈ cells (e : ℝ) chi m ∧
      omega ≤ (qLogPrimeMeshLo 0 (19 / 96) m
        (historicalPrefixProject (by omega : 3 ≤ 5) j) 2 : ℝ)

theorem mem_selectedFifthCells (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m) :
    j ∈ selectedFifthCells e chi m omega J5 ↔
      j ∈ J5 ∧ historicalPrefixProject (by omega : 3 ≤ 5) j ∈ cells (e : ℝ) chi m ∧
        omega ≤ (qLogPrimeMeshLo 0 (19 / 96) m
          (historicalPrefixProject (by omega : 3 ≤ 5) j) 2 : ℝ) := by
  simp only [selectedFifthCells, Finset.mem_filter]

end P1OriginalCoarseFifthContinuation

namespace P1OriginalCoarseFifthContinuation
def old5 (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ) (j : Label5 m) : ℚ :=
  let q := historicalPrefixProject (by omega : 4 ≤ 5) j
  if q ∈ P1OriginalCoarseContinuation.selectedFourthCells e chi m omega J4 then cap4 q
  else P1OriginalCoarseContinuation.thirdCellExponent e m q

/-- The fifth check compares only with the actual inherited fourth value.
No initial <= third comparison is present. -/
def h45Check (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) : Bool :=
  @decide _ (Finset.decidableDforallFinset (s := selectedFifthCells e chi m omega J5)
    (p := fun j _ => old5 e chi m omega J4 cap4 j ≤ cap5 j))

theorem h45Check_sound (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (hcheck : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    ∀ j ∈ selectedFifthCells e chi m omega J5, old5 e chi m omega J4 cap4 j ≤ cap5 j := by
  simpa only [h45Check, decide_eq_true_eq] using hcheck

end P1OriginalCoarseFifthContinuation
namespace P1OriginalHistoricalFifthOwnCubeAffineGates
open HistoricalThirdCoarse HistoricalThirdCoarse.P1OriginalCoarseFifth P1OriginalCoarseFifthContinuation
theorem selected_cell_rough (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5) {t : Fin 5 → ℝ}
    (ht : t ∈ logPrimeMeshCell 0 (19 / 96) m j) : omega ≤ t 2 := by
  have hc := (mem_selectedFifthCells e chi m omega J5 j).mp hj
  have ht3 := mem_logPrimeMeshCell_historicalPrefixProject (by omega : 3 ≤ 5) ht
  have hlo := (mem_logPrimeMeshCell.mp ht3 (2 : Fin 3)).1
  have hreal : (qLogPrimeMeshLo 0 (19 / 96) m
      (historicalPrefixProject (by omega : 3 ≤ 5) j) 2 : ℝ) ≤ t 2 := by
    rw [congrFun (cast_qLogPrimeMeshLo 0 (19 / 96) m
      (historicalPrefixProject (by omega : 3 ≤ 5) j)) 2]
    have htwo : (⟨2, by decide⟩ : Fin 5) = (2 : Fin 5) := Fin.ext rfl
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat, historicalPrefixProject,
      Fin.castLE, Fin.coe_ofNat_eq_mod, Nat.reduceMod, htwo] using hlo
  exact hc.2.2.trans hreal

/-- Current third cap is the original selected Gamma-2e on this SAME
owner. The firstStop and initial first cube are not discarded. -/
theorem selected_currentExponent (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5) {t : Fin 5 → ℝ}
    (ht : t ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    currentExponent (e : ℝ) chi m omega j t = levelExponent (e : ℝ) (box m (thirdOwner j)) := by
  have hr := selected_cell_rough e chi m omega J5 j hj ht
  have hc : thirdOwner j ∈ cells (e : ℝ) chi m :=
    ((mem_selectedFifthCells e chi m omega J5 j).mp hj).2.1
  simp only [currentExponent, if_pos hr, thirdCellExponent, if_pos hc]

end P1OriginalHistoricalFifthOwnCubeAffineGates
namespace P1OriginalFifthMovingScaleLimit
open HistoricalThirdCoarse.P1OriginalCoarseFifth P1OriginalCoarseFifthContinuation
theorem old5_ge_original_third_of_h34Check
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (hcheck : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (j : Label5 m) :
    HistoricalThirdCoarse.levelExponent (e : ℝ)
      (HistoricalThirdCoarse.box m (thirdOwner j)) ≤ (old5 e chi m omega J4 cap4 j : ℝ) := by
  have hthird : (P1OriginalCoarseContinuation.thirdCellExponent e m
      (historicalPrefixProject (by omega : 4 ≤ 5) j) : ℝ) =
      HistoricalThirdCoarse.levelExponent (e : ℝ)
        (HistoricalThirdCoarse.box m (thirdOwner j)) := by
    rw [P1OriginalCoarseContinuation.cast_thirdCellExponent]
    simp only [historicalPrefixProject_comp, thirdOwner]
  unfold old5
  dsimp only
  split_ifs with hsel
  · have hc := P1OriginalCoarseContinuation.h34Check_sound
      e chi m omega J4 cap4 hcheck _ hsel
    have hr : (P1OriginalCoarseContinuation.thirdCellExponent e m
        (historicalPrefixProject (by omega : 4 ≤ 5) j) : ℝ) ≤
        (cap4 (historicalPrefixProject (by omega : 4 ≤ 5) j) : ℝ) := by
      exact_mod_cast hc
    simpa only [hthird] using hr
  · exact hthird.symm.le

end P1OriginalFifthMovingScaleLimit
theorem actualPrimeTupleLog_sum_prod {d N : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, 0 < p i) :
    (∑ i, actualPrimeTupleLog N p i) =
      Real.log (∏ i, p i : ℕ) / Real.log (N : ℝ) := by
  unfold actualPrimeTupleLog
  rw [← Finset.sum_div]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin d)), (p i : ℝ) ≠ 0 := by
    intro i _
    exact_mod_cast (hp i).ne'
  rw [← Real.log_prod hne, ← Nat.cast_prod]



/-- The real residual level, without any alteration of its strict ceiling. -/


def primeTupleOwnCubeForm {k : ℕ} (t : Fin (k + 1) → ℝ) : ℝ :=
  (∑ i, t i) + 2 * t (Fin.last k)

def actualPrimeTupleOwnCubeMinus {k : ℕ} (N cap : ℕ) (lambda : ℝ)
    (p : Fin (k + 1) → ℕ) : ℝ :=
  if (∏ i, p i : ℕ) * (p (Fin.last k) : ℝ) ^ 2 < (N : ℝ) ^ lambda then
    actualSmallRosserMinusDensity N cap (p (Fin.last k) : ℝ)
      ((N : ℝ) ^ lambda / (∏ i, p i : ℕ)) * Real.log (N : ℝ) / singularSeries N
  else 0

theorem actualPrimeTupleOwnCube_iff {k N : ℕ} (hN : 1 < N)
    (p : Fin (k + 1) → ℕ) (hp : ∀ i, 0 < p i) (lambda : ℝ) :
    (∏ i, p i : ℕ) * (p (Fin.last k) : ℝ) ^ 2 < (N : ℝ) ^ lambda ↔
      primeTupleOwnCubeForm (actualPrimeTupleLog N p) < lambda := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hP : (0 : ℝ) < (∏ i, p i : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hp i)
  have hprod : (N : ℝ) ^ (∑ i, actualPrimeTupleLog N p i) = (∏ i, p i : ℕ) := by
    rw [actualPrimeTupleLog_sum_prod p hp]
    exact residual_rpow_log_div _ _ hNr hP
  have hpow : (N : ℝ) ^ primeTupleOwnCubeForm (actualPrimeTupleLog N p) =
      (∏ i, p i : ℕ) * (p (Fin.last k) : ℝ) ^ 2 := by
    rw [primeTupleOwnCubeForm, Real.rpow_add (by positivity), hprod,
      mul_comm (2 : ℝ), Real.rpow_mul (by positivity),
      actualPrimeTupleLog_rpow hN p hp, Real.rpow_two]
  rw [← hpow]
  exact Real.rpow_lt_rpow_left_iff hNr

namespace HistoricalThirdCoarse.P1OriginalSmallCoordinate
theorem fifth_numerator_gap (omega gamma lambda : ℝ) (t : Fin 5 → ℝ)
    (hactive : omega ≤ t 2) (hcube : t 0 + t 1 + 3 * t 2 < gamma)
    (horder : t 3 < t 2) (hlevel : gamma ≤ lambda) :
    2 * omega - t 3 - t 4 < lambda - ∑ i, t i ∧
      omega - t 4 < lambda - ∑ i, t i := by
  have hsum : (∑ i, t i) = t 0 + t 1 + t 2 + t 3 + t 4 := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [hsum]
  constructor <;> linarith

theorem actual_quotient_gt_rpow_of_gap {d N : ℕ} (hN : 1 < N)
    (p : Fin d → ℕ) (hpos : ∀ i, 0 < p i) (lambda c : ℝ)
    (hgap : c < lambda - ∑ i, actualPrimeTupleLog N p i) :
    (N : ℝ) ^ c < (N : ℝ) ^ lambda / (∏ i, p i : ℕ) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hP : (0 : ℝ) < (∏ i, p i : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hpos i)
  have hquot : (N : ℝ) ^ lambda / (∏ i, p i : ℕ) =
      (N : ℝ) ^ (lambda - ∑ i, actualPrimeTupleLog N p i) := by
    rw [actualPrimeTupleLog_sum_prod p hpos]
    exact (residual_rpow_level_div _ _ _ hn hP).symm
  rw [hquot, Real.rpow_lt_rpow_left_iff hn]
  exact hgap

end HistoricalThirdCoarse.P1OriginalSmallCoordinate
namespace P1OriginalFifthWeightedSourceReduction
abbrev sourceCarrier (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (N cap : ℕ) : Finset (Fin 5 → ℕ) :=
  firstExitFrontierTuples 4
    (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
    (roughPrimeUniverse N cap 0 ((N : ℝ) ^ (19 / 96 : ℝ)))

end P1OriginalFifthWeightedSourceReduction
namespace P1OriginalFifthMiddleShellBinMoment
open P1OriginalCoarseFifthContinuation P1OriginalFifthWeightedSourceReduction
abbrev Tuple := Fin 5 → ℕ

def shellCell (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (N cap : ℕ) (j : Label5 m) : Finset Tuple :=
  (sourceCarrier e chi m omega N cap).filter fun p =>
    delta ≤ actualPrimeTupleLog N p 4 ∧ actualPrimeTupleLog N p 4 < a ∧
      actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19/96) m j

end P1OriginalFifthMiddleShellBinMoment
namespace P1OriginalFifthMiddleShellRemainderSplit
open P1OriginalCoarseFifthContinuation P1OriginalFifthMiddleShellBinMoment
def cellDifference (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (cap5 : Label5 m → ℚ) (N cap : ℕ) (j : Label5 m) (p : Tuple) : ℝ :=
  actualPrimeTupleOwnCubeMinus N cap (cap5 j:ℝ) p -
    actualPrimeTupleOwnCubeMinus N cap (old5 e chi m omega J4 cap4 j:ℝ) p

end P1OriginalFifthMiddleShellRemainderSplit
namespace P1OriginalFifthUniformSmallRemainder
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth P1OriginalFifthWeightedSourceReduction P1OriginalFifthMovingScaleLimit P1OriginalFifthMiddleShellBinMoment P1OriginalFifthMiddleShellRemainderSplit P1FifthMiddleNormalizedPointwise
theorem exists_eventually_cellDifference_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ),
      0 < omega → ∀ (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
        (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ),
      P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true →
      h45Check e chi m omega J4 cap4 J5 cap5 = true →
      ∀ a : ℝ, a ≤ omega / 6 →
      ∀ᶠ N : ℕ in evenTargets, ∀ cap : ℕ,
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ) →
      ∀ j ∈ selectedFifthCells e chi m omega J5,
      ∀ p ∈ shellCell e chi m omega (movingCutoff omega N) a N cap j,
      |cellDifference e chi m omega J4 cap4 cap5 N cap j p| ≤
        (C / omega ^ 3) * (actualPrimeTupleLog N p 4) ^ 2 := by
  obtain ⟨C, hC, hsource⟩ := exists_eventually_actualMinus_middle_quadratic_bound
  refine ⟨C, hC, ?_⟩
  intro e chi m omega homega J4 cap4 J5 cap5 h34 h45 a ha
  filter_upwards [(hsource omega homega).filter_mono inf_le_left,
    (eventually_ge_atTop (2 : ℕ)).filter_mono inf_le_left,
    (show ∀ᶠ N : ℕ in evenTargets, 0 < N ∧ Even N from
      (Filter.eventually_mem_principal _).filter_mono inf_le_right)]
    with N hs hN he cap hcap j hj p hp
  obtain ⟨hp, hmiddle, hsmall, ht⟩ := Finset.mem_filter.mp hp
  have hN' : 1 < N := by omega
  have hc : p ∈ candidates (e : ℝ) chi m omega N cap := by
    simpa only [sourceCarrier, candidates] using hp
  have hd := (mem_candidates_iff_log_on_cell (e : ℝ) chi m omega N cap hN' hcap p j ht).mp hc
  have hpos : ∀ i, 0 < p i := fun i => (hd.1 i).1.pos
  have hg := (mem_jointRegion (e : ℝ) chi m omega j _).mp hd.2
  have hactive := P1OriginalHistoricalFifthOwnCubeAffineGates.selected_cell_rough
    e chi m omega J5 j hj ht
  have hcurrent := P1OriginalHistoricalFifthOwnCubeAffineGates.selected_currentExponent
    e chi m omega J5 j hj ht
  have hcube : actualPrimeTupleLog N p 0 + actualPrimeTupleLog N p 1 +
      3 * actualPrimeTupleLog N p 2 < HistoricalThirdCoarse.levelExponent (e : ℝ)
        (HistoricalThirdCoarse.box m (thirdOwner j)) := by
    simpa only [hcurrent] using hg.2.2.2.2
  have h34j := old5_ge_original_third_of_h34Check e chi m omega J4 cap4 h34 j
  have h45j : (old5 e chi m omega J4 cap4 j : ℝ) ≤ cap5 j := by
    exact_mod_cast h45Check_sound e chi m omega J4 cap4 J5 cap5 h45 j hj
  have hgo := (HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap
    omega _ (old5 e chi m omega J4 cap4 j : ℝ) (actualPrimeTupleLog N p)
    hactive hcube (hg.2.1 (by decide : (2 : Fin 5) < 3)) h34j).2
  have hgn := (HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap
    omega _ (cap5 j : ℝ) (actualPrimeTupleLog N p)
    hactive hcube (hg.2.1 (by decide : (2 : Fin 5) < 3)) (h34j.trans h45j)).2
  have hgapOld : omega / 2 < (old5 e chi m omega J4 cap4 j : ℝ) -
      ∑ i, actualPrimeTupleLog N p i := by linarith
  have hgapNew : omega / 2 < (cap5 j : ℝ) -
      ∑ i, actualPrimeTupleLog N p i := by linarith
  have hRold := HistoricalThirdCoarse.P1OriginalSmallCoordinate.actual_quotient_gt_rpow_of_gap
    hN' p hpos (old5 e chi m omega J4 cap4 j : ℝ) (omega / 2) hgapOld
  have hRnew := HistoricalThirdCoarse.P1OriginalSmallCoordinate.actual_quotient_gt_rpow_of_gap
    hN' p hpos (cap5 j : ℝ) (omega / 2) hgapNew
  have hgateOld : (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 <
      (N : ℝ) ^ (old5 e chi m omega J4 cap4 j : ℝ) := by
    apply (actualPrimeTupleOwnCube_iff hN' p hpos _).mpr
    unfold primeTupleOwnCubeForm
    change (∑ i, actualPrimeTupleLog N p i) + 2 * actualPrimeTupleLog N p 4 < _
    linarith
  have hgateNew : (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ (cap5 j : ℝ) := by
    apply (actualPrimeTupleOwnCube_iff hN' p hpos _).mpr
    unfold primeTupleOwnCubeForm
    change (∑ i, actualPrimeTupleLog N p i) + 2 * actualPrimeTupleLog N p 4 < _
    linarith
  have hb := hs cap he.2 (p 4 : ℝ)
    ((N : ℝ) ^ (old5 e chi m omega J4 cap4 j : ℝ) / (∏ i, p i : ℕ))
    ((N : ℝ) ^ (cap5 j : ℝ) / (∏ i, p i : ℕ)) a
    (by exact_mod_cast hpos 4) ((hd.1 4).2.2.2.le.trans hcap) ha
    hmiddle hsmall hRold.le hRnew.le
  have heq : cellDifference e chi m omega J4 cap4 cap5 N cap j p =
      (actualSmallRosserMinusDensity N cap (p 4 : ℝ)
          ((N : ℝ) ^ (cap5 j : ℝ) / (∏ i, p i : ℕ)) -
        actualSmallRosserMinusDensity N cap (p 4 : ℝ)
          ((N : ℝ) ^ (old5 e chi m omega J4 cap4 j : ℝ) / (∏ i, p i : ℕ))) *
          Real.log (N : ℝ) / singularSeries N := by
    simp only [cellDifference, actualPrimeTupleOwnCubeMinus,
      show (Fin.last 4 : Fin 5) = 4 by decide, if_pos hgateNew, if_pos hgateOld]
    ring
  rw [heq]
  simpa only [logCoordinate, actualPrimeTupleLog] using hb

#print axioms exists_eventually_cellDifference_quadratic
end P1OriginalFifthUniformSmallRemainder
#print axioms HistoricalThirdCoarse.P1ActualTuple.parent_two_iff
#print axioms HistoricalThirdCoarse.P1OriginalCoarseFifth.original_parent_valid_iff
#print axioms HistoricalThirdCoarse.P1OriginalCoarseFifth.rawLevel_on_fifth_cell
#print axioms HistoricalThirdCoarse.P1OriginalCoarseFifth.mem_candidates_iff_log_on_cell
#print axioms P1OriginalCoarseContinuation.h34Check_sound
#print axioms P1OriginalFifthMovingScaleLimit.old5_ge_original_third_of_h34Check
#print axioms HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap
#print axioms HistoricalThirdCoarse.P1OriginalSmallCoordinate.actual_quotient_gt_rpow_of_gap
#print axioms actualPrimeTupleOwnCube_iff
namespace P1OriginalFourthMovingPrimeIntervalBound
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
private theorem one_add_reciprocal_sum_le_euler (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    1 + ∑ p ∈ S, 1 / ((p : ℝ) - 1) ≤
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp1 : (1 : ℝ) < p := by
      exact_mod_cast (hprime p (Finset.mem_insert_self p S)).one_lt
    have hxp : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
    have hsum : 0 ≤ ∑ q ∈ S, 1 / ((q : ℝ) - 1) := by
      apply Finset.sum_nonneg
      intro q hq
      have hq1 : (1 : ℝ) < q := by
        exact_mod_cast (hprime q (Finset.mem_insert_of_mem hq)).one_lt
      positivity
    have hih : 1 + ∑ q ∈ S, 1 / ((q : ℝ) - 1) ≤
        ∏ q ∈ S, (1 + 1 / ((q : ℝ) - 1)) := by
      apply ih
      intro q hq
      exact hprime q (Finset.mem_insert_of_mem hq)
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have hmul := mul_le_mul_of_nonneg_left hih (by linarith :
      0 ≤ 1 + 1 / ((p : ℝ) - 1))
    nlinarith [mul_nonneg hxp hsum]

/-- Uniform real-endpoint interval mass, valid when the last-prime
exponents move with `N`. The pinned constant precedes every target, cap,
and endpoint. The strict upper endpoint and target deletion are literal. -/
theorem exists_uniform_reciprocal_interval_bound :
    ∃ K : ℝ, 1 < K ∧ ∀ (N cap : ℕ), Even N →
      ∀ w z : ℝ, 2 ≤ w → w ≤ z →
        (∑ p ∈ roughPrimeFinset N cap w z, 1 / ((p : ℝ) - 1)) ≤
          Real.log z / Real.log w * (1 + K / Real.log w) - 1 := by
  obtain ⟨K, hK, hinterval⟩ :=
    MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound
  refine ⟨K, hK, ?_⟩
  intro N cap hEven w z hw hwz
  let P := roughPrimeFinset N cap w z
  have hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p :=
    fun _ h => roughPrimeFinset_odd_of_even hEven h
  have hsum : 1 + ∑ p ∈ P, 1 / ((p : ℝ) - 1) ≤
      ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) :=
    one_add_reciprocal_sum_le_euler P (fun p h => (hp p h).1)
  have hprod := roughPrime_eulerProduct_le_inverseProduct N cap w z hEven
  have hM := hinterval P hp w z hw hwz
    (fun p h => (mem_roughPrimeFinset.mp h).2.2.2)
  change (∑ p ∈ P, 1 / ((p : ℝ) - 1)) ≤ _
  linarith [hsum.trans (hprod.trans hM)]

/-- The same theorem on a target-dependent power interval. There is no
fixed-exponent premise, so the lower exponent may move toward zero. -/
theorem actualPrimeReciprocalMass_le_moving_ratio
    (K : ℝ)
    (hK : ∀ (N cap : ℕ), Even N → ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      (∑ p ∈ roughPrimeFinset N cap w z, 1 / ((p : ℝ) - 1)) ≤
        Real.log z / Real.log w * (1 + K / Real.log w) - 1)
    (N : ℕ) (hEven : Even N) (lo hi : ℝ)
    (hlo : 2 ≤ (N : ℝ) ^ lo) (hlohi : lo ≤ hi) (hN : 1 < N) :
    actualPrimeReciprocalMass N lo hi ≤
      Real.log ((N : ℝ) ^ hi) / Real.log ((N : ℝ) ^ lo) *
        (1 + K / Real.log ((N : ℝ) ^ lo)) - 1 := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hwz : (N : ℝ) ^ lo ≤ (N : ℝ) ^ hi :=
    Real.rpow_le_rpow_of_exponent_le hn.le hlohi
  exact hK N (Nat.ceil ((N : ℝ) ^ hi)) hEven _ _ hlo hwz

/-- The terminal coordinate of a reciprocal bin has a summable main term
and a target-uniform `1/log N` error. This holds for moving `r`; there is
no fixed-exponent Mertens limit in the proof. -/
theorem weighted_last_prime_interval_le_terms
    (K : ℝ) (hKpos : 0 ≤ K)
    (hK : ∀ (N cap : ℕ), Even N → ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      (∑ p ∈ roughPrimeFinset N cap w z, 1 / ((p : ℝ) - 1)) ≤
        Real.log z / Real.log w * (1 + K / Real.log w) - 1)
    (N : ℕ) (hN : 1 < N) (hEven : Even N)
    (a : ℝ) (ha : 0 < a) (r : ℕ) (hr : 1 ≤ r)
    (hlo : 2 ≤ (N : ℝ) ^ (a / ((r : ℝ) + 1))) :
    (a / (r : ℝ)) * actualPrimeReciprocalMass N
        (a / ((r : ℝ) + 1))
        (a / (r : ℝ) + a / ((r : ℝ) * ((r : ℝ) + 1))) ≤
      2 * a / (r : ℝ) ^ 2 + 6 * K / Real.log (N : ℝ) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlohi : a / ((r : ℝ) + 1) ≤
      a / (r : ℝ) + a / ((r : ℝ) * ((r : ℝ) + 1)) := by
    have hsmall : a / ((r : ℝ) + 1) ≤ a / (r : ℝ) :=
      div_le_div_of_nonneg_left ha.le hrR (by linarith)
    have hextra : 0 ≤ a / ((r : ℝ) * ((r : ℝ) + 1)) := by positivity
    linarith
  have hwin := actualPrimeReciprocalMass_le_moving_ratio K hK N hEven
    (a / ((r : ℝ) + 1))
    (a / (r : ℝ) + a / ((r : ℝ) * ((r : ℝ) + 1)))
    hlo hlohi hN
  have hEq :
      (a / (r : ℝ)) *
        (Real.log ((N : ℝ) ^
            (a / (r : ℝ) + a / ((r : ℝ) * ((r : ℝ) + 1)))) /
            Real.log ((N : ℝ) ^ (a / ((r : ℝ) + 1))) *
          (1 + K / Real.log ((N : ℝ) ^ (a / ((r : ℝ) + 1)))) - 1) =
        2 * a / (r : ℝ) ^ 2 +
          K * ((r : ℝ) + 2) * ((r : ℝ) + 1) /
            ((r : ℝ) ^ 2 * Real.log (N : ℝ)) := by
    rw [Real.log_rpow hNpos, Real.log_rpow hNpos]
    field_simp [hrR.ne', hr1.ne', ha.ne', hlogN.ne']
    ring
  have hpoly : ((r : ℝ) + 2) * ((r : ℝ) + 1) ≤ 6 * (r : ℝ) ^ 2 := by
    have hrone : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [sq_nonneg ((r : ℝ) - 1)]
  have hnum : K * ((r : ℝ) + 2) * ((r : ℝ) + 1) ≤
      6 * K * (r : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hpoly hKpos]
  have hden : 0 ≤ (r : ℝ) ^ 2 * Real.log (N : ℝ) := by positivity
  have herr : K * ((r : ℝ) + 2) * ((r : ℝ) + 1) /
      ((r : ℝ) ^ 2 * Real.log (N : ℝ)) ≤
        6 * K / Real.log (N : ℝ) := by
    have h := div_le_div_of_nonneg_right hnum hden
    exact h.trans_eq (by field_simp [hrR.ne', hlogN.ne'] <;> ring)
  calc
    _ ≤ (a / (r : ℝ)) *
        (Real.log ((N : ℝ) ^
            (a / (r : ℝ) + a / ((r : ℝ) * ((r : ℝ) + 1)))) /
            Real.log ((N : ℝ) ^ (a / ((r : ℝ) + 1))) *
          (1 + K / Real.log ((N : ℝ) ^ (a / ((r : ℝ) + 1)))) - 1) :=
      mul_le_mul_of_nonneg_left hwin (div_nonneg ha.le hrR.le)
    _ = 2 * a / (r : ℝ) ^ 2 +
        K * ((r : ℝ) + 2) * ((r : ℝ) + 1) /
          ((r : ℝ) ^ 2 * Real.log (N : ℝ)) := hEq
    _ ≤ 2 * a / (r : ℝ) ^ 2 + 6 * K / Real.log (N : ℝ) := add_le_add (le_refl _) herr

end P1OriginalFourthMovingPrimeIntervalBound
namespace P1OriginalFifthMiddleShellBinMoment
open P1OriginalCoarseFifthContinuation P1OriginalFifthWeightedSourceReduction HistoricalThirdCoarse.P1OriginalCoarseFifth P1OriginalFourthMovingPrimeIntervalBound
def owner (a : ℝ) (N : ℕ) (p : Tuple) : ℕ :=
  ⌊a / actualPrimeTupleLog N p 4⌋₊

def shellBin (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (N cap : ℕ) (j : Label5 m) (r : ℕ) : Finset Tuple :=
  (shellCell e chi m omega delta a N cap j).filter fun p => owner a N p = r

def binLo (omega a : ℝ) (r : ℕ) : Fin 5 → ℝ :=
  ![omega,omega,omega,a/((r:ℝ)+1),a/((r:ℝ)+1)]

def binHi (a : ℝ) (r : ℕ) : Fin 5 → ℝ :=
  ![19/96,19/96,19/96,19/96,
    a/(r:ℝ)+a/((r:ℝ)*((r:ℝ)+1))]

def quadraticMoment (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (N cap : ℕ) (j : Label5 m) (r : ℕ) : ℝ :=
  ∑ p ∈ shellBin e chi m omega delta a N cap j r,
    (∏ i, 1/((p i:ℝ)-1)) * (actualPrimeTupleLog N p 4)^2

/-- Elementary ownership bounds at the actual fifth prime. -/
theorem owner_bounds (a t : ℝ) (ht : 0 < t) (hta : t < a) (r : ℕ)
    (hr : ⌊a/t⌋₊ = r) :
    1 ≤ r ∧ a/((r:ℝ)+1) < t ∧ t ≤ a/(r:ℝ) := by
  have ha : 0 < a := ht.trans hta
  have hratio : (1:ℝ) ≤ a/t := (one_le_div ht).mpr hta.le
  have hr1 : 1 ≤ r := by
    rw [← hr]
    exact (Nat.one_le_floor_iff _).mpr hratio
  have hrpos : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hfloor : (r:ℝ) ≤ a/t := by
    rw [← hr]
    exact Nat.floor_le (div_nonneg ha.le ht.le)
  have hnext : a/t < (r:ℝ)+1 := by
    simpa only [hr] using Nat.lt_floor_add_one (a/t)
  refine ⟨hr1,?_,?_⟩
  · apply (div_lt_iff₀ (by linarith : (0:ℝ)<(r:ℝ)+1)).mpr
    nlinarith [(div_lt_iff₀ ht).mp hnext]
  · apply (le_div_iff₀ hrpos).mpr
    nlinarith [(le_div_iff₀ ht).mp hfloor]

/-- The actual selected T3 carrier embeds in a box with THREE fixed
rough coordinates and TWO genuinely moving coordinates. -/
theorem shellBin_subset_prime_box
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ) (ha : 0<a)
    (J5 : Finset (Label5 m)) (N cap : ℕ) (hN : 1<N)
    (hcap : (N:ℝ)^(19/96:ℝ) ≤ (cap:ℝ))
    (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5) (r : ℕ) :
    shellBin e chi m omega delta a N cap j r ⊆
      actualPrimeBoxTuples N (binLo omega a r) (binHi a r) := by
  intro p hp
  obtain ⟨hpS,howner⟩ := Finset.mem_filter.mp hp
  obtain ⟨hcarrier,_hdelta,hta,htcell⟩ := Finset.mem_filter.mp hpS
  have hc : p ∈ candidates (e:ℝ) chi m omega N cap := by
    simpa only [sourceCarrier,candidates] using hcarrier
  have hd := (mem_candidates_iff_log_on_cell (e:ℝ) chi m omega
    N cap hN hcap p j htcell).mp hc
  have hanti := ((mem_jointRegion (e:ℝ) chi m omega j _).mp hd.2).2.1
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hpos (i : Fin 5) : 0 < actualPrimeTupleLog N p i := by
    have hp1 : (1:ℝ)<p i := by exact_mod_cast (hd.1 i).1.one_lt
    exact div_pos (Real.log_pos hp1) (Real.log_pos hn)
  have hcuts := owner_bounds a _ (hpos 4) hta r howner
  have hthird := P1OriginalHistoricalFifthOwnCubeAffineGates.selected_cell_rough
    e chi m omega J5 j hj htcell
  have hu (i : Fin 5) : actualPrimeTupleLog N p i < (19/96:ℝ) := by
    have h := (hd.1 i).2.2.2
    rw [← actualPrimeTupleLog_rpow hN p (fun k => (hd.1 k).1.pos) i] at h
    exact (Real.rpow_lt_rpow_left_iff hn).mp h
  have hrpos : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hextra : 0<a/((r:ℝ)*((r:ℝ)+1)) := by positivity
  apply (mem_actualPrimeBoxTuples_log_iff hN (binLo omega a r) (binHi a r) p).mpr
  refine ⟨fun i => ⟨(hd.1 i).1,(hd.1 i).2.1⟩,mem_logPrimeBox.mpr ?_⟩
  intro i
  fin_cases i
  · exact ⟨hthird.trans (hanti (by decide : (0:Fin 5)<2)).le,hu 0⟩
  · exact ⟨hthird.trans (hanti (by decide : (1:Fin 5)<2)).le,hu 1⟩
  · exact ⟨hthird,hu 2⟩
  · exact ⟨hcuts.2.1.le.trans (hanti (by decide : (3:Fin 5)<4)).le,hu 3⟩
  · exact ⟨hcuts.2.1.le,hcuts.2.2.trans_lt (lt_add_of_pos_right _ hextra)⟩

/-- A finite bound for the unweighted fourth-prime interval. Its lower
endpoint may move with the terminal reciprocal index. -/
theorem penultimate_mass_le_linear_index
    (K : ℝ) (hKpos : 0≤K)
    (hK : ∀ (N cap : ℕ), Even N → ∀ w z : ℝ, 2≤w → w≤z →
      (∑ p ∈ roughPrimeFinset N cap w z,1/((p:ℝ)-1)) ≤
        Real.log z/Real.log w*(1+K/Real.log w)-1)
    (N : ℕ) (hN : 1<N) (hEven : Even N)
    (a : ℝ) (ha : 0<a) (haRho : a≤(19/96:ℝ)) (r : ℕ) (hr : 1≤r)
    (hlow : 2≤(N:ℝ)^(a/((r:ℝ)+1))) :
    (a/(r:ℝ))*actualPrimeReciprocalMass N (a/((r:ℝ)+1)) (19/96:ℝ) ≤
      2*((19/96:ℝ)*(1+K/Real.log 2)) := by
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hr0 : (0:ℝ)<r := by linarith
  have hrp : (0:ℝ)<(r:ℝ)+1 := by linarith
  have hl : 0<a/((r:ℝ)+1) := div_pos ha hrp
  have hla : a/((r:ℝ)+1) ≤ a := by
    apply (div_le_iff₀ hrp).mpr
    nlinarith
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlogN : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hloglow : Real.log 2 ≤ Real.log ((N:ℝ)^(a/((r:ℝ)+1))) :=
    Real.log_le_log (by norm_num) hlow
  have hcorr : 1+K/Real.log ((N:ℝ)^(a/((r:ℝ)+1))) ≤ 1+K/Real.log 2 := by
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hKpos hlog2 hloglow)
  have hbound := actualPrimeReciprocalMass_le_moving_ratio K hK N hEven
    (a/((r:ℝ)+1)) (19/96:ℝ) hlow (hla.trans haRho) hN
  have hratio : Real.log ((N:ℝ)^(19/96:ℝ)) /
      Real.log ((N:ℝ)^(a/((r:ℝ)+1))) = (19/96:ℝ)*((r:ℝ)+1)/a := by
    rw [Real.log_rpow hn,Real.log_rpow hn]
    field_simp [hrp.ne',ha.ne',hlogN.ne']
  have hmass : actualPrimeReciprocalMass N (a/((r:ℝ)+1)) (19/96:ℝ) ≤
      ((19/96:ℝ)*(1+K/Real.log 2))*((r:ℝ)+1)/a := by
    rw [hratio] at hbound
    have hratio0 : 0≤(19/96:ℝ)*((r:ℝ)+1)/a := by positivity
    have hh := mul_le_mul_of_nonneg_left hcorr hratio0
    calc
      _ ≤ ((19/96:ℝ)*((r:ℝ)+1)/a) *
          (1+K/Real.log ((N:ℝ)^(a/((r:ℝ)+1)))) :=
        hbound.trans (sub_le_self _ zero_le_one)
      _ ≤ ((19/96:ℝ)*((r:ℝ)+1)/a)*(1+K/Real.log 2) := hh
      _ = _ := by ring
  have hC : 0≤(19/96:ℝ)*(1+K/Real.log 2) := by positivity
  calc
    _ ≤ (a/(r:ℝ))*(((19/96:ℝ)*(1+K/Real.log 2))*((r:ℝ)+1)/a) :=
      mul_le_mul_of_nonneg_left hmass (div_nonneg ha.le hr0.le)
    _ = ((19/96:ℝ)*(1+K/Real.log 2))*(((r:ℝ)+1)/(r:ℝ)) := by
      field_simp [ha.ne',hr0.ne']
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ hC
      apply (div_le_iff₀ hr0).mpr
      linarith

/-- True quadratic t5 moment of ONE occupied original shell bin. No
arithmetic pointwise estimate or prime mean is a hypothesis. -/
theorem exists_uniform_original_shell_quadratic_bin_bound :
    ∃ K : ℝ, 1<K ∧
      ∀ (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ), 0<a → a≤(19/96:ℝ) →
      ∀ (J5 : Finset (Label5 m)) (N cap : ℕ), 1<N → Even N →
      (N:ℝ)^(19/96:ℝ)≤(cap:ℝ) → ∀ (j : Label5 m),
      j ∈ selectedFifthCells e chi m omega J5 → ∀ (r : ℕ), 1≤r →
      2≤(N:ℝ)^(a/((r:ℝ)+1)) →
      quadraticMoment e chi m omega delta a N cap j r ≤
        (actualPrimeReciprocalMass N omega (19/96:ℝ))^3 *
          (2*((19/96:ℝ)*(1+K/Real.log 2))) *
          (2*a/(r:ℝ)^2+6*K/Real.log (N:ℝ)) := by
  obtain ⟨K,hK,hinterval⟩ := exists_uniform_reciprocal_interval_bound
  refine ⟨K,hK,?_⟩
  intro e chi m omega delta a ha haRho J5 N cap hN hEven hcap j hj r hr hlow
  let M := actualPrimeReciprocalMass N omega (19/96:ℝ)
  let V := actualPrimeReciprocalMass N (a/((r:ℝ)+1)) (19/96:ℝ)
  let W := actualPrimeReciprocalMass N (a/((r:ℝ)+1))
    (a/(r:ℝ)+a/((r:ℝ)*((r:ℝ)+1)))
  have hmass0 (lo hi : ℝ) : 0≤actualPrimeReciprocalMass N lo hi := by
    unfold actualPrimeReciprocalMass
    apply Finset.sum_nonneg
    intro p hp
    have hp1 : (1:ℝ)<p := by
      exact_mod_cast (mem_roughPrimeFinset.mp hp).2.1.one_lt
    positivity
  have hM : 0≤M := hmass0 _ _
  have hV : 0≤V := hmass0 _ _
  have hW : 0≤W := hmass0 _ _
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hq : 0≤a/(r:ℝ) := div_nonneg ha.le hr0.le
  have hsub := shellBin_subset_prime_box e chi m omega delta a ha
    J5 N cap hN hcap j hj r
  have hbox : quadraticMoment e chi m omega delta a N cap j r ≤
      (a/(r:ℝ))^2 * actualPrimeBoxMass N (binLo omega a r) (binHi a r) := by
    unfold quadraticMoment
    calc
      _ ≤ ∑ p ∈ shellBin e chi m omega delta a N cap j r,
          (∏ i,1/((p i:ℝ)-1))*(a/(r:ℝ))^2 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpS,how⟩ := Finset.mem_filter.mp hp
        obtain ⟨hcar,_hd,hta,ht⟩ := Finset.mem_filter.mp hpS
        have hpr := (mem_actualPrimeBoxTuples_iff.mp (hsub hp) 4).1
        have hp1 : (1:ℝ)<p 4 := by exact_mod_cast hpr.one_lt
        have htpos : 0<actualPrimeTupleLog N p 4 :=
          div_pos (Real.log_pos hp1) (Real.log_pos (by exact_mod_cast hN))
        have hb := (owner_bounds a _ htpos hta r how).2.2
        have hsq : (actualPrimeTupleLog N p 4)^2 ≤ (a/(r:ℝ))^2 :=
          pow_le_pow_left₀ htpos.le hb 2
        exact mul_le_mul_of_nonneg_left hsq (actualPrimeBoxWeight_nonneg (hsub hp))
      _ ≤ ∑ p ∈ actualPrimeBoxTuples N (binLo omega a r) (binHi a r),
          (∏ i,1/((p i:ℝ)-1))*(a/(r:ℝ))^2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        exact mul_nonneg (actualPrimeBoxWeight_nonneg hp) (sq_nonneg _)
      _ = _ := by
        unfold actualPrimeBoxMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
  have hfactor : actualPrimeBoxMass N (binLo omega a r) (binHi a r) = M^3*V*W := by
    rw [actualPrimeBoxMass_eq_prod]
    simp [Fin.prod_univ_five,binLo,binHi,M,V,W] <;> ring_nf <;> simp
  rw [hfactor] at hbox
  have hpen := penultimate_mass_le_linear_index K (by linarith) hinterval
    N hN hEven a ha haRho r hr hlow
  have hlast := weighted_last_prime_interval_le_terms K (by linarith) hinterval
    N hN hEven a ha r hr hlow
  calc
    _ ≤ M^3*((a/(r:ℝ))*V)*((a/(r:ℝ))*W) := by convert hbox using 1 <;> ring
    _ ≤ M^3*(2*((19/96:ℝ)*(1+K/Real.log 2)))*((a/(r:ℝ))*W) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpen (pow_nonneg hM 3)) (mul_nonneg hq hW)
    _ ≤ _ := mul_le_mul_of_nonneg_left hlast (by positivity)

#print axioms owner_bounds
#print axioms shellBin_subset_prime_box
#print axioms penultimate_mass_le_linear_index
#print axioms exists_uniform_original_shell_quadratic_bin_bound
end P1OriginalFifthMiddleShellBinMoment
#print axioms MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound
#print axioms roughPrime_eulerProduct_le_inverseProduct
#print axioms actualPrimeBoxMass_eq_prod
#print axioms P1OriginalFourthMovingPrimeIntervalBound.exists_uniform_reciprocal_interval_bound
#print axioms P1OriginalFourthMovingPrimeIntervalBound.actualPrimeReciprocalMass_le_moving_ratio
#print axioms P1OriginalFourthMovingPrimeIntervalBound.weighted_last_prime_interval_le_terms
namespace P1OriginalFifthMiddleShellFiniteBudget
open Finset P1OriginalCoarseFifthContinuation P1OriginalFifthMiddleShellBinMoment
def occupied (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (N cap : ℕ) (j : Label5 m) : Finset ℕ :=
  (shellCell e chi m omega delta a N cap j).image (owner a N)

def shellMoment (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (N cap : ℕ) (j : Label5 m) : ℝ :=
  ∑ p ∈ shellCell e chi m omega delta a N cap j,
    (∏ i,1/((p i:ℝ)-1))*(actualPrimeTupleLog N p 4)^2

/-- Every original tuple has exactly one natural reciprocal owner. -/
theorem shellMoment_eq_occupied_bin_sum
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (N cap : ℕ) (j : Label5 m) :
    shellMoment e chi m omega delta a N cap j =
      ∑ r ∈ occupied e chi m omega delta a N cap j,
        quadraticMoment e chi m omega delta a N cap j r := by
  let S := shellCell e chi m omega delta a N cap j
  let R := occupied e chi m omega delta a N cap j
  have hcover : S = R.biUnion (fun r => S.filter (fun p => owner a N p=r)) := by
    ext p
    constructor
    · intro hp
      exact mem_biUnion.mpr ⟨owner a N p,mem_image.mpr ⟨p,hp,rfl⟩,
        mem_filter.mpr ⟨hp,rfl⟩⟩
    · intro hp
      obtain ⟨r,_,hp⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hp).1
  unfold shellMoment quadraticMoment shellBin
  change (∑ p ∈ S,_) = ∑ r ∈ R,∑ p ∈ S.filter (fun p => owner a N p=r),_
  calc
    _ = ∑ p ∈ R.biUnion (fun r => S.filter (fun p => owner a N p=r)),
        (∏ i,1/((p i:ℝ)-1))*(actualPrimeTupleLog N p 4)^2 :=
      congrArg (fun T : Finset Tuple => ∑ p∈T,
        (∏ i,1/((p i:ℝ)-1))*(actualPrimeTupleLog N p 4)^2) hcover
    _ = _ := by
      apply Finset.sum_biUnion
      intro r _ s _ hrs
      change Disjoint (S.filter (fun p => owner a N p = r)) (S.filter (fun p => owner a N p = s))
      rw [Finset.disjoint_left]
      intro p hpr hps
      exact hrs ((mem_filter.mp hpr).2.symm.trans (mem_filter.mp hps).2)

/-- The actual finite owner set has a target-independent upper bound
a/delta; delta is not required to be fixed across targets. -/
theorem occupied_bounds
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (hd : 0<delta) (ha : 0<a) (J5 : Finset (Label5 m))
    (N cap : ℕ) (hN : 1<N) (hcap : (N:ℝ)^(19/96:ℝ)≤(cap:ℝ))
    (j : Label5 m) (hj : j∈selectedFifthCells e chi m omega J5)
    (r : ℕ) (hr : r∈occupied e chi m omega delta a N cap j) :
    1≤r ∧ (r:ℝ)≤a/delta := by
  obtain ⟨p,hpS,how⟩ := mem_image.mp hr
  have hpbin : p∈shellBin e chi m omega delta a N cap j r :=
    mem_filter.mpr ⟨hpS,how⟩
  have hpbox := shellBin_subset_prime_box e chi m omega delta a ha
    J5 N cap hN hcap j hj r hpbin
  obtain ⟨_,hdelta,hta,_⟩ := mem_filter.mp hpS
  have ht : 0<actualPrimeTupleLog N p 4 := hd.trans_le hdelta
  have hcuts := owner_bounds a _ ht hta r how
  have hfloor : (r:ℝ)≤a/actualPrimeTupleLog N p 4 := by
    rw [← how]
    exact Nat.floor_le (div_nonneg ha.le ht.le)
  exact ⟨hcuts.1,hfloor.trans
    (div_le_div_of_nonneg_left ha.le hd hdelta)⟩

/-- One explicit scale inequality supplies every occupied physical lower
endpoint, including when the shell cutoff is chosen as a function of N. -/
theorem occupied_lower_endpoint
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (hd : 0<delta) (ha : 0<a) (J5 : Finset (Label5 m))
    (N cap : ℕ) (hN : 1<N) (hcap : (N:ℝ)^(19/96:ℝ)≤(cap:ℝ))
    (j : Label5 m) (hj : j∈selectedFifthCells e chi m omega J5)
    (hscale : 2≤(N:ℝ)^(a/(a/delta+1)))
    (r : ℕ) (hr : r∈occupied e chi m omega delta a N cap j) :
    2≤(N:ℝ)^(a/((r:ℝ)+1)) := by
  have hb := occupied_bounds e chi m omega delta a hd ha J5 N cap hN hcap j hj r hr
  have hrp : (0:ℝ)<(r:ℝ)+1 := by positivity
  have he : a/(a/delta+1)≤a/((r:ℝ)+1) :=
    div_le_div_of_nonneg_left ha.le hrp (by linarith [hb.2])
  exact hscale.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1≤N by omega)) he)

private theorem reciprocal_square_sum_le_two (B : ℕ) :
    (∑ r ∈ Icc 1 B,((r:ℝ)⁻¹)^2)≤2 := by
  by_cases hB : 1≤B
  · calc
      _ ≤ ∑ r ∈ Icc 1 B,2*((r:ℝ)⁻¹-((r:ℝ)+1)⁻¹) := by
        apply sum_le_sum
        intro r hr
        have hr1 : (1:ℝ)≤r := by exact_mod_cast (mem_Icc.mp hr).1
        have hr0 : (0:ℝ)<r := by linarith
        have hrp : (0:ℝ)<(r:ℝ)+1 := by linarith
        calc
          _ = 1/(r:ℝ)^2 := by simp only [one_div,inv_pow]
          _ ≤ 2/((r:ℝ)*((r:ℝ)+1)) := by
            apply (div_le_div_iff₀ (sq_pos_of_pos hr0) (mul_pos hr0 hrp)).mpr
            nlinarith
          _ = _ := by field_simp; ring
      _ = 2*((1:ℝ)⁻¹-((B:ℝ)+1)⁻¹) := by
        rw [← mul_sum]
        congr 1
        have ht := sum_Icc_sub hB (fun r : ℕ => (r:ℝ)⁻¹)
        simp only [Nat.cast_add,Nat.cast_one] at ht
        have hneg : (∑ r∈Icc 1 B,(((r:ℝ)+1)⁻¹-(r:ℝ)⁻¹)) =
            -(∑ r∈Icc 1 B,((r:ℝ)⁻¹-((r:ℝ)+1)⁻¹)) := by
          rw [← sum_neg_distrib]
          apply sum_congr rfl
          intro r _
          ring
        linarith
      _ ≤ 2 := by
        have hb0 : 0≤((B:ℝ)+1)⁻¹ := inv_nonneg.mpr (by positivity)
        nlinarith
  · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hB),sum_empty]
    norm_num

/-- The finite moving-window arithmetic error is paid once per occupied
natural index. This bound makes its delta dependence explicit. -/
theorem finite_index_budget (R : Finset ℕ) (a delta K L : ℝ)
    (ha : 0≤a) (hd : 0<delta) (hK : 0≤K) (hL : 0<L)
    (hR : ∀ r∈R,1≤r ∧ (r:ℝ)≤a/delta) :
    (∑ r∈R,(2*a/(r:ℝ)^2+6*K/L)) ≤
      4*a+(a/delta+1)*(6*K/L) := by
  have hT : 0≤a/delta := div_nonneg ha hd.le
  have hsub : R⊆Icc 1 (Nat.floor (a/delta)) := by
    intro r hr
    exact mem_Icc.mpr ⟨(hR r hr).1,(Nat.le_floor_iff hT).mpr (hR r hr).2⟩
  have hsquares : (∑ r∈R,((r:ℝ)⁻¹)^2)≤2 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (reciprocal_square_sum_le_two _)
  have hcardN : R.card≤Nat.floor (a/delta)+1 := by
    have hs : R⊆range (Nat.floor (a/delta)+1) := by
      intro r hr
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hsub hr)).2)
    simpa only [card_range] using Finset.card_le_card hs
  have hcard : (R.card:ℝ)≤a/delta+1 := by
    have hh : (R.card:ℝ)≤(Nat.floor (a/delta):ℝ)+1 := by exact_mod_cast hcardN
    exact hh.trans (by linarith [Nat.floor_le hT])
  calc
    _ = 2*a*(∑ r∈R,((r:ℝ)⁻¹)^2)+(R.card:ℝ)*(6*K/L) := by
      simp only [div_eq_mul_inv,inv_pow,sum_add_distrib,← mul_sum,
        sum_const,nsmul_eq_mul] <;> ring
    _ ≤ 4*a+(a/delta+1)*(6*K/L) := by
      have hm := mul_le_mul_of_nonneg_left hsquares (by positivity : 0≤2*a)
      have he := mul_le_mul_of_nonneg_right hcard (by positivity : 0≤6*K/L)
      nlinarith

/-- An unconditional quantitative actual-carrier shell moment. K is
selected before every moving cutoff and target; only physical scale and
geometry conditions occur in the inputs. -/
theorem exists_uniform_original_middle_shell_moment_bound :
    ∃ K : ℝ,1<K ∧
      ∀ (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ),
      0<delta → 0<a → a≤(19/96:ℝ) →
      ∀ (J5 : Finset (Label5 m)) (N cap : ℕ),1<N → Even N →
      (N:ℝ)^(19/96:ℝ)≤(cap:ℝ) → ∀ (j : Label5 m),
      j∈selectedFifthCells e chi m omega J5 →
      2≤(N:ℝ)^(a/(a/delta+1)) →
      shellMoment e chi m omega delta a N cap j ≤
        (actualPrimeReciprocalMass N omega (19/96:ℝ))^3 *
          (2*((19/96:ℝ)*(1+K/Real.log 2))) *
          (4*a+(a/delta+1)*(6*K/Real.log (N:ℝ))) := by
  obtain ⟨K,hK,hbin⟩ := exists_uniform_original_shell_quadratic_bin_bound
  refine ⟨K,hK,?_⟩
  intro e chi m omega delta a hd ha haRho J5 N cap hN hEven hcap j hj hscale
  let R := occupied e chi m omega delta a N cap j
  let C := (actualPrimeReciprocalMass N omega (19/96:ℝ))^3 *
    (2*((19/96:ℝ)*(1+K/Real.log 2)))
  have hM : 0≤actualPrimeReciprocalMass N omega (19/96:ℝ) := by
    unfold actualPrimeReciprocalMass
    apply Finset.sum_nonneg
    intro p hp
    have hp1 : (1:ℝ)<p := by exact_mod_cast (mem_roughPrimeFinset.mp hp).2.1.one_lt
    positivity
  have hC : 0≤C := by
    have hlog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have hK0 : 0≤K := by linarith
    dsimp [C]
    positivity
  have hlogN : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hbounds : ∀ r∈R,1≤r ∧ (r:ℝ)≤a/delta :=
    occupied_bounds e chi m omega delta a hd ha J5 N cap hN hcap j hj
  rw [shellMoment_eq_occupied_bin_sum]
  calc
    _ ≤ ∑ r∈R,C*(2*a/(r:ℝ)^2+6*K/Real.log (N:ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      exact hbin e chi m omega delta a ha haRho J5 N cap hN hEven hcap j hj r
        (hbounds r hr).1
        (occupied_lower_endpoint e chi m omega delta a hd ha J5
          N cap hN hcap j hj hscale r hr)
    _ = C*(∑ r∈R,(2*a/(r:ℝ)^2+6*K/Real.log (N:ℝ))) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (finite_index_budget R a delta K (Real.log (N:ℝ)) ha.le hd (by linarith)
        hlogN hbounds) hC

#print axioms shellMoment_eq_occupied_bin_sum
#print axioms occupied_bounds
#print axioms occupied_lower_endpoint
#print axioms reciprocal_square_sum_le_two
#print axioms finite_index_budget
#print axioms exists_uniform_original_middle_shell_moment_bound
end P1OriginalFifthMiddleShellFiniteBudget
end
end ImbalancedChen

namespace ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit
noncomputable section
open Filter Topology
open P1OriginalFifthMovingScaleLimit
private theorem log_nat_atTop :
    Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem loglog_nat_atTop :
    Tendsto (fun N : ℕ => Real.log (Real.log (N:ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp log_nat_atTop

/-- The number of occupied reciprocal bins divided by log N tends to
zero at the actual moving cutoff, for each fixed positive upper cutoff. -/
theorem moving_index_error_tendsto_zero (omega a : ℝ) (homega : 0<omega) :
    Tendsto (fun N : ℕ => (a/movingCutoff omega N+1)/Real.log (N:ℝ))
      atTop (𝓝 0) := by
  have hlogratio : Tendsto (fun N : ℕ =>
      Real.log (Real.log (N:ℝ))/Real.log (N:ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp log_nat_atTop
  have hh := (hlogratio.const_mul (16*a/omega)).add (log_nat_atTop.const_div_atTop 1)
  simp only [mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ),
    loglog_nat_atTop.eventually (eventually_ge_atTop 1)] with N hN hll
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hll0 : Real.log (Real.log (N:ℝ))≠0 := by linarith
  unfold movingCutoff
  field_simp [homega.ne',hlog.ne',hll0]
  <;> ring

/-- The exact weakest common physical endpoint used by the finite shell
budget is eventually at least two. -/
theorem eventually_moving_shell_endpoint (omega a : ℝ)
    (homega : 0<omega) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,
      2≤(N:ℝ)^(a/(a/movingCutoff omega N+1)) := by
  have hlog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have herr := (moving_index_error_tendsto_zero omega a homega).eventually
    (gt_mem_nhds (div_pos ha hlog2))
  filter_upwards [herr,eventually_moving_scale_budgets omega homega] with N he hb
  have hN : 1<N := by have := hb.1; omega
  have hlogN : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hd : 0 < movingCutoff omega N := hb.2.1
  have hden : 0<a/movingCutoff omega N+1 := by positivity
  have hmul : Real.log 2*(a/movingCutoff omega N+1) ≤ a*Real.log (N:ℝ) := by
    have hh := (div_le_div_iff₀ hlogN hlog2).mp he.le
    nlinarith
  have hexp : Real.log 2≤(a/(a/movingCutoff omega N+1))*Real.log (N:ℝ) := by
    calc
      Real.log 2 ≤ (a*Real.log (N:ℝ))/(a/movingCutoff omega N+1) :=
        (le_div_iff₀ hden).mpr hmul
      _ = _ := by ring
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  calc
    (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp ((a/(a/movingCutoff omega N+1))*Real.log (N:ℝ)) :=
      Real.exp_le_exp.mpr hexp
    _ = _ := by rw [Real.rpow_def_of_pos hn]; congr 1; ring

def scalarShellBudget (K omega a : ℝ) (N : ℕ) : ℝ :=
  4*a+(a/movingCutoff omega N+1)*(6*K/Real.log (N:ℝ))

/-- The complete finite-shell scalar budget has limit 4a. -/
theorem scalarShellBudget_tendsto (K omega a : ℝ) (homega : 0<omega) :
    Tendsto (scalarShellBudget K omega a) atTop (𝓝 (4*a)) := by
  have hh := (moving_index_error_tendsto_zero omega a homega).mul_const (6*K)
  have hh' : Tendsto (fun N : ℕ =>
      (a/movingCutoff omega N+1)*(6*K/Real.log (N:ℝ))) atTop (𝓝 0) := by
    have heq : (fun N : ℕ => (a/movingCutoff omega N+1)*(6*K/Real.log (N:ℝ))) =
        (fun N : ℕ => ((a/movingCutoff omega N+1)/Real.log (N:ℝ))*(6*K)) := by
      funext N
      ring
    rw [heq]
    simpa only [zero_mul] using hh
  change Tendsto (fun N : ℕ => 4*a+(a/movingCutoff omega N+1)*(6*K/Real.log (N:ℝ))) atTop (𝓝 (4*a))
  simpa only [add_zero] using hh'.const_add (4*a)

theorem eventually_scalarShellBudget_le_five_a (K omega a : ℝ)
    (homega : 0<omega) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, scalarShellBudget K omega a N≤5*a := by
  have hh := (scalarShellBudget_tendsto K omega a homega).eventually
    (gt_mem_nhds (by linarith : 4*a<5*a))
  exact hh.mono (fun _ h => h.le)


#print axioms moving_index_error_tendsto_zero
#print axioms eventually_moving_shell_endpoint
#print axioms scalarShellBudget_tendsto
#print axioms eventually_scalarShellBudget_le_five_a
open P1OriginalCoarseFifthContinuation
open P1OriginalFifthMiddleShellFiniteBudget
open scoped Classical BigOperators
/-- An actual arithmetic O(a) bound for the moving middle shell. The
constant is independent of the policy, selected label, target and cap.
Only the THREE fixed-positive prefix masses use their legitimate Mertens
limit; both last coordinates were treated by moving-interval estimates. -/
theorem exists_original_moving_middle_shell_quadratic_Oa
    (omega : ℝ) (homega : 0<omega) (homegaRho : omega<(19/96:ℝ)) :
    ∃ D : ℝ,0≤D ∧
      ∀ (e : ℚ) (chi : ℝ) (m : ℕ) (a : ℝ),0<a → a≤(19/96:ℝ) →
      ∀ J5 : Finset (Label5 m),
      ∀ᶠ N : ℕ in evenTargets,∀ cap : ℕ,
      (N:ℝ)^(19/96:ℝ)≤(cap:ℝ) → ∀ (j : Label5 m),
      j∈selectedFifthCells e chi m omega J5 →
      shellMoment e chi m omega (movingCutoff omega N) a N cap j≤D*a := by
  obtain ⟨K,hK,hbound⟩ := exists_uniform_original_middle_shell_moment_bound
  let H : ℝ := Real.log ((19/96:ℝ)/omega)+1
  let C : ℝ := 2*((19/96:ℝ)*(1+K/Real.log 2))
  have hlog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hH : 0<H := by
    have hh : 0<Real.log ((19/96:ℝ)/omega) :=
      Real.log_pos ((one_lt_div homega).mpr homegaRho)
    dsimp [H]
    linarith
  have hC : 0≤C := by
    have hK0 : 0≤K := by linarith
    dsimp [C]
    positivity
  refine ⟨5*H^3*C,by positivity,?_⟩
  intro e chi m a ha haRho J5
  have hprefix : ∀ᶠ N : ℕ in atTop,
      actualPrimeReciprocalMass N omega (19/96:ℝ)≤H := by
    have hh := (tendsto_actualPrimeReciprocalMass homega homegaRho).eventually
      (gt_mem_nhds (by dsimp [H]; linarith : Real.log ((19/96:ℝ)/omega)<H))
    exact hh.mono (fun _ h => h.le)
  filter_upwards [hprefix.filter_mono inf_le_left,
    (eventually_moving_shell_endpoint omega a homega ha).filter_mono inf_le_left,
    (eventually_scalarShellBudget_le_five_a K omega a homega ha).filter_mono inf_le_left,
    (eventually_moving_scale_budgets omega homega).filter_mono inf_le_left,
    (show ∀ᶠ N : ℕ in evenTargets,0<N ∧ Even N from
      (Filter.eventually_mem_principal _).filter_mono inf_le_right)]
    with N hpref hscale hbudget hlegal heven cap hcap j hj
  have hN : 1<N := by have := hlegal.1; omega
  have hM : 0≤actualPrimeReciprocalMass N omega (19/96:ℝ) := by
    unfold actualPrimeReciprocalMass
    apply Finset.sum_nonneg
    intro p hp
    have hp1 : (1:ℝ)<p := by exact_mod_cast (mem_roughPrimeFinset.mp hp).2.1.one_lt
    positivity
  have hB : 0 ≤ scalarShellBudget K omega a N := by
    have hK0 : 0≤K := by linarith
    have hd : 0 < movingCutoff omega N := hlegal.2.1
    have hlogN : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
    unfold scalarShellBudget
    positivity
  have hm := hbound e chi m omega (movingCutoff omega N) a hlegal.2.1 ha haRho
    J5 N cap hN heven.2 hcap j hj hscale
  calc
    _ ≤ (actualPrimeReciprocalMass N omega (19/96:ℝ))^3*C*
        scalarShellBudget K omega a N := hm
    _ ≤ H^3*C*scalarShellBudget K omega a N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hpref 3) hC) hB
    _ ≤ H^3*C*(5*a) := mul_le_mul_of_nonneg_left hbudget (mul_nonneg (pow_nonneg hH.le 3) hC)
    _ = _ := by ring


#print axioms exists_original_moving_middle_shell_quadratic_Oa

end
end ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit

namespace ImbalancedChen
noncomputable section
open Filter Topology
open scoped Classical BigOperators
namespace P1OriginalFifthMovingScaleLimit
def harmonicFactor (N : ℕ) : ℝ :=
  2 * (1 + Real.log (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ)) : ℝ))

def normalizedMovingMajorant (N : ℕ) : ℝ :=
  |Real.log (N : ℝ) / singularSeries N| * (harmonicFactor N) ^ 5 *
    Real.exp (-movingBudget N)

/-- The physical ceiling has only a logarithmic loss. This is a finite
inequality, obtained from ceil(N^rho)<=N^2, not from prime asymptotics. -/
theorem harmonicFactor_bounds (N : ℕ) (hN : 2 ≤ N)
    (hlog : 1 ≤ Real.log (N : ℝ)) :
    0 ≤ harmonicFactor N ∧ harmonicFactor N ≤ 6 * Real.log (N : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (19 / 96 : ℝ) ≤ 1)
  have hceil1 : (1 : ℝ) ≤ (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ)) : ℝ) :=
    (Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 19 / 96)).trans (Nat.le_ceil _)
  have hceil : (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ)) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hc := (Nat.ceil_lt_add_one
      (Real.rpow_nonneg (Nat.cast_nonneg N) (19 / 96 : ℝ))).le
    have hNsq : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((N : ℝ) - 2)]
    exact hc.trans ((add_le_add hpow (le_refl (1 : ℝ))).trans hNsq)
  have hceilLog : Real.log (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ)) : ℝ) ≤
      2 * Real.log (N : ℝ) := by
    have hh := Real.log_le_log (lt_of_lt_of_le zero_lt_one hceil1) hceil
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  unfold harmonicFactor
  constructor
  · have hc0 := Real.log_nonneg hceil1
    positivity
  · linarith

/-- Exact suppression paid by the chosen moving source parameter. -/
theorem exp_neg_movingBudget (N : ℕ) (hlog : 0 < Real.log (N : ℝ)) :
    Real.exp (-movingBudget N) = 1 / (Real.log (N : ℝ)) ^ 8 := by
  rw [movingBudget, Real.exp_neg, one_div]
  change (Real.exp (((8 : ℕ) : ℝ) * Real.log (Real.log (N : ℝ))))⁻¹ = _
  rw [Real.exp_nat_mul, Real.exp_log hlog]

/-- The actual singular series is bounded below by twinPrimeConstant>0.
Together with five harmonic losses, exp(-8 loglogN) leaves log(N)^(-2). -/
theorem eventually_normalizedMovingMajorant_le :
    ∀ᶠ N : ℕ in atTop,
      normalizedMovingMajorant N ≤
        ((6 : ℝ) ^ 5 / twinPrimeConstant) / (Real.log (N : ℝ)) ^ 2 := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    tendsto_log_nat.eventually (eventually_ge_atTop 1)] with N hN hlog1
  have hlog : 0 < Real.log (N : ℝ) := by linarith
  obtain ⟨hH0, hH⟩ := harmonicFactor_bounds N hN hlog1
  have hscale : |Real.log (N : ℝ) / singularSeries N| ≤
      Real.log (N : ℝ) / twinPrimeConstant := by
    rw [abs_of_nonneg (div_nonneg hlog.le (singularSeries_pos N).le)]
    exact div_le_div_of_nonneg_left hlog.le twinPrimeConstant_pos
      (twinPrimeConstant_le_singularSeries N)
  unfold normalizedMovingMajorant
  calc
    _ ≤ (Real.log (N : ℝ) / twinPrimeConstant) *
        (6 * Real.log (N : ℝ)) ^ 5 * Real.exp (-movingBudget N) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hscale (pow_le_pow_left₀ hH0 hH 5)
        (pow_nonneg hH0 5) (div_nonneg hlog.le twinPrimeConstant_pos.le)
    _ = _ := by
      rw [exp_neg_movingBudget N hlog]
      field_simp [hlog.ne', twinPrimeConstant_pos.ne']
      <;> ring

/-- Unconditional decay of the actual normalization times the harmonic
prime-tuple ceiling and the complete moving exponential source factor. -/
theorem normalizedMovingMajorant_tendsto_zero :
    Tendsto normalizedMovingMajorant atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp tendsto_log_nat
  have hupper := hpow.const_div_atTop ((6 : ℝ) ^ 5 / twinPrimeConstant)
  apply squeeze_zero' ?_ eventually_normalizedMovingMajorant_le hupper
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    tendsto_log_nat.eventually (eventually_ge_atTop 1)] with N hN hlog
  have hH := (harmonicFactor_bounds N hN hlog).1
  unfold normalizedMovingMajorant
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hH 5)) (Real.exp_pos _).le


#print axioms harmonicFactor_bounds
#print axioms exp_neg_movingBudget
#print axioms eventually_normalizedMovingMajorant_le
#print axioms normalizedMovingMajorant_tendsto_zero
end P1OriginalFifthMovingScaleLimit
namespace P1OriginalFifthEnvelopeTerminalReduction
open P1OriginalCoarseFifthContinuation P1OriginalFifthWeightedSourceReduction
def terminalPrimeMass (e : ℚ) (chi : ℝ) (m : ℕ)
    (omega a : ℝ) (J5 : Finset (Label5 m))
    (N cap : ℕ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    ∑ p ∈ (sourceCarrier e chi m omega N cap).filter
        (fun p => actualPrimeTupleLog N p 4 < a),
      |∏ i, 1 / ((p i : ℝ) - 1)| *
        (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
          (1 : ℝ) else 0)


end P1OriginalFifthEnvelopeTerminalReduction
namespace P1OriginalFifthPositiveStratumMass
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth P1OriginalFifthWeightedSourceReduction
def stratumCellMass (e : ℚ) (chi : ℝ) (m : ℕ)
    (omega δ a : ℝ) (N cap : ℕ) (j : Label5 m) : ℝ :=
  ∑ p ∈ (sourceCarrier e chi m omega N cap).filter
      (fun p => δ ≤ actualPrimeTupleLog N p 4 ∧
        actualPrimeTupleLog N p 4 < a ∧
        actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j),
    ∏ i, 1 / ((p i : ℝ) - 1)

def stratumSelectedMass (e : ℚ) (chi : ℝ) (m : ℕ)
    (omega δ a : ℝ) (J5 : Finset (Label5 m))
    (N cap : ℕ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    stratumCellMass e chi m omega δ a N cap j

/-- Every selected original T3 tuple in a terminal stratum `t₄ ≥ δ`
lies in the complete five-dimensional target-linked prime box with *all*
coordinates at least `δ`.  The last-coordinate implication uses strict
ordering from the original historical joint-region dictionary. -/
theorem stratum_cell_subset_prime_box
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega δ a : ℝ)
    (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ))
    (j : Label5 m) :
    (sourceCarrier e chi m omega N cap).filter
      (fun p => δ ≤ actualPrimeTupleLog N p 4 ∧
        actualPrimeTupleLog N p 4 < a ∧
        actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) ⊆
      actualPrimeBoxTuples N (fun _ : Fin 5 => δ)
        (fun _ => (19 / 96 : ℝ)) := by
  intro p hp
  obtain ⟨hcarrier, hδ, _ha, ht⟩ := Finset.mem_filter.mp hp
  have hc : p ∈ candidates (e : ℝ) chi m omega N cap := by
    simpa only [sourceCarrier, candidates] using hcarrier
  have hg := (mem_candidates_iff_log_on_cell (e : ℝ) chi m omega
    N cap hN hcap p j ht).mp hc
  have hanti : StrictAnti (actualPrimeTupleLog N p) :=
    ((mem_jointRegion (e : ℝ) chi m omega j _).mp hg.2).2.1
  have hwhole : actualPrimeTupleLog N p ∈
      logPrimeBox (fun _ : Fin 5 => (0 : ℝ))
        (fun _ => (19 / 96 : ℝ)) :=
    logPrimeMeshCell_subset_box (by norm_num) m j ht
  have hbox : actualPrimeTupleLog N p ∈
      logPrimeBox (fun _ : Fin 5 => δ)
        (fun _ => (19 / 96 : ℝ)) := by
    apply mem_logPrimeBox.mpr
    intro i
    have hhi := (mem_logPrimeBox.mp hwhole i).2
    have hlo : δ ≤ actualPrimeTupleLog N p i := by
      fin_cases i
      · exact hδ.trans (hanti (by decide : (0 : Fin 5) < 4)).le
      · exact hδ.trans (hanti (by decide : (1 : Fin 5) < 4)).le
      · exact hδ.trans (hanti (by decide : (2 : Fin 5) < 4)).le
      · exact hδ.trans (hanti (by decide : (3 : Fin 5) < 4)).le
      · exact hδ
    exact ⟨hlo, hhi⟩
  exact (mem_actualPrimeBoxTuples_log_iff hN
    (fun _ : Fin 5 => δ) (fun _ => (19 / 96 : ℝ)) p).mpr
      ⟨fun i => ⟨(hg.1 i).1, (hg.1 i).2.1⟩, hbox⟩

/-- The fixed positive stratum is bounded by the genuine full-box
reciprocal-prime mass, without any prime-distribution assumption. -/
theorem stratumCellMass_le_primeBoxMass
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega δ a : ℝ)
    (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ))
    (j : Label5 m) :
    stratumCellMass e chi m omega δ a N cap j ≤
      actualPrimeBoxMass N (fun _ : Fin 5 => δ)
        (fun _ => (19 / 96 : ℝ)) := by
  unfold stratumCellMass actualPrimeBoxMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (stratum_cell_subset_prime_box e chi m omega δ a N cap hN hcap j)
  intro p hp _
  exact actualPrimeBoxWeight_nonneg hp

/-- A finite selected-cell estimate. Multiple selected labels are charged
separately, so no mesh-disjointness theorem is needed. -/
theorem stratumSelectedMass_le_card_mul_primeBoxMass
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega δ a : ℝ)
    (J5 : Finset (Label5 m))
    (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ)) :
    stratumSelectedMass e chi m omega δ a J5 N cap ≤
      ((selectedFifthCells e chi m omega J5).card : ℝ) *
        actualPrimeBoxMass N (fun _ : Fin 5 => δ)
          (fun _ => (19 / 96 : ℝ)) := by
  unfold stratumSelectedMass
  calc
    _ ≤ ∑ _j ∈ selectedFifthCells e chi m omega J5,
        actualPrimeBoxMass N (fun _ : Fin 5 => δ)
          (fun _ => (19 / 96 : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _hj
      exact stratumCellMass_le_primeBoxMass
        e chi m omega δ a N cap hN hcap j
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]


#print axioms stratumSelectedMass_le_card_mul_primeBoxMass
end P1OriginalFifthPositiveStratumMass
namespace P1OriginalFifthMovingHarmonicEnvelope
open P1OriginalCoarseFifthContinuation P1OriginalFifthWeightedSourceReduction P1OriginalFifthEnvelopeTerminalReduction P1OriginalFifthPositiveStratumMass HistoricalThirdCoarse.P1OriginalCoarseFifth
theorem roughPrimeFinset_mass_le_twice_one_add_log
    (N cap : ℕ) (w z : ℝ) :
    (∑ p ∈ roughPrimeFinset N cap w z, 1 / ((p : ℝ) - 1)) ≤
      2 * (1 + Real.log (cap : ℝ)) := by
  have hterm : ∀ p ∈ roughPrimeFinset N cap w z,
      1 / ((p : ℝ) - 1) ≤ 2 * (p : ℝ)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (mem_roughPrimeFinset.mp hp).2.1.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hp1 hp0).mpr
    linarith
  have hsubset : roughPrimeFinset N cap w z ⊆ Finset.Icc 1 cap := by
    intro p hp
    have hh := mem_roughPrimeFinset.mp hp
    exact Finset.mem_Icc.mpr ⟨hh.2.1.one_lt.le, hh.1.le⟩
  have hharm : (harmonic cap : ℝ) =
      ∑ p ∈ Finset.Icc 1 cap, (p : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ ≤ ∑ p ∈ roughPrimeFinset N cap w z, 2 * (p : ℝ)⁻¹ :=
      Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ Finset.Icc 1 cap, 2 * (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro p _hp _hnot
      positivity
    _ = 2 * (harmonic cap : ℝ) := by rw [hharm, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log cap) (by norm_num)

/-- This finite product estimate also includes k=0, where both products
are one. It is valid for moving a and b and retains the target exclusions. -/
theorem actualPrimeBoxMass_le_harmonic_product
    (N : ℕ) {k : ℕ} (a b : Fin k → ℝ) :
    actualPrimeBoxMass N a b ≤
      ∏ i, 2 * (1 + Real.log (Nat.ceil ((N : ℝ) ^ b i) : ℝ)) := by
  rw [actualPrimeBoxMass_eq_prod]
  apply Finset.prod_le_prod
  · intro i _hi
    unfold actualPrimeReciprocalMass
    apply Finset.sum_nonneg
    intro p hp
    have hp1 : (1 : ℝ) < p := by
      exact_mod_cast (mem_roughPrimeFinset.mp hp).2.1.one_lt
    exact one_div_nonneg.mpr (by linarith)
  · intro i _hi
    exact roughPrimeFinset_mass_le_twice_one_add_log N
      (Nat.ceil ((N : ℝ) ^ b i)) ((N : ℝ) ^ a i) ((N : ℝ) ^ b i)

/-- The original terminal mass is exactly its zero-lower-endpoint stratum.
The original candidate carrier and selected historical joint mesh remain
unchanged; only zero is inserted as an automatically satisfied inequality. -/
theorem terminalPrimeMass_eq_zero_stratum
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J5 : Finset (Label5 m)) (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ)) :
    terminalPrimeMass e chi m omega a J5 N cap =
      stratumSelectedMass e chi m omega 0 a J5 N cap := by
  unfold terminalPrimeMass stratumSelectedMass stratumCellMass
  apply Finset.sum_congr rfl
  intro j _hj
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hface : actualPrimeTupleLog N p 4 < a
  · by_cases ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j
    · have hwhole := logPrimeMeshCell_subset_box (by norm_num) m j ht
      have hzero : 0 ≤ actualPrimeTupleLog N p 4 :=
        (mem_logPrimeBox.mp hwhole 4).1
      have hbox := stratum_cell_subset_prime_box e chi m omega 0 a
        N cap hN hcap j (Finset.mem_filter.mpr ⟨hp, hzero, hface, ht⟩)
      have hw := actualPrimeBoxWeight_nonneg hbox
      simp only [hface, ht, hzero, and_self, if_true, mul_one,
        abs_of_nonneg hw]
    · simp [hface, ht]
  · simp [hface]

/-- A quantitative all-moving-window estimate on the literal original
rank-four first-exit fifth carrier. There is no positive lower exponent,
no threshold depending on a, and no asymptotic prime-box input. -/
theorem terminalPrimeMass_le_moving_harmonic_bound
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J5 : Finset (Label5 m)) (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ)) :
    terminalPrimeMass e chi m omega a J5 N cap ≤
      ((selectedFifthCells e chi m omega J5).card : ℝ) *
        (2 * (1 + Real.log (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ)) : ℝ))) ^ 5 := by
  rw [terminalPrimeMass_eq_zero_stratum e chi m omega a J5 N cap hN hcap]
  calc
    _ ≤ ((selectedFifthCells e chi m omega J5).card : ℝ) *
        actualPrimeBoxMass N (fun _ : Fin 5 => 0) (fun _ => (19 / 96 : ℝ)) :=
      stratumSelectedMass_le_card_mul_primeBoxMass
        e chi m omega 0 a J5 N cap hN hcap
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        actualPrimeBoxMass_le_harmonic_product N
          (fun _ : Fin 5 => (0 : ℝ)) (fun _ => (19 / 96 : ℝ))


#print axioms terminalPrimeMass_le_moving_harmonic_bound
end P1OriginalFifthMovingHarmonicEnvelope
end
end ImbalancedChen


namespace ImbalancedChen
noncomputable section
open Filter Topology
open scoped Classical BigOperators List
namespace P1OriginalCoarseFifthContinuation
open HistoricalThirdCoarse
def effectiveExponent5Q (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N : ℝ) (pre : List ℕ) : ℚ :=
  let inherited := P1OriginalCoarseContinuation.effectiveExponent4Q
    e chi m omega J4 cap4 N (rosserAncestor 4 pre)
  if pre.length = 5 then historicalPrefixLookup 0 (19 / 96) m
    (selectedFifthCells e chi m omega J5) cap5 inherited (primeHistoryLogCoordinates N 5 pre)
  else inherited

def effectiveExponent5 (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N : ℝ) (pre : List ℕ) : ℝ :=
  (effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 N pre : ℝ)

def level5 (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N : ℝ) (pre : List ℕ) : ℝ :=
  N ^ effectiveExponent5 e chi m omega J4 cap4 J5 cap5 N pre

theorem effectiveExponent5Q_on_selected_cell (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N : ℝ) (pre : List ℕ) (hlen : pre.length = 5)
    (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5)
    (ht : primeHistoryLogCoordinates N 5 pre ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 N pre = cap5 j := by
  have ht' : primeHistoryLogCoordinates N 5 pre ∈
      logPrimeMeshCell ((0 : ℚ) : ℝ) ((19 / 96 : ℚ) : ℝ) m j := by
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using ht
  unfold effectiveExponent5Q
  rw [if_pos hlen]
  exact historicalPrefixLookup_on_cell 0 (19 / 96) (by norm_num) m
    (selectedFifthCells e chi m omega J5) cap5 _ _ j hj ht'

theorem inherited_fourth_on_selected_fifth_cell
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (N : ℝ) (pre : List ℕ) (hN : 1 < N)
    (hlen : pre.length = 5) (hpos : ∀ p ∈ pre, 0 < p)
    (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5)
    (ht : primeHistoryLogCoordinates N 5 pre ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 N
        (rosserAncestor 4 pre) = old5 e chi m omega J4 cap4 j := by
  have hmem := (mem_selectedFifthCells e chi m omega J5 j).mp hj
  have hlen4 : (rosserAncestor 4 pre).length = 4 := by rw [rosserAncestor_length]; omega
  have hpos4 : ∀ p ∈ rosserAncestor 4 pre, 0 < p := by
    intro p hp
    exact hpos p (List.mem_of_mem_drop hp)
  have ht4 : primeHistoryLogCoordinates N 4 (rosserAncestor 4 pre) ∈
      logPrimeMeshCell 0 (19 / 96) m (historicalPrefixProject (by omega : 4 ≤ 5) j) := by
    rw [primeHistoryLogCoordinates_eq_historicalPrefixProject N (by omega : 4 ≤ 5) hlen]
    exact mem_logPrimeMeshCell_historicalPrefixProject (by omega : 4 ≤ 5) ht
  have hc : historicalPrefixProject (by omega : 3 ≤ 4)
      (historicalPrefixProject (by omega : 4 ≤ 5) j) ∈ cells (e : ℝ) chi m := by
    simpa only [historicalPrefixProject_comp] using hmem.2.1
  have hr : omega ≤ (qLogPrimeMeshLo 0 (19 / 96) m
      (historicalPrefixProject (by omega : 3 ≤ 4)
        (historicalPrefixProject (by omega : 4 ≤ 5) j)) 2 : ℝ) := by
    simpa only [historicalPrefixProject_comp] using hmem.2.2
  exact P1OriginalCoarseContinuation.effectiveExponent4Q_on_wholeActive_cell
    e chi m omega J4 cap4 N (rosserAncestor 4 pre) hN hlen4 hpos4
    (historicalPrefixProject (by omega : 4 ≤ 5) j) hc hr ht4


#print axioms inherited_fourth_on_selected_fifth_cell
#print axioms effectiveExponent5Q_on_selected_cell
end P1OriginalCoarseFifthContinuation
theorem primeHistoryLogCoordinates_eq_actualPrimeTupleLog
    (N k : ℕ) (history : List ℕ) :
    primeHistoryLogCoordinates (N : ℝ) k history =
      actualPrimeTupleLog N (primeHistoryTuple k history) := rfl

namespace P1OriginalCoarseFifthResidual
def tupleHistory (p : Fin 5 → ℕ) : List ℕ := (List.ofFn p).reverse

theorem primeHistoryTuple_tupleHistory (p : Fin 5 → ℕ) :
    primeHistoryTuple 5 (tupleHistory p) = p := by
  apply List.ofFn_injective
  rw [primeHistoryTuple_ofFn (show (tupleHistory p).length = 5 by simp [tupleHistory])]
  simp only [tupleHistory, List.reverse_reverse]

theorem tupleHistory_log (N : ℕ) (p : Fin 5 → ℕ) :
    primeHistoryLogCoordinates (N : ℝ) 5 (tupleHistory p) = actualPrimeTupleLog N p := by
  rw [primeHistoryLogCoordinates_eq_actualPrimeTupleLog, primeHistoryTuple_tupleHistory]

theorem tupleHistory_pos (p : Fin 5 → ℕ) (hp : ∀ i, 0 < p i) :
    ∀ q ∈ tupleHistory p, 0 < q := by
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hq)
  exact hp i


end P1OriginalCoarseFifthResidual
namespace P1OriginalSmallCutoffActualLowerTail
def history5 (p : Fin 5 → ℕ) : List ℕ := (List.ofFn p).reverse

def residualLevel (N : ℕ) (lambda : ℝ) (p : Fin 5 → ℕ) : ℝ :=
  (N : ℝ) ^ lambda / (∏ i, p i : ℕ)

def oldExponent (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (P1OriginalCoarseFifthContinuation.Label4 m))
    (cap4 : P1OriginalCoarseFifthContinuation.Label4 m → ℚ)
    (N : ℕ) (p : Fin 5 → ℕ) : ℝ :=
  (P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 (N : ℝ)
    (rosserAncestor 4 (history5 p)) : ℝ)

def newExponent (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (P1OriginalCoarseFifthContinuation.Label4 m))
    (cap4 : P1OriginalCoarseFifthContinuation.Label4 m → ℚ)
    (J5 : Finset (P1OriginalCoarseFifthContinuation.Label5 m))
    (cap5 : P1OriginalCoarseFifthContinuation.Label5 m → ℚ)
    (N : ℕ) (p : Fin 5 → ℕ) : ℝ :=
  P1OriginalCoarseFifthContinuation.effectiveExponent5 e chi m omega J4 cap4 J5 cap5
    (N : ℝ) (history5 p)


end P1OriginalSmallCutoffActualLowerTail
namespace P1OriginalFifthMovingHarmonicEnvelope
open P1OriginalCoarseFifthContinuation P1OriginalFifthWeightedSourceReduction HistoricalThirdCoarse.P1OriginalCoarseFifth
theorem sourceBudget_of_log_cutoff_and_gap
    (N : ℕ) (hN : 1 < N) (p : Fin 5 → ℕ) (hpos : ∀ i, 0 < p i)
    (lambda c a T : ℝ) (hsmall : actualPrimeTupleLog N p 4 ≤ a)
    (hgap : c < lambda - ∑ i, actualPrimeTupleLog N p i)
    (hT : 2 ≤ T) (haT : a * T ≤ c)
    (hbudget : T ^ 13 ≤ c * Real.log (N : ℝ))
    (hlog : Real.exp 1 ≤ c * Real.log (N : ℝ)) :
    P1OriginalSmallCutoffActualLowerTail.sourceBudget (p 4 : ℝ)
      (P1OriginalSmallCutoffActualLowerTail.residualLevel N lambda p) T := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hlow := HistoricalThirdCoarse.P1OriginalSmallCoordinate.actual_quotient_gt_rpow_of_gap
    hN p hpos lambda c hgap
  have hcut : (p 4 : ℝ) ≤ (N : ℝ) ^ a := by
    rw [← actualPrimeTupleLog_rpow hN p hpos 4]
    exact Real.rpow_le_rpow_of_exponent_le hn.le hsmall
  have hpower : (p 4 : ℝ) ^ T ≤ (N : ℝ) ^ c := by
    calc
      _ ≤ ((N : ℝ) ^ a) ^ T :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcut (by linarith)
      _ = (N : ℝ) ^ (a * T) := (Real.rpow_mul hn0.le a T).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le haT
  have hlogR : c * Real.log (N : ℝ) ≤ Real.log (Nat.ceil
      (P1OriginalSmallCutoffActualLowerTail.residualLevel N lambda p) : ℝ) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hn0 c)
      (hlow.le.trans (Nat.le_ceil
        (P1OriginalSmallCutoffActualLowerTail.residualLevel N lambda p)))
    simpa only [Real.log_rpow hn0] using hh
  exact ⟨hT, hpower.trans hlow.le, hbudget.trans hlogR, hlog.trans hlogR⟩

/-- On the actual selected original joint cell the inherited third cube
constructs BOTH legal source budgets and BOTH strict own-cube gates.
Only the finite inherited-cap compatibility and four scalar inequalities
at N are inputs. There is no pointwise source-bound assumption. -/
theorem original_selected_legal_uniform_budget
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a T : ℝ)
    (homega : 0 < omega) (ha : a ≤ omega / 6)
    (hT : 2 ≤ T) (haT : a * T ≤ omega / 2)
    (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ))
    (hbudget : T ^ 13 ≤ (omega / 2) * Real.log (N : ℝ))
    (hlog : Real.exp 1 ≤ (omega / 2) * Real.log (N : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true)
    (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5)
    (h34 : HistoricalThirdCoarse.levelExponent (e : ℝ)
      (HistoricalThirdCoarse.box m (thirdOwner j)) ≤ (old5 e chi m omega J4 cap4 j : ℝ))
    (p : Fin 5 → ℕ) (hp : p ∈ sourceCarrier e chi m omega N cap)
    (ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j)
    (hsmall : actualPrimeTupleLog N p 4 < a) :
    (∀ i, 0 < p i) ∧ 1 < (p 4 : ℝ) ∧ (p 4 : ℝ) ≤ (cap : ℝ) ∧
      (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^
        P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p ∧
      (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^
        P1OriginalSmallCutoffActualLowerTail.newExponent e chi m omega J4 cap4 J5 cap5 N p ∧
      P1OriginalSmallCutoffActualLowerTail.sourceBudget (p 4 : ℝ)
        (P1OriginalSmallCutoffActualLowerTail.residualLevel N
          (P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p) p) T ∧
      P1OriginalSmallCutoffActualLowerTail.sourceBudget (p 4 : ℝ)
        (P1OriginalSmallCutoffActualLowerTail.residualLevel N
          (P1OriginalSmallCutoffActualLowerTail.newExponent e chi m omega J4 cap4 J5 cap5 N p) p) T := by
  have hc : p ∈ candidates (e : ℝ) chi m omega N cap := by
    simpa only [sourceCarrier, candidates] using hp
  have hd := (mem_candidates_iff_log_on_cell (e : ℝ) chi m omega N cap hN hcap p j ht).mp hc
  have hpos : ∀ i, 0 < p i := fun i => (hd.1 i).1.pos
  have hprepos := P1OriginalCoarseFifthResidual.tupleHistory_pos p hpos
  have hprelog : primeHistoryLogCoordinates (N : ℝ) 5
      (P1OriginalCoarseFifthResidual.tupleHistory p) ∈ logPrimeMeshCell 0 (19 / 96) m j := by
    simpa only [P1OriginalCoarseFifthResidual.tupleHistory_log] using ht
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hold : P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p =
      (old5 e chi m omega J4 cap4 j : ℝ) := by
    change (P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 (N : ℝ)
      (rosserAncestor 4 (P1OriginalCoarseFifthResidual.tupleHistory p)) : ℝ) = _
    rw [inherited_fourth_on_selected_fifth_cell e chi m omega J4 cap4 J5 (N : ℝ)
      (P1OriginalCoarseFifthResidual.tupleHistory p) hn
      (by simp [P1OriginalCoarseFifthResidual.tupleHistory]) hprepos j hj hprelog]
  have hnew : P1OriginalSmallCutoffActualLowerTail.newExponent e chi m omega J4 cap4 J5 cap5 N p =
      (cap5 j : ℝ) := by
    change (effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 (N : ℝ)
      (P1OriginalCoarseFifthResidual.tupleHistory p) : ℝ) = _
    rw [effectiveExponent5Q_on_selected_cell e chi m omega J4 cap4 J5 cap5 (N : ℝ)
      (P1OriginalCoarseFifthResidual.tupleHistory p)
      (by simp [P1OriginalCoarseFifthResidual.tupleHistory]) j hj hprelog]
  have hg := (mem_jointRegion (e : ℝ) chi m omega j _).mp hd.2
  have hactive := P1OriginalHistoricalFifthOwnCubeAffineGates.selected_cell_rough
    e chi m omega J5 j hj ht
  have hcurrent := P1OriginalHistoricalFifthOwnCubeAffineGates.selected_currentExponent
    e chi m omega J5 j hj ht
  have hcube : actualPrimeTupleLog N p 0 + actualPrimeTupleLog N p 1 +
      3 * actualPrimeTupleLog N p 2 < HistoricalThirdCoarse.levelExponent (e : ℝ)
        (HistoricalThirdCoarse.box m (thirdOwner j)) := by
    simpa only [hcurrent] using hg.2.2.2.2
  have hlevel : (old5 e chi m omega J4 cap4 j : ℝ) ≤ cap5 j := by
    exact_mod_cast h45Check_sound e chi m omega J4 cap4 J5 cap5 h45 j hj
  have hgo := (HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap
    omega _ (old5 e chi m omega J4 cap4 j : ℝ) (actualPrimeTupleLog N p)
    hactive hcube (hg.2.1 (by decide : (2 : Fin 5) < 3)) h34).2
  have hgn := (HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap
    omega _ (cap5 j : ℝ) (actualPrimeTupleLog N p)
    hactive hcube (hg.2.1 (by decide : (2 : Fin 5) < 3)) (h34.trans hlevel)).2
  have hgapOld : omega / 2 <
      P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p -
        ∑ i, actualPrimeTupleLog N p i := by rw [hold]; linarith
  have hgapNew : omega / 2 <
      P1OriginalSmallCutoffActualLowerTail.newExponent e chi m omega J4 cap4 J5 cap5 N p -
        ∑ i, actualPrimeTupleLog N p i := by rw [hnew]; linarith
  refine ⟨hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (hd.1 4).1.one_lt
  · exact (hd.1 4).2.2.2.le.trans hcap
  · apply (actualPrimeTupleOwnCube_iff hN p hpos _).mpr
    unfold primeTupleOwnCubeForm
    change (∑ i, actualPrimeTupleLog N p i) + 2 * actualPrimeTupleLog N p 4 < _
    linarith
  · apply (actualPrimeTupleOwnCube_iff hN p hpos _).mpr
    unfold primeTupleOwnCubeForm
    change (∑ i, actualPrimeTupleLog N p i) + 2 * actualPrimeTupleLog N p 4 < _
    linarith
  · exact sourceBudget_of_log_cutoff_and_gap N hN p hpos _ (omega / 2) a T
      hsmall.le hgapOld hT haT hbudget hlog
  · exact sourceBudget_of_log_cutoff_and_gap N hN p hpos _ (omega / 2) a T
      hsmall.le hgapNew hT haT hbudget hlog


#print axioms sourceBudget_of_log_cutoff_and_gap
#print axioms original_selected_legal_uniform_budget
end P1OriginalFifthMovingHarmonicEnvelope
end
end ImbalancedChen

namespace ImbalancedChen
noncomputable section
open Filter Topology
open scoped Classical BigOperators List
theorem actualPrimeTupleOwnCubeMinus_primeHistoryTuple
    (N cap : ℕ) (lambda : ℝ) {k : ℕ} {history : List ℕ}
    (hlen : history.length = k + 1) :
    actualPrimeTupleOwnCubeMinus N cap lambda (primeHistoryTuple (k + 1) history) =
      actualOwnCubeGatedMinusDensity N cap (fun _ => (N : ℝ) ^ lambda) history *
        Real.log (N : ℝ) / singularSeries N := by
  simp only [actualPrimeTupleOwnCubeMinus, actualOwnCubeGatedMinusDensity,
    primeHistoryTuple_prod hlen, primeHistoryTuple_last hlen]
  split_ifs <;> ring


namespace P1OriginalCoarseFifthResidual
open P1OriginalCoarseFifthContinuation
theorem tupleHistory_primeHistoryTuple (history : List ℕ) (hlen : history.length = 5) :
    tupleHistory (primeHistoryTuple 5 history) = history := by
  unfold tupleHistory
  rw [primeHistoryTuple_ofFn hlen, List.reverse_reverse]

def coarseTupleOwnCubeDifference (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (p : Fin 5 → ℕ) : ℝ :=
  actualPrimeTupleOwnCubeMinus N cap
      (effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 (N : ℝ) (tupleHistory p) : ℝ) p -
    actualPrimeTupleOwnCubeMinus N cap
      (P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 (N : ℝ)
        (rosserAncestor 4 (tupleHistory p)) : ℝ) p

theorem newOwnCube_normalized_history (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (history : List ℕ) (hlen : history.length = 5) :
    actualOwnCubeGatedMinusDensity N cap
        (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) history *
        Real.log (N : ℝ) / singularSeries N =
      actualPrimeTupleOwnCubeMinus N cap
        (effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 (N : ℝ) history : ℝ)
        (primeHistoryTuple 5 history) := by
  rw [actualPrimeTupleOwnCubeMinus_primeHistoryTuple N cap _ (k := 4) hlen]
  simp only [actualOwnCubeGatedMinusDensity, level5, effectiveExponent5]
  rfl

theorem oldOwnCube_normalized_history (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (N cap : ℕ) (history : List ℕ) (hlen : history.length = 5) :
    actualOwnCubeGatedMinusDensity N cap
        (fun pre => P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ)
          (rosserAncestor 4 pre)) history * Real.log (N : ℝ) / singularSeries N =
      actualPrimeTupleOwnCubeMinus N cap
        (P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 (N : ℝ)
          (rosserAncestor 4 history) : ℝ) (primeHistoryTuple 5 history) := by
  rw [actualPrimeTupleOwnCubeMinus_primeHistoryTuple N cap _ (k := 4) hlen]
  simp only [actualOwnCubeGatedMinusDensity, P1OriginalCoarseContinuation.level4,
    P1OriginalCoarseContinuation.effectiveExponent4]
  rfl

theorem coarseTupleOwnCubeDifference_history (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (history : List ℕ) (hlen : history.length = 5) :
    coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap
        (primeHistoryTuple 5 history) =
      (actualOwnCubeGatedMinusDensity N cap
          (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) history -
        actualOwnCubeGatedMinusDensity N cap
          (fun pre => P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ)
            (rosserAncestor 4 pre)) history) * Real.log (N : ℝ) / singularSeries N := by
  unfold coarseTupleOwnCubeDifference
  rw [tupleHistory_primeHistoryTuple history hlen,
    ← newOwnCube_normalized_history e chi m omega J4 cap4 J5 cap5 N cap history hlen,
    ← oldOwnCube_normalized_history e chi m omega J4 cap4 N cap history hlen]
  ring

theorem coarseTupleOwnCubeDifference_on_cell (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1 < N) (p : Fin 5 → ℕ) (hp : ∀ i, 0 < p i)
    (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5)
    (ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap p =
      actualPrimeTupleOwnCubeMinus N cap (cap5 j : ℝ) p -
        actualPrimeTupleOwnCubeMinus N cap (old5 e chi m omega J4 cap4 j : ℝ) p := by
  have hlen : (tupleHistory p).length = 5 := by simp [tupleHistory]
  have ht' : primeHistoryLogCoordinates (N : ℝ) 5 (tupleHistory p) ∈
      logPrimeMeshCell 0 (19 / 96) m j := by simpa only [tupleHistory_log] using ht
  unfold coarseTupleOwnCubeDifference
  rw [effectiveExponent5Q_on_selected_cell e chi m omega J4 cap4 J5 cap5 (N : ℝ)
    (tupleHistory p) hlen j hj ht',
    inherited_fourth_on_selected_fifth_cell e chi m omega J4 cap4 J5 (N : ℝ)
      (tupleHistory p) (by exact_mod_cast hN) hlen (tupleHistory_pos p hp) j hj ht']

theorem candidateTuple_pos (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (N cap : ℕ) (z : ℝ) (p : Fin 5 → ℕ)
    (hp : p ∈ firstExitFrontierTuples 4
      (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
      (roughPrimeUniverse N cap 0 z)) : ∀ i, 0 < p i := by
  have hsub := (mem_firstExitFrontierTuples_iff 4 _ _ p).mp hp
  intro i
  exact (mem_roughPrimeUniverse_prime
    (hsub.1.subset (List.mem_ofFn.mpr ⟨i, rfl⟩))).pos


end P1OriginalCoarseFifthResidual
namespace P1OriginalFifthLimit
open P1OriginalCoarseFifthContinuation
def smallCellRemainder (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (N cap : ℕ) (j : Label5 m) : ℝ :=
  ∑ p ∈ (firstExitFrontierTuples 4
      (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
      (roughPrimeUniverse N cap 0 ((N : ℝ) ^ (19 / 96 : ℝ)))).filter
        (fun p => ∃ i, actualPrimeTupleLog N p i < a),
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
        actualPrimeTupleOwnCubeMinus N cap (cap5 j : ℝ) p -
          actualPrimeTupleOwnCubeMinus N cap (old5 e chi m omega J4 cap4 j : ℝ) p else 0)

def smallRemainder (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (N cap : ℕ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    smallCellRemainder e chi m omega a J4 cap4 J5 cap5 N cap j


end P1OriginalFifthLimit
namespace P1OriginalSmallCutoffActualLowerTail
theorem history5_prod (p : Fin 5 → ℕ) : (history5 p).prod = ∏ i, p i := by
  simp only [history5, List.prod_reverse, List.prod_ofFn]

theorem history5_head (p : Fin 5 → ℕ) : (history5 p).headD 0 = p 4 := by
  simp [history5, List.ofFn_succ]

def tupleGatedMinus (N cap : ℕ) (lambda : ℝ) (p : Fin 5 → ℕ) : ℝ :=
  actualOwnCubeGatedMinusDensity N cap (fun _ => (N : ℝ) ^ lambda) (history5 p)

theorem tupleGatedMinus_of_gate (N cap : ℕ) (lambda : ℝ) (p : Fin 5 → ℕ)
    (hgate : (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ lambda) :
    tupleGatedMinus N cap lambda p = actualSmallRosserMinusDensity N cap (p 4 : ℝ)
      (residualLevel N lambda p) := by
  simp only [tupleGatedMinus, actualOwnCubeGatedMinusDensity, history5_prod,
    history5_head, if_pos hgate, residualLevel]

theorem tuple_gated_sub_cancel (N cap : ℕ) (lambda4 lambda5 : ℝ) (p : Fin 5 → ℕ)
    (h4 : (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ lambda4)
    (h5 : (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ lambda5) :
    tupleGatedMinus N cap lambda5 p - tupleGatedMinus N cap lambda4 p =
      lowerDeficit N cap (p 4 : ℝ) (residualLevel N lambda4 p) -
        lowerDeficit N cap (p 4 : ℝ) (residualLevel N lambda5 p) := by
  rw [tupleGatedMinus_of_gate N cap lambda5 p h5,
    tupleGatedMinus_of_gate N cap lambda4 p h4, actualMinus_sub_eq_deficit_sub]

def originalDifference (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (P1OriginalCoarseFifthContinuation.Label4 m))
    (cap4 : P1OriginalCoarseFifthContinuation.Label4 m → ℚ)
    (J5 : Finset (P1OriginalCoarseFifthContinuation.Label5 m))
    (cap5 : P1OriginalCoarseFifthContinuation.Label5 m → ℚ)
    (N cap : ℕ) (p : Fin 5 → ℕ) : ℝ :=
  actualOwnCubeGatedMinusDensity N cap
      (P1OriginalCoarseFifthContinuation.level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) (history5 p) -
    actualOwnCubeGatedMinusDensity N cap
      (fun pre => P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ)
        (rosserAncestor 4 pre)) (history5 p)

theorem originalDifference_eq_tuple (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (P1OriginalCoarseFifthContinuation.Label4 m))
    (cap4 : P1OriginalCoarseFifthContinuation.Label4 m → ℚ)
    (J5 : Finset (P1OriginalCoarseFifthContinuation.Label5 m))
    (cap5 : P1OriginalCoarseFifthContinuation.Label5 m → ℚ)
    (N cap : ℕ) (p : Fin 5 → ℕ) :
    originalDifference e chi m omega J4 cap4 J5 cap5 N cap p =
      tupleGatedMinus N cap (newExponent e chi m omega J4 cap4 J5 cap5 N p) p -
        tupleGatedMinus N cap (oldExponent e chi m omega J4 cap4 N p) p := by rfl

theorem residualLevel_ge_cutoff_of_gate (N : ℕ) (lambda : ℝ) (p : Fin 5 → ℕ)
    (hpos : ∀ i, 0 < p i) (hy : 1 < (p 4 : ℝ))
    (hgate : (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ lambda) :
    (p 4 : ℝ) ≤ residualLevel N lambda p := by
  have hP : (0 : ℝ) < (∏ i, p i : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hpos i)
  have hsquare : (p 4 : ℝ) ≤ (p 4 : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hy.le (by linarith : 0 ≤ (p 4 : ℝ))
    simpa only [mul_one, pow_two] using hmul
  have hquot : (p 4 : ℝ) ^ 2 < residualLevel N lambda p := by
    apply (lt_div_iff₀ hP).mpr
    simpa only [mul_comm] using hgate
  exact hsquare.trans hquot.le

theorem exists_tuple_gated_exp_bound :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 2 ≤ K ∧
      ∀ N cap : ℕ, Even N → ∀ lambda4 lambda5 : ℝ, ∀ p : Fin 5 → ℕ,
        (∀ i, 0 < p i) → 1 < (p 4 : ℝ) → (p 4 : ℝ) ≤ (cap : ℝ) →
        (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ lambda4 →
        (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ lambda5 →
        ∀ told tnew : ℝ,
          sourceBudget (p 4 : ℝ) (residualLevel N lambda4 p) told →
          sourceBudget (p 4 : ℝ) (residualLevel N lambda5 p) tnew →
          |tupleGatedMinus N cap lambda5 p - tupleGatedMinus N cap lambda4 p| ≤
            actualSmallEulerProduct N cap (p 4 : ℝ) *
              (tailEnvelope A B K (residualLevel N lambda4 p) told +
                tailEnvelope A B K (residualLevel N lambda5 p) tnew) := by
  obtain ⟨A, B, K, hA, hB, hK, hpair⟩ := exists_actualMinus_pair_exp_bound
  refine ⟨A, B, K, hA, hB, hK, ?_⟩
  intro N cap hEven lambda4 lambda5 p hpos hy hcap hgate4 hgate5 told tnew hold hnew
  rw [tupleGatedMinus_of_gate N cap lambda5 p hgate5,
    tupleGatedMinus_of_gate N cap lambda4 p hgate4]
  exact hpair N cap hEven (p 4 : ℝ) (residualLevel N lambda4 p) (residualLevel N lambda5 p)
    told tnew hcap hy
    (residualLevel_ge_cutoff_of_gate N lambda4 p hpos hy hgate4)
    (residualLevel_ge_cutoff_of_gate N lambda5 p hpos hy hgate5)
    hold.1 hnew.1 hold.2.1 hnew.2.1 hold.2.2.1 hnew.2.2.1 hold.2.2.2 hnew.2.2.2

/-- The exponential arithmetic bound instantiated at the original actual Q4
and Q5 lookups. The preceding small-last theorem supplies both gate premises
from active-third geometry. The only remaining source restrictions are the
displayed moving auxiliary budgets, not a tail or mean estimate. -/
theorem exists_originalDifference_exp_bound :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 2 ≤ K ∧
      ∀ (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
        (J4 : Finset (P1OriginalCoarseFifthContinuation.Label4 m))
        (cap4 : P1OriginalCoarseFifthContinuation.Label4 m → ℚ)
        (J5 : Finset (P1OriginalCoarseFifthContinuation.Label5 m))
        (cap5 : P1OriginalCoarseFifthContinuation.Label5 m → ℚ)
        (N cap : ℕ) (p : Fin 5 → ℕ),
        Even N → (∀ i, 0 < p i) → 1 < (p 4 : ℝ) → (p 4 : ℝ) ≤ (cap : ℝ) →
        (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ oldExponent e chi m omega J4 cap4 N p →
        (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ newExponent e chi m omega J4 cap4 J5 cap5 N p →
        ∀ told tnew : ℝ,
          sourceBudget (p 4 : ℝ) (residualLevel N (oldExponent e chi m omega J4 cap4 N p) p) told →
          sourceBudget (p 4 : ℝ)
            (residualLevel N (newExponent e chi m omega J4 cap4 J5 cap5 N p) p) tnew →
          |originalDifference e chi m omega J4 cap4 J5 cap5 N cap p| ≤
            actualSmallEulerProduct N cap (p 4 : ℝ) *
              (tailEnvelope A B K (residualLevel N (oldExponent e chi m omega J4 cap4 N p) p) told +
                tailEnvelope A B K
                  (residualLevel N (newExponent e chi m omega J4 cap4 J5 cap5 N p) p) tnew) := by
  obtain ⟨A, B, K, hA, hB, hK, hbound⟩ := exists_tuple_gated_exp_bound
  refine ⟨A, B, K, hA, hB, hK, ?_⟩
  intro e chi m omega J4 cap4 J5 cap5 N cap p hEven hpos hy hcap hgate4 hgate5 told tnew ho hn
  rw [originalDifference_eq_tuple]
  exact hbound N cap hEven (oldExponent e chi m omega J4 cap4 N p)
    (newExponent e chi m omega J4 cap4 J5 cap5 N p) p hpos hy hcap hgate4 hgate5 told tnew ho hn


#print axioms exists_originalDifference_exp_bound
end P1OriginalSmallCutoffActualLowerTail
namespace P1OriginalFifthAllFacesAnalyticTail
theorem last_lt_of_any_coordinate_lt (t : Fin 5 → ℝ)
    (hanti : StrictAnti t) {a : ℝ}
    (hsmall : ∃ i, t i < a) : t 4 < a := by
  obtain ⟨i, hi⟩ := hsmall
  fin_cases i
  · exact (hanti (by decide : (0 : Fin 5) < 4)).trans hi
  · exact (hanti (by decide : (1 : Fin 5) < 4)).trans hi
  · exact (hanti (by decide : (2 : Fin 5) < 4)).trans hi
  · exact (hanti (by decide : (3 : Fin 5) < 4)).trans hi
  · exact hi


end P1OriginalFifthAllFacesAnalyticTail
namespace P1OriginalFifthWeightedSourceReduction
open P1OriginalCoarseFifthContinuation
theorem normalized_difference_eq_actual_source
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (p : Fin 5 → ℕ) :
    P1OriginalCoarseFifthResidual.coarseTupleOwnCubeDifference
      e chi m omega J4 cap4 J5 cap5 N cap p =
      P1OriginalSmallCutoffActualLowerTail.originalDifference
        e chi m omega J4 cap4 J5 cap5 N cap p *
        Real.log (N : ℝ) / singularSeries N := by
  have hlen : (P1OriginalCoarseFifthResidual.tupleHistory p).length = 5 := by
    simp [P1OriginalCoarseFifthResidual.tupleHistory]
  have h := P1OriginalCoarseFifthResidual.coarseTupleOwnCubeDifference_history
    e chi m omega J4 cap4 J5 cap5 N cap
    (P1OriginalCoarseFifthResidual.tupleHistory p) hlen
  rw [P1OriginalCoarseFifthResidual.primeHistoryTuple_tupleHistory] at h
  simpa only [P1OriginalSmallCutoffActualLowerTail.originalDifference,
    P1OriginalSmallCutoffActualLowerTail.history5,
    P1OriginalCoarseFifthResidual.tupleHistory] using h

/-- Literal original small remainder on the same complete rank-four carrier.
The two strict own-cube indicators have only been rewritten through proved
residual identities; neither has become a carrier filter. -/
theorem smallRemainder_eq_weighted_actual_source
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1 < N) :
    P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N cap =
      ∑ j ∈ selectedFifthCells e chi m omega J5,
        ∑ p ∈ (sourceCarrier e chi m omega N cap).filter
            (fun p => ∃ i, actualPrimeTupleLog N p i < a),
          (∏ i, 1 / ((p i : ℝ) - 1)) *
            (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
              P1OriginalSmallCutoffActualLowerTail.originalDifference
                e chi m omega J4 cap4 J5 cap5 N cap p *
                  Real.log (N : ℝ) / singularSeries N else 0) := by
  unfold P1OriginalFifthLimit.smallRemainder P1OriginalFifthLimit.smallCellRemainder
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro p hp
  by_cases ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j
  · rw [if_pos ht, if_pos ht]
    have hpos := P1OriginalCoarseFifthResidual.candidateTuple_pos
      e chi m omega N cap ((N : ℝ) ^ (19 / 96 : ℝ)) p
      (Finset.mem_filter.mp hp).1
    rw [← P1OriginalCoarseFifthResidual.coarseTupleOwnCubeDifference_on_cell
      e chi m omega J4 cap4 J5 cap5 N cap hN p hpos j hj ht,
      normalized_difference_eq_actual_source]
  · simp only [if_neg ht, mul_zero]

def sourceEnvelope (A B K : ℝ) (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (told tnew : (Fin 5 → ℕ) → ℝ) (p : Fin 5 → ℕ) : ℝ :=
  actualSmallEulerProduct N cap (p 4 : ℝ) *
    (P1OriginalSmallCutoffActualLowerTail.tailEnvelope A B K
      (P1OriginalSmallCutoffActualLowerTail.residualLevel N
        (P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p) p)
      (told p) +
     P1OriginalSmallCutoffActualLowerTail.tailEnvelope A B K
      (P1OriginalSmallCutoffActualLowerTail.residualLevel N
        (P1OriginalSmallCutoffActualLowerTail.newExponent
          e chi m omega J4 cap4 J5 cap5 N p) p) (tnew p))

def weightedEnvelopeSum (A B K : ℝ) (e : ℚ) (chi : ℝ) (m : ℕ)
    (omega a : ℝ) (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (told tnew : (Fin 5 → ℕ) → ℝ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    ∑ p ∈ (sourceCarrier e chi m omega N cap).filter
        (fun p => ∃ i, actualPrimeTupleLog N p i < a),
      |∏ i, 1 / ((p i : ℝ) - 1)| *
        (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
          sourceEnvelope A B K e chi m omega J4 cap4 J5 cap5
            N cap told tnew p else 0)


#print axioms smallRemainder_eq_weighted_actual_source
end P1OriginalFifthWeightedSourceReduction
namespace P1OriginalFifthEnvelopeTerminalReduction
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth P1OriginalFifthWeightedSourceReduction
def terminalEnvelopeSum (A B K : ℝ) (e : ℚ) (chi : ℝ) (m : ℕ)
    (omega a : ℝ) (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (told tnew : (Fin 5 → ℕ) → ℝ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    ∑ p ∈ (sourceCarrier e chi m omega N cap).filter
        (fun p => actualPrimeTupleLog N p 4 < a),
      |∏ i, 1 / ((p i : ℝ) - 1)| *
        (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
          sourceEnvelope A B K e chi m omega J4 cap4 J5 cap5
            N cap told tnew p else 0)

/-- Strict ordering on the actual fifth joint mesh collapses all five
boundary faces to the fifth face.  Off the mesh both summands vanish. -/
theorem weightedEnvelopeSum_eq_terminalEnvelopeSum
    (A B K : ℝ) (e : ℚ) (chi : ℝ) (m : ℕ)
    (omega a : ℝ) (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ))
    (told tnew : (Fin 5 → ℕ) → ℝ) :
    weightedEnvelopeSum A B K e chi m omega a J4 cap4 J5 cap5
      N cap told tnew =
      terminalEnvelopeSum A B K e chi m omega a J4 cap4 J5 cap5
        N cap told tnew := by
  unfold weightedEnvelopeSum terminalEnvelopeSum
  apply Finset.sum_congr rfl
  intro j _hj
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j
  · have hcarrier : p ∈ candidates (e : ℝ) chi m omega N cap := by
      simpa only [sourceCarrier, candidates] using hp
    have hg := (mem_candidates_iff_log_on_cell (e : ℝ) chi m omega
      N cap hN hcap p j ht).mp hcarrier
    have hanti : StrictAnti (actualPrimeTupleLog N p) :=
      ((mem_jointRegion (e : ℝ) chi m omega j _).mp hg.2).2.1
    have hface : (∃ i, actualPrimeTupleLog N p i < a) ↔
        actualPrimeTupleLog N p 4 < a := by
      constructor
      · exact P1OriginalFifthAllFacesAnalyticTail.last_lt_of_any_coordinate_lt
          (actualPrimeTupleLog N p) hanti
      · intro h; exact ⟨4, h⟩
    simp only [if_pos ht, hface]
  · simp only [if_neg ht, mul_zero, ite_self]

theorem terminalEnvelopeSum_le_pointwise_bound_mul_mass
    (A B K : ℝ) (e : ℚ) (chi : ℝ) (m : ℕ)
    (omega a M : ℝ) (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (told tnew : (Fin 5 → ℕ) → ℝ)
    (hM : ∀ j ∈ selectedFifthCells e chi m omega J5,
      ∀ p ∈ (sourceCarrier e chi m omega N cap).filter
        (fun p => actualPrimeTupleLog N p 4 < a),
      actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j →
      sourceEnvelope A B K e chi m omega J4 cap4 J5 cap5
        N cap told tnew p ≤ M) :
    terminalEnvelopeSum A B K e chi m omega a J4 cap4 J5 cap5
        N cap told tnew ≤
      M * terminalPrimeMass e chi m omega a J5 N cap := by
  unfold terminalEnvelopeSum terminalPrimeMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  by_cases ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j
  · simp only [if_pos ht, mul_one]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM j hj p hp ht) (abs_nonneg _)
  · simp only [if_neg ht, mul_zero, le_refl]


#print axioms weightedEnvelopeSum_eq_terminalEnvelopeSum
end P1OriginalFifthEnvelopeTerminalReduction
namespace P1OriginalFifthMovingHarmonicEnvelope
open P1OriginalCoarseFifthContinuation P1OriginalFifthWeightedSourceReduction P1OriginalFifthEnvelopeTerminalReduction P1OriginalFifthPositiveStratumMass HistoricalThirdCoarse.P1OriginalCoarseFifth
theorem actualSmallEulerProduct_le_one (N cap : ℕ) (y : ℝ) :
    actualSmallEulerProduct N cap y ≤ 1 := by
  unfold actualSmallEulerProduct
  apply Finset.prod_le_one
  · intro p hp
    have hprime := (mem_actualSmallPrimeFinset.mp hp).2.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    apply sub_nonneg.mpr
    apply (div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr
    linarith
  · intro p hp
    have hprime := (mem_actualSmallPrimeFinset.mp hp).2.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    exact sub_le_self _ (one_div_nonneg.mpr (by linarith))

/-- Pointwise arithmetic envelope domination from explicit auxiliary
parameters and residual logarithms, without an assumed density estimate. -/
theorem sourceEnvelope_le_uniform_exp
    (A B K : ℝ) (e : ℚ) (chi : ℝ) (m : ℕ) (omega T : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (told tnew : (Fin 5 → ℕ) → ℝ) (p : Fin 5 → ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ho : T ≤ told p) (hn : T ≤ tnew p)
    (hlogOld : 1 ≤ Real.log (Nat.ceil
      (P1OriginalSmallCutoffActualLowerTail.residualLevel N
        (P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p) p) : ℝ))
    (hlogNew : 1 ≤ Real.log (Nat.ceil
      (P1OriginalSmallCutoffActualLowerTail.residualLevel N
        (P1OriginalSmallCutoffActualLowerTail.newExponent
          e chi m omega J4 cap4 J5 cap5 N p) p) : ℝ)) :
    sourceEnvelope A B K e chi m omega J4 cap4 J5 cap5 N cap told tnew p ≤
      2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-T) := by
  unfold sourceEnvelope
  have hold := tailEnvelope_le_uniform_exp A B K _ (told p) T hA hB ho hlogOld
  have hnew := tailEnvelope_le_uniform_exp A B K _ (tnew p) T hA hB hn hlogNew
  have hsum0 : 0 ≤
      P1OriginalSmallCutoffActualLowerTail.tailEnvelope A B K
        (P1OriginalSmallCutoffActualLowerTail.residualLevel N
          (P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p) p)
        (told p) +
      P1OriginalSmallCutoffActualLowerTail.tailEnvelope A B K
        (P1OriginalSmallCutoffActualLowerTail.residualLevel N
          (P1OriginalSmallCutoffActualLowerTail.newExponent
            e chi m omega J4 cap4 J5 cap5 N p) p) (tnew p) := by
    unfold P1OriginalSmallCutoffActualLowerTail.tailEnvelope
    positivity
  calc
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right
      (actualSmallEulerProduct_le_one N cap (p 4 : ℝ)) hsum0
    _ ≤ _ := by
      rw [one_mul]
      linarith [hold, hnew]

/-- Quantitative weightedtuple bound for the original moving fifth face.
It estimates the complete main-plus-error actual source envelope. The
inputs are pointwise auxiliary parameters, never a target remainder bound.
They may depend on N, on the tuple, and on the chosen moving a. -/
theorem terminalEnvelopeSum_le_moving_exp_harmonic
    (A B K : ℝ) (e : ℚ) (chi : ℝ) (m : ℕ) (omega a T : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ))
    (told tnew : (Fin 5 → ℕ) → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hparameters : ∀ j ∈ selectedFifthCells e chi m omega J5,
      ∀ p ∈ (sourceCarrier e chi m omega N cap).filter
        (fun p => actualPrimeTupleLog N p 4 < a),
      actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j →
      T ≤ told p ∧ T ≤ tnew p ∧
      1 ≤ Real.log (Nat.ceil (P1OriginalSmallCutoffActualLowerTail.residualLevel N
        (P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p) p) : ℝ) ∧
      1 ≤ Real.log (Nat.ceil (P1OriginalSmallCutoffActualLowerTail.residualLevel N
        (P1OriginalSmallCutoffActualLowerTail.newExponent
          e chi m omega J4 cap4 J5 cap5 N p) p) : ℝ)) :
    terminalEnvelopeSum A B K e chi m omega a J4 cap4 J5 cap5 N cap told tnew ≤
      (2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-T)) *
        (((selectedFifthCells e chi m omega J5).card : ℝ) *
          (2 * (1 + Real.log (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ)) : ℝ))) ^ 5) := by
  have hpoint : ∀ j ∈ selectedFifthCells e chi m omega J5,
      ∀ p ∈ (sourceCarrier e chi m omega N cap).filter
        (fun p => actualPrimeTupleLog N p 4 < a),
      actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j →
      sourceEnvelope A B K e chi m omega J4 cap4 J5 cap5 N cap told tnew p ≤
        2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-T) := by
    intro j hj p hp ht
    obtain ⟨ho, hn, hlo, hln⟩ := hparameters j hj p hp ht
    exact sourceEnvelope_le_uniform_exp A B K e chi m omega T J4 cap4 J5 cap5
      N cap told tnew p hA hB ho hn hlo hln
  calc
    _ ≤ (2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-T)) *
        terminalPrimeMass e chi m omega a J5 N cap :=
      terminalEnvelopeSum_le_pointwise_bound_mul_mass A B K e chi m omega a
        (2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-T))
        J4 cap4 J5 cap5 N cap told tnew hpoint
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (terminalPrimeMass_le_moving_harmonic_bound e chi m omega a J5 N cap hN hcap)
      (by positivity)

/-- The literal signed original fifth remainder has an explicit bound for
EVERY moving a,T satisfying four scalar source-budget inequalities. Both
gates and legal tuple budgets are proved from the original third geometry.
In particular the conclusion has no supplied source-envelope or uniform
remainder premise. The finite h34 compatibility remains visible.

For example a=omega/(16 log log N), T=8 log log N has a*T=omega/2;
the remaining scalar inequalities are eventual elementary log inequalities.
This module does not assert the final iterated a-to-zero mean passage. -/
theorem exists_original_smallRemainder_moving_exp_harmonic_bound :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 2 ≤ K ∧
    ∀ (e : ℚ) (chi : ℝ) (m : ℕ) (omega a T : ℝ)
    (homega : 0 < omega) (ha : a ≤ omega / 6)
    (hT : 2 ≤ T) (haT : a * T ≤ omega / 2)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true)
    (h34 : ∀ j ∈ selectedFifthCells e chi m omega J5,
      HistoricalThirdCoarse.levelExponent (e : ℝ)
        (HistoricalThirdCoarse.box m (thirdOwner j)) ≤ (old5 e chi m omega J4 cap4 j : ℝ))
    (N cap : ℕ) (hN : 1 < N) (hEven : Even N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ))
    (hbudget : T ^ 13 ≤ (omega / 2) * Real.log (N : ℝ))
    (hlog : Real.exp 1 ≤ (omega / 2) * Real.log (N : ℝ)),
      |P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N cap| ≤
        |Real.log (N : ℝ) / singularSeries N| *
          ((2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-T)) *
            (((selectedFifthCells e chi m omega J5).card : ℝ) *
              (2 * (1 + Real.log (Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ)) : ℝ))) ^ 5)) := by
  obtain ⟨A, B, K, hA, hB, hK, hpoint⟩ :=
    P1OriginalSmallCutoffActualLowerTail.exists_originalDifference_exp_bound
  refine ⟨A, B, K, hA, hB, hK, ?_⟩
  intro e chi m omega a T homega ha hT haT J4 cap4 J5 cap5 h45 h34
    N cap hN hEven hcap hbudget hlog
  have hlegal : ∀ j ∈ selectedFifthCells e chi m omega J5,
      ∀ p ∈ (sourceCarrier e chi m omega N cap).filter
        (fun p => ∃ i, actualPrimeTupleLog N p i < a),
      actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j →
      (∀ i, 0 < p i) ∧ 1 < (p 4 : ℝ) ∧ (p 4 : ℝ) ≤ (cap : ℝ) ∧
      (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^
        P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p ∧
      (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^
        P1OriginalSmallCutoffActualLowerTail.newExponent e chi m omega J4 cap4 J5 cap5 N p ∧
      P1OriginalSmallCutoffActualLowerTail.sourceBudget (p 4 : ℝ)
        (P1OriginalSmallCutoffActualLowerTail.residualLevel N
          (P1OriginalSmallCutoffActualLowerTail.oldExponent e chi m omega J4 cap4 N p) p) T ∧
      P1OriginalSmallCutoffActualLowerTail.sourceBudget (p 4 : ℝ)
        (P1OriginalSmallCutoffActualLowerTail.residualLevel N
          (P1OriginalSmallCutoffActualLowerTail.newExponent e chi m omega J4 cap4 J5 cap5 N p) p) T := by
    intro j hj p hp ht
    obtain ⟨hp, hsmall⟩ := Finset.mem_filter.mp hp
    have hc : p ∈ candidates (e : ℝ) chi m omega N cap := by
      simpa only [sourceCarrier, candidates] using hp
    have hd := (mem_candidates_iff_log_on_cell (e : ℝ) chi m omega N cap hN hcap p j ht).mp hc
    have hanti := ((mem_jointRegion (e : ℝ) chi m omega j _).mp hd.2).2.1
    have hf := P1OriginalFifthAllFacesAnalyticTail.last_lt_of_any_coordinate_lt
      (actualPrimeTupleLog N p) hanti hsmall
    exact original_selected_legal_uniform_budget e chi m omega a T homega ha hT haT
      N cap hN hcap hbudget hlog J4 cap4 J5 cap5 h45 j hj (h34 j hj) p hp ht hf
  let told : (Fin 5 → ℕ) → ℝ := fun _ => T
  let tnew : (Fin 5 → ℕ) → ℝ := fun _ => T
  have hbound : |P1OriginalFifthLimit.smallRemainder e chi m omega a
      J4 cap4 J5 cap5 N cap| ≤ |Real.log (N : ℝ) / singularSeries N| *
        weightedEnvelopeSum A B K e chi m omega a J4 cap4 J5 cap5
          N cap told tnew := by
    rw [smallRemainder_eq_weighted_actual_source e chi m omega a
      J4 cap4 J5 cap5 N cap hN]
    have hsum :
        |∑ j ∈ selectedFifthCells e chi m omega J5,
          ∑ p ∈ (sourceCarrier e chi m omega N cap).filter
            (fun p => ∃ i, actualPrimeTupleLog N p i < a),
          (∏ i, 1 / ((p i : ℝ) - 1)) *
            (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
              P1OriginalSmallCutoffActualLowerTail.originalDifference
                e chi m omega J4 cap4 J5 cap5 N cap p *
                  Real.log (N : ℝ) / singularSeries N else 0)| ≤
        ∑ j ∈ selectedFifthCells e chi m omega J5,
          ∑ p ∈ (sourceCarrier e chi m omega N cap).filter
            (fun p => ∃ i, actualPrimeTupleLog N p i < a),
          |∏ i, 1 / ((p i : ℝ) - 1)| *
            (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
              sourceEnvelope A B K e chi m omega J4 cap4 J5 cap5
                N cap told tnew p *
                  |Real.log (N : ℝ) / singularSeries N| else 0) := by
      calc
        _ ≤ ∑ j ∈ selectedFifthCells e chi m omega J5,
            |∑ p ∈ (sourceCarrier e chi m omega N cap).filter
              (fun p => ∃ i, actualPrimeTupleLog N p i < a),
              (∏ i, 1 / ((p i : ℝ) - 1)) *
                (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
                  P1OriginalSmallCutoffActualLowerTail.originalDifference
                    e chi m omega J4 cap4 J5 cap5 N cap p *
                      Real.log (N : ℝ) / singularSeries N else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro p hp
          by_cases ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j
          · obtain ⟨hpos, hy, hcap, hgate4, hgate5, ho, hn⟩ := hlegal j hj p hp ht
            have hb := hpoint e chi m omega J4 cap4 J5 cap5 N cap p
              hEven hpos hy hcap hgate4 hgate5 (told p) (tnew p) ho hn
            have hshape :
                P1OriginalSmallCutoffActualLowerTail.originalDifference
                    e chi m omega J4 cap4 J5 cap5 N cap p *
                      Real.log (N : ℝ) / singularSeries N =
                  P1OriginalSmallCutoffActualLowerTail.originalDifference
                    e chi m omega J4 cap4 J5 cap5 N cap p *
                      (Real.log (N : ℝ) / singularSeries N) := by ring
            rw [if_pos ht, if_pos ht, abs_mul, hshape, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) (abs_nonneg _)
          · simp only [if_neg ht, mul_zero, abs_zero, le_refl]
    calc
      _ ≤ _ := hsum
      _ = |Real.log (N : ℝ) / singularSeries N| *
          weightedEnvelopeSum A B K e chi m omega a J4 cap4 J5 cap5
            N cap told tnew := by
        unfold weightedEnvelopeSum
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _hj
        apply Finset.sum_congr rfl
        intro p _hp
        split_ifs <;> ring
  
  apply hbound.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [weightedEnvelopeSum_eq_terminalEnvelopeSum A B K e chi m omega a
    J4 cap4 J5 cap5 N cap hN hcap (fun _ => T) (fun _ => T)]
  apply terminalEnvelopeSum_le_moving_exp_harmonic A B K e chi m omega a T
    J4 cap4 J5 cap5 N cap hN hcap (fun _ => T) (fun _ => T) hA.le hB.le
  intro j hj p hp ht
  obtain ⟨hp, hf⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, _, _, _, _, ho, hn⟩ := original_selected_legal_uniform_budget
    e chi m omega a T homega ha hT haT N cap hN hcap hbudget hlog
      J4 cap4 J5 cap5 h45 j hj (h34 j hj) p hp ht hf
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 1))
  exact ⟨le_rfl, le_rfl, he.trans ho.2.2.2, he.trans hn.2.2.2⟩

#print axioms sourceEnvelope_le_uniform_exp
#print axioms terminalEnvelopeSum_le_moving_exp_harmonic
#print axioms exists_original_smallRemainder_moving_exp_harmonic_bound
end P1OriginalFifthMovingHarmonicEnvelope
end
end ImbalancedChen

namespace ImbalancedChen.P1OriginalFifthMovingScaleLimit
noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth P1OriginalFifthMovingHarmonicEnvelope
theorem original_smallRemainder_movingCutoff_tendsto_zero
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (homega : 0 < omega)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true)
    (h34 : ∀ j ∈ selectedFifthCells e chi m omega J5,
      HistoricalThirdCoarse.levelExponent (e : ℝ)
        (HistoricalThirdCoarse.box m (thirdOwner j)) ≤ (old5 e chi m omega J4 cap4 j : ℝ))
    (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in evenTargets,
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N : ℕ => P1OriginalFifthLimit.smallRemainder e chi m omega
      (movingCutoff omega N) J4 cap4 J5 cap5 N (cap N)) evenTargets (𝓝 0) := by
  obtain ⟨A, B, K, hA, hB, _hK, hbound⟩ :=
    exists_original_smallRemainder_moving_exp_harmonic_bound
  let D : ℝ := 2 * (A + B * Real.exp (Real.sqrt K)) *
    ((selectedFifthCells e chi m omega J5).card : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Tendsto (fun N : ℕ => D * normalizedMovingMajorant N)
      evenTargets (𝓝 0) := by
    simpa only [mul_zero] using
      (normalizedMovingMajorant_tendsto_zero.const_mul D).mono_left inf_le_left
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hmajor
  filter_upwards [(eventually_moving_scale_budgets omega homega).filter_mono inf_le_left,
    hcap, (show ∀ᶠ N : ℕ in evenTargets, 0 < N ∧ Even N from
      (Filter.eventually_mem_principal _).filter_mono inf_le_right)] with N hb hc he
  obtain ⟨hN, _ha0, ha, hT, haT, hbudget, hlog⟩ := hb
  have hh := hbound e chi m omega (movingCutoff omega N) (movingBudget N)
    homega ha hT haT J4 cap4 J5 cap5 h45 h34 N (cap N) (by omega) he.2 hc hbudget hlog
  calc
    _ ≤ _ := hh
    _ = D * normalizedMovingMajorant N := by
      dsimp [D, normalizedMovingMajorant, harmonicFactor]
      ring

/-- The moving original fifth tail requires only the literal h34/h45
finite checkers, not an independently supplied inherited-level inequality. -/
theorem original_smallRemainder_movingCutoff_tendsto_zero_of_checks
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (homega : 0 < omega)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true)
    (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in evenTargets,
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N : ℕ => P1OriginalFifthLimit.smallRemainder e chi m omega
      (movingCutoff omega N) J4 cap4 J5 cap5 N (cap N)) evenTargets (𝓝 0) := by
  apply original_smallRemainder_movingCutoff_tendsto_zero
    e chi m omega homega J4 cap4 J5 cap5 h45 _ cap hcap
  intro j _hj
  exact old5_ge_original_third_of_h34Check e chi m omega J4 cap4 h34 j

#print axioms original_smallRemainder_movingCutoff_tendsto_zero
#print axioms original_smallRemainder_movingCutoff_tendsto_zero_of_checks
end
end ImbalancedChen.P1OriginalFifthMovingScaleLimit

namespace ImbalancedChen.P1OriginalFifthMiddleShellRemainderSplit

noncomputable section
open scoped Classical BigOperators
open P1OriginalCoarseFifthContinuation
open HistoricalThirdCoarse.P1OriginalCoarseFifth
open P1OriginalFifthWeightedSourceReduction
open P1OriginalFifthMiddleShellBinMoment
open P1OriginalFifthMiddleShellFiniteBudget

def terminalCellRemainder (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (cap5 : Label5 m → ℚ) (N cap : ℕ) (j : Label5 m) : ℝ :=
  ∑ p ∈ (sourceCarrier e chi m omega N cap).filter
      (fun p => actualPrimeTupleLog N p 4<a),
    (∏ i,1/((p i:ℝ)-1)) *
      (if actualPrimeTupleLog N p∈logPrimeMeshCell 0 (19/96) m j then
        cellDifference e chi m omega J4 cap4 cap5 N cap j p else 0)

def signedShellCell (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (cap5 : Label5 m → ℚ) (N cap : ℕ) (j : Label5 m) : ℝ :=
  ∑ p ∈ shellCell e chi m omega delta a N cap j,
    (∏ i,1/((p i:ℝ)-1))*cellDifference e chi m omega J4 cap4 cap5 N cap j p

def signedShell (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (N cap : ℕ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    signedShellCell e chi m omega delta a J4 cap4 cap5 N cap j

/-- Strict original prime order collapses every small face to t5<a;
the source and the actual own-cube difference are otherwise unchanged. -/
theorem smallCellRemainder_eq_terminal
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1<N) (hcap : (N:ℝ)^(19/96:ℝ)≤(cap:ℝ)) (j : Label5 m) :
    P1OriginalFifthLimit.smallCellRemainder e chi m omega a J4 cap4 J5 cap5 N cap j =
      terminalCellRemainder e chi m omega a J4 cap4 cap5 N cap j := by
  unfold P1OriginalFifthLimit.smallCellRemainder terminalCellRemainder
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases ht : actualPrimeTupleLog N p∈logPrimeMeshCell 0 (19/96) m j
  · have hc : p∈candidates (e:ℝ) chi m omega N cap := by
      simpa only [sourceCarrier,candidates] using hp
    have hd := (mem_candidates_iff_log_on_cell (e:ℝ) chi m omega
      N cap hN hcap p j ht).mp hc
    have hanti := ((mem_jointRegion (e:ℝ) chi m omega j _).mp hd.2).2.1
    have hface : (∃ i,actualPrimeTupleLog N p i<a) ↔ actualPrimeTupleLog N p 4<a := by
      constructor
      · exact P1OriginalFifthAllFacesAnalyticTail.last_lt_of_any_coordinate_lt _ hanti
      · intro hh
        exact ⟨4,hh⟩
    simp only [ht,if_true,hface,cellDifference]
  · simp only [ht,if_false,mul_zero,ite_self]

/-- Exact shell identity at a single genuine selected-mesh owner. -/
theorem smallCellRemainder_split
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ) (hda : delta≤a)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1<N) (hcap : (N:ℝ)^(19/96:ℝ)≤(cap:ℝ)) (j : Label5 m) :
    P1OriginalFifthLimit.smallCellRemainder e chi m omega a J4 cap4 J5 cap5 N cap j =
      P1OriginalFifthLimit.smallCellRemainder e chi m omega delta J4 cap4 J5 cap5 N cap j +
        signedShellCell e chi m omega delta a J4 cap4 cap5 N cap j := by
  rw [smallCellRemainder_eq_terminal e chi m omega a J4 cap4 J5 cap5 N cap hN hcap j,
    smallCellRemainder_eq_terminal e chi m omega delta J4 cap4 J5 cap5 N cap hN hcap j]
  unfold terminalCellRemainder signedShellCell shellCell
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases ht : actualPrimeTupleLog N p∈logPrimeMeshCell 0 (19/96) m j
  · by_cases hd : actualPrimeTupleLog N p 4<delta
    · have ha : actualPrimeTupleLog N p 4<a := hd.trans_le hda
      have hnd : ¬delta≤actualPrimeTupleLog N p 4 := not_le_of_gt hd
      simp [ht,hd,ha,hnd]
    · have hdl : delta≤actualPrimeTupleLog N p 4 := le_of_not_gt hd
      by_cases ha : actualPrimeTupleLog N p 4<a <;> simp [ht,hd,hdl,ha]
  · simp [ht]

/-- Exact finite splitting of the original coarse total remainder. -/
theorem smallRemainder_split
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ) (hda : delta≤a)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1<N) (hcap : (N:ℝ)^(19/96:ℝ)≤(cap:ℝ)) :
    P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N cap =
      P1OriginalFifthLimit.smallRemainder e chi m omega delta J4 cap4 J5 cap5 N cap +
        signedShell e chi m omega delta a J4 cap4 J5 cap5 N cap := by
  unfold P1OriginalFifthLimit.smallRemainder signedShell
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact smallCellRemainder_split e chi m omega delta a hda J4 cap4 J5 cap5 N cap hN hcap j

/-- The finite triangle inequality keeps the actual signed original
difference. The pointwise hypothesis concerns one tuple, never a sum. -/
theorem normalized_signedShellCell_le_quadraticMoment
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ) (ha : 0<a)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1<N) (hcap : (N:ℝ)^(19/96:ℝ)≤(cap:ℝ))
    (j : Label5 m) (hj : j∈selectedFifthCells e chi m omega J5)
    (q C : ℝ)
    (hpoint : ∀ p∈shellCell e chi m omega delta a N cap j,
      |cellDifference e chi m omega J4 cap4 cap5 N cap j p*q| ≤
        C*(actualPrimeTupleLog N p 4)^2) :
    |signedShellCell e chi m omega delta a J4 cap4 cap5 N cap j*q| ≤
      C*shellMoment e chi m omega delta a N cap j := by
  unfold signedShellCell shellMoment
  rw [Finset.sum_mul,Finset.mul_sum]
  calc
    _ ≤ ∑ p∈shellCell e chi m omega delta a N cap j,
        |((∏ i,1/((p i:ℝ)-1))*cellDifference e chi m omega J4 cap4 cap5 N cap j p)*q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      let r := owner a N p
      have hpbin : p∈shellBin e chi m omega delta a N cap j r :=
        Finset.mem_filter.mpr ⟨hp,rfl⟩
      have hw := actualPrimeBoxWeight_nonneg
        (shellBin_subset_prime_box e chi m omega delta a ha J5 N cap hN hcap j hj r hpbin)
      rw [mul_assoc,abs_mul,abs_of_nonneg hw]
      have hh := mul_le_mul_of_nonneg_left (hpoint p hp) hw
      convert hh using 1 <;> ring

/-- The same finite transport for every selected original label, retaining
the selected-cell multiplicity instead of assuming a disjoint mesh. -/
theorem normalized_signedShell_le_sum_quadraticMoments
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega delta a : ℝ) (ha : 0<a)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1<N) (hcap : (N:ℝ)^(19/96:ℝ)≤(cap:ℝ))
    (q C : ℝ)
    (hpoint : ∀ j∈selectedFifthCells e chi m omega J5,
      ∀ p∈shellCell e chi m omega delta a N cap j,
      |cellDifference e chi m omega J4 cap4 cap5 N cap j p*q| ≤
        C*(actualPrimeTupleLog N p 4)^2) :
    |signedShell e chi m omega delta a J4 cap4 J5 cap5 N cap*q| ≤
      C*∑ j∈selectedFifthCells e chi m omega J5,
        shellMoment e chi m omega delta a N cap j := by
  unfold signedShell
  rw [Finset.sum_mul,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  exact normalized_signedShellCell_le_quadraticMoment e chi m omega delta a ha
    J4 cap4 J5 cap5 N cap hN hcap j hj q C (hpoint j hj)

#print axioms smallRemainder_split
#print axioms normalized_signedShell_le_sum_quadraticMoments
end
end ImbalancedChen.P1OriginalFifthMiddleShellRemainderSplit

namespace ImbalancedChen.P1OriginalFifthUniformSmallRemainder

noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P1OriginalCoarseFifthContinuation
open HistoricalThirdCoarse.P1OriginalCoarseFifth
open P1OriginalFifthWeightedSourceReduction
open P1OriginalFifthMovingScaleLimit
open P1OriginalFifthMiddleShellBinMoment
open P1OriginalFifthMiddleShellFiniteBudget
open P1OriginalFifthMiddleShellMovingLimit
open P1OriginalFifthMiddleShellRemainderSplit
open P1FifthMiddleNormalizedPointwise

private theorem evenTargets_neBot : NeBot evenTargets := by
  have hd : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have he : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop
      (Filter.principal {N : ℕ | 0 < N ∧ Even N}) := by
    apply tendsto_principal.2
    exact Eventually.of_forall (fun n => ⟨by omega, ⟨n + 1, by omega⟩⟩)
  exact (tendsto_inf.2 ⟨hd, he⟩).neBot

/-- The absolute original coarse remainder is eventually O(a), with one
constant chosen before a and the arbitrary covering enumeration cap. -/
theorem exists_eventually_smallRemainder_abs_le_linear
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    ∃ D : ℝ, 0 < D ∧ ∀ a : ℝ, 0 < a → a ≤ min (19 / 96 : ℝ) (omega / 6) →
      ∀ cap : ℕ → ℕ,
      (∀ᶠ N : ℕ in evenTargets, (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) →
      ∀ᶠ N : ℕ in evenTargets,
        |P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)| ≤ D * a := by
  obtain ⟨C, hC, hpoint⟩ := exists_eventually_cellDifference_quadratic
  obtain ⟨M, hM, hmoment⟩ := exists_original_moving_middle_shell_quadratic_Oa
    omega homega homegaRho
  let q : ℝ := C / omega ^ 3
  let n : ℝ := ((selectedFifthCells e chi m omega J5).card : ℝ)
  let D : ℝ := 1 + q * n * M
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro a ha hamax cap hcap
  have haRho := hamax.trans (min_le_left _ _)
  have haomega := hamax.trans (min_le_right _ _)
  have hdelta := original_smallRemainder_movingCutoff_tendsto_zero_of_checks
    e chi m omega homega J4 cap4 J5 cap5 h34 h45 cap hcap
  have hdeltaAbs : ∀ᶠ N : ℕ in evenTargets,
      |P1OriginalFifthLimit.smallRemainder e chi m omega (movingCutoff omega N)
        J4 cap4 J5 cap5 N (cap N)| < a := by
    have hh := hdelta.abs
    exact hh.eventually (gt_mem_nhds (show |(0 : ℝ)| < a by simpa only [abs_zero] using ha))
  filter_upwards [hdeltaAbs,
    ((movingCutoff_tendsto_zero omega).eventually (gt_mem_nhds ha)).filter_mono inf_le_left,
    hpoint e chi m omega homega J4 cap4 J5 cap5 h34 h45 a haomega,
    hmoment e chi m a ha haRho J5, hcap,
    (eventually_ge_atTop (2 : ℕ)).filter_mono inf_le_left]
    with N hsmall hda hp hm hc hN
  have hN' : 1 < N := by omega
  have hs := normalized_signedShell_le_sum_quadraticMoments
    e chi m omega (movingCutoff omega N) a ha J4 cap4 J5 cap5 N (cap N) hN' hc
    1 q (by intro j hj p hmem; simpa only [mul_one, q] using hp (cap N) hc j hj p hmem)
  have hsum : (∑ j ∈ selectedFifthCells e chi m omega J5,
      shellMoment e chi m omega (movingCutoff omega N) a N (cap N) j) ≤ n * (M * a) := by
    calc
      _ ≤ ∑ _j ∈ selectedFifthCells e chi m omega J5, M * a :=
        Finset.sum_le_sum (fun j hj => hm (cap N) hc j hj)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, n]
  have hshell : |signedShell e chi m omega (movingCutoff omega N) a
      J4 cap4 J5 cap5 N (cap N)| ≤ q * (n * (M * a)) := by
    simpa only [mul_one] using hs.trans (mul_le_mul_of_nonneg_left hsum hq)
  calc
    _ = |P1OriginalFifthLimit.smallRemainder e chi m omega (movingCutoff omega N)
        J4 cap4 J5 cap5 N (cap N) + signedShell e chi m omega (movingCutoff omega N) a
          J4 cap4 J5 cap5 N (cap N)| := congrArg abs
      (smallRemainder_split e chi m omega (movingCutoff omega N) a hda.le
        J4 cap4 J5 cap5 N (cap N) hN' hc)
    _ ≤ |P1OriginalFifthLimit.smallRemainder e chi m omega (movingCutoff omega N)
        J4 cap4 J5 cap5 N (cap N)| + |signedShell e chi m omega (movingCutoff omega N) a
          J4 cap4 J5 cap5 N (cap N)| := abs_add_le _ _
    _ ≤ a + q * (n * (M * a)) := add_le_add hsmall.le hshell
    _ = D * a := by dsimp [D]; ring


#print axioms exists_eventually_smallRemainder_abs_le_linear
end
end ImbalancedChen.P1OriginalFifthUniformSmallRemainder


namespace ImbalancedChen.P1OriginalFifthUniformSmallRemainder
noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P1OriginalCoarseFifthContinuation P1OriginalFifthMovingScaleLimit
/-- The constant in the even-target limsup is uniform in a and in every
covering physical cap function. This is an actual arithmetic tail bound. -/
theorem exists_smallRemainder_limsup_le_linear
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    ∃ D : ℝ, 0 < D ∧ ∀ a : ℝ, 0 < a → a ≤ min (19 / 96 : ℝ) (omega / 6) →
      ∀ cap : ℕ → ℕ,
      (∀ᶠ N : ℕ in evenTargets, (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) →
      0 ≤ limsup (fun N : ℕ =>
        |P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)|) evenTargets ∧
      limsup (fun N : ℕ =>
        |P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)|) evenTargets ≤ D * a := by
  obtain ⟨D, hD, hbound⟩ := exists_eventually_smallRemainder_abs_le_linear
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45
  refine ⟨D, hD, ?_⟩
  intro a ha hamax cap hcap
  letI : NeBot evenTargets := evenTargets_neBot
  have hb := hbound a ha hamax cap hcap
  have hnonneg : ∀ N : ℕ,
      0 ≤ |P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)| :=
    fun N => abs_nonneg _
  exact ⟨le_limsup_of_frequently_le (Eventually.of_forall hnonneg).frequently
      (isBoundedUnder_of_eventually_le hb),
    limsup_le_of_le (isCoboundedUnder_le_of_le evenTargets hnonneg) hb⟩

/-- Requested order of limits: first limsup along even N, then a decreases
to zero. Only the literal finite h34/h45 policy checkers are inputs. -/
theorem smallRemainder_limsup_cutoff_zero
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ a : ℝ, 0 < a → a < delta → ∀ cap : ℕ → ℕ,
      (∀ᶠ N : ℕ in evenTargets, (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) →
      0 ≤ limsup (fun N : ℕ =>
        |P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)|) evenTargets ∧
      limsup (fun N : ℕ =>
        |P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)|) evenTargets < epsilon := by
  obtain ⟨D, hD, hbound⟩ := exists_smallRemainder_limsup_le_linear
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45
  intro epsilon hepsilon
  refine ⟨min (19 / 96 : ℝ) (min (omega / 6) (epsilon / D)),
    lt_min (by norm_num) (lt_min (by positivity) (by positivity)), ?_⟩
  intro a ha hadelta cap hcap
  have haRho : a ≤ (19 / 96 : ℝ) :=
    (hadelta.trans_le (min_le_left _ _)).le
  have hinner : a < min (omega / 6) (epsilon / D) :=
    hadelta.trans_le (min_le_right _ _)
  have haomega : a ≤ omega / 6 := (hinner.trans_le (min_le_left _ _)).le
  have hsmall : D * a < epsilon := by
    have hh := (lt_div_iff₀ hD).mp (hinner.trans_le (min_le_right _ _))
    nlinarith
  have hb := hbound a ha (le_min haRho haomega) cap hcap
  exact ⟨hb.1, hb.2.trans_lt hsmall⟩

/-- Filter form of the actual coarse original fifth iterated tail limit. -/
theorem tendsto_smallRemainder_limsup_cutoff_zero
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true)
    (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in evenTargets, (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun a : ℝ => limsup (fun N : ℕ =>
      |P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)|) evenTargets)
      (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.2
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hbound⟩ := smallRemainder_limsup_cutoff_zero
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45 epsilon hepsilon
  refine ⟨delta, hdelta, ?_⟩
  intro a ha hadist
  have ha0 : 0 < a := ha
  have haDelta : a < delta := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos ha0] using hadist
  obtain ⟨hlo, hhi⟩ := hbound a ha0 haDelta cap hcap
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hlo] using hhi

#print axioms exists_smallRemainder_limsup_le_linear
#print axioms smallRemainder_limsup_cutoff_zero
#print axioms tendsto_smallRemainder_limsup_cutoff_zero
end
end ImbalancedChen.P1OriginalFifthUniformSmallRemainder

namespace ImbalancedChen
noncomputable section
open Filter Topology Set
open scoped Classical BigOperators
namespace P1OriginalHistoricalFifthOwnCubeAffineGates
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth
theorem truncated_candidates_filter (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (N cap : ℕ) (hN : 1 < N) (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ))
    (j : Label5 m) (a : ℝ) :
    (candidates e chi m omega N cap).filter
        (fun p => actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j ∧
          actualPrimeTupleLog N p ∈ logPrimeBox (fun _ => a) (fun _ => (19 / 96 : ℝ))) =
      (actualPrimeBoxTuples N (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ))).filter
        (fun p => actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j ∩
          jointRegion e chi m omega j) := by
  ext p
  simp only [Finset.mem_filter, Set.mem_inter_iff]
  constructor
  · rintro ⟨hp, ht, hbox⟩
    have hg := (mem_candidates_iff_log_on_cell e chi m omega N cap hN hcap p j ht).mp hp
    exact ⟨(mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr
      ⟨fun i => ⟨(hg.1 i).1, (hg.1 i).2.1⟩, hbox⟩, ht, hg.2⟩
  · rintro ⟨hp, ht, hg⟩
    have hpi := mem_actualPrimeBoxTuples_iff.mp hp
    have hbox := ((mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp).2
    exact ⟨(mem_candidates_iff_log_on_cell e chi m omega N cap hN hcap p j ht).mpr
      ⟨fun i => ⟨(hpi i).1, (hpi i).2.1, Nat.cast_nonneg _, (hpi i).2.2.2⟩, hg⟩, ht, hbox⟩


#print axioms truncated_candidates_filter
end P1OriginalHistoricalFifthOwnCubeAffineGates
namespace P1OriginalFifthLimit
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth
def sourceRegion (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m) : Set (Fin 5 → ℝ) :=
  logPrimeMeshCell 0 (19 / 96) m j ∩ jointRegion (e : ℝ) chi m omega j


theorem positive_candidates_weighted_sum
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ)) (j : Label5 m)
    (f : (Fin 5 → ℕ) → ℝ) :
    (∑ p ∈ (firstExitFrontierTuples 4
        (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
        (roughPrimeUniverse N cap 0 ((N : ℝ) ^ (19 / 96 : ℝ)))).filter
          (fun p => ∀ i, a ≤ actualPrimeTupleLog N p i),
      (∏ i, 1 / ((p i : ℝ) - 1)) *
        (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then f p else 0)) =
      ∑ p ∈ actualPrimeBoxTuples N (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ)),
        (∏ i, 1 / ((p i : ℝ) - 1)) *
          (if actualPrimeTupleLog N p ∈ sourceRegion e chi m omega j then f p else 0) := by
  let S := candidates (e : ℝ) chi m omega N cap
  have hfin : (S.filter (fun p => ∀ i, a ≤ actualPrimeTupleLog N p i)).filter
      (fun p => actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) =
      (actualPrimeBoxTuples N (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ))).filter
        (fun p => actualPrimeTupleLog N p ∈ sourceRegion e chi m omega j) := by
    have hsource := P1OriginalHistoricalFifthOwnCubeAffineGates.truncated_candidates_filter
      (e : ℝ) chi m omega N cap hN hcap j a
    have hcondition : (S.filter (fun p => ∀ i, a ≤ actualPrimeTupleLog N p i)).filter
        (fun p => actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) =
        S.filter (fun p => actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j ∧
          actualPrimeTupleLog N p ∈ logPrimeBox (fun _ => a) (fun _ => (19 / 96 : ℝ))) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp, hlarge⟩, ht⟩
        refine ⟨hp, ht, mem_logPrimeBox.mpr (fun i => ⟨hlarge i, ?_⟩)⟩
        exact (mem_logPrimeBox.mp
          (logPrimeMeshCell_subset_box (by norm_num : (0 : ℝ) < 19 / 96) m j ht) i).2
      · rintro ⟨hp, ht, hbox⟩
        exact ⟨⟨hp, fun i => (mem_logPrimeBox.mp hbox i).1⟩, ht⟩
    rw [hcondition]
    apply Finset.ext
    intro p
    have hp := Iff.of_eq (congrArg (fun s : Finset (Fin 5 → ℕ) => p ∈ s) hsource)
    constructor
    · intro hmem
      have hleft := Finset.mem_filter.mp hmem
      have hright := Finset.mem_filter.mp (hp.mp (Finset.mem_filter.mpr hleft))
      exact Finset.mem_filter.mpr hright
    · intro hmem
      have hright := Finset.mem_filter.mp hmem
      have hleft := Finset.mem_filter.mp (hp.mpr (Finset.mem_filter.mpr hright))
      exact Finset.mem_filter.mpr hleft
  simp_rw [mul_ite, mul_zero]
  dsimp only [S, HistoricalThirdCoarse.P1OriginalCoarseFifth.candidates] at hfin
  rw [← Finset.sum_filter, ← Finset.sum_filter, hfin]


#print axioms positive_candidates_weighted_sum
end P1OriginalFifthLimit
end
end ImbalancedChen


namespace ImbalancedChen
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical BigOperators
def actualPrimeBoxOwnCubeMinusSum (k N cap : ℕ) (a b lambda : ℝ)
    (R : Set (Fin (k + 1) → ℝ)) : ℝ :=
  ∑ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k + 1) => a) (fun _ => b),
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      (if actualPrimeTupleLog N p ∈ R then actualPrimeTupleOwnCubeMinus N cap lambda p else 0)


namespace HistoricalThirdCoarse.P1OriginalCoarseFifth
def activeRegion (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (j : Fin 5 → Fin (m + 1)) : Set (Fin 5 → ℝ) :=
  firstLabelRegion e m ∩
    (primeAffineGateRegion historicalUnorderedThirdGateForms
      (historicalUnorderedThirdGateBounds (initial e) (thirdCellExponent e chi m j)) ∩
        {t | omega ≤ t 2})

def selectedRegion (e : ℝ) (m : ℕ) (omega : ℝ)
    (j : Fin 5 → Fin (m + 1)) : Set (Fin 5 → ℝ) :=
  firstLabelRegion e m ∩
    (primeAffineGateRegion historicalUnorderedThirdGateForms
      (historicalUnorderedThirdGateBounds (initial e) (levelExponent e (box m (thirdOwner j)))) ∩
        {t | omega ≤ t 2})

def activeOutsideRegion (e : ℝ) (m : ℕ) (omega : ℝ) : Set (Fin 5 → ℝ) :=
  firstLabelRegion e m ∩
    (primeAffineGateRegion historicalUnorderedThirdGateForms
      (historicalUnorderedThirdGateBounds (initial e) (initial e)) ∩ {t | omega ≤ t 2})

def inactiveRegion (e : ℝ) (m : ℕ) (omega : ℝ) : Set (Fin 5 → ℝ) :=
  firstLabelRegion e m ∩
    (primeAffineGateRegion historicalUnorderedThirdGateForms
      (historicalUnorderedThirdGateBounds (initial e) (initial e)) ∩ {t | t 2 < omega})

theorem jointRegion_active_iff (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (j : Fin 5 → Fin (m + 1)) (t : Fin 5 → ℝ) :
    (t ∈ jointRegion e chi m omega j ∧ omega ≤ t 2) ↔
      t ∈ activeRegion e chi m omega j := by
  by_cases hr : omega ≤ t 2 <;>
    simp [jointRegion, currentExponent, activeRegion, hr, and_assoc]

theorem activeRegion_eq_selected (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (j : Fin 5 → Fin (m + 1)) (hj : thirdOwner j ∈ cells e chi m) :
    activeRegion e chi m omega j = selectedRegion e m omega j := by
  simp only [activeRegion, selectedRegion, thirdCellExponent, if_pos hj]


end HistoricalThirdCoarse.P1OriginalCoarseFifth
namespace P1OriginalHistoricalFifthOwnCubeAffineGates
open HistoricalThirdCoarse HistoricalThirdCoarse.P1OriginalCoarseFifth P1OriginalCoarseFifthContinuation
theorem jointRegion_on_selected_cell (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5) {t : Fin 5 → ℝ}
    (ht : t ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    t ∈ jointRegion (e : ℝ) chi m omega j ↔ t ∈ selectedRegion (e : ℝ) m omega j := by
  have hr := selected_cell_rough e chi m omega J5 j hj ht
  have hc : thirdOwner j ∈ cells (e : ℝ) chi m :=
    ((mem_selectedFifthCells e chi m omega J5 j).mp hj).2.1
  have hh := jointRegion_active_iff (e : ℝ) chi m omega j t
  rw [activeRegion_eq_selected (e : ℝ) chi m omega j hc] at hh
  simpa only [hr, and_true] using hh

def parentBounds (e : ℚ) (m : ℕ) (j : Label5 m) : Fin 7 → ℝ :=
  historicalUnorderedThirdGateBounds (initial (e : ℝ))
    (levelExponent (e : ℝ) (box m (thirdOwner j)))


def candidateCell (e : ℚ) (m : ℕ) (omega : ℝ) (j : Label5 m) : Set (Fin 5 → ℝ) :=
  logPrimeMeshCell 0 (19 / 96) m j ∩ selectedRegion (e : ℝ) m omega j


theorem firstLabelRegion_on_cell (e : ℝ) (m : ℕ) (j : Label5 m) (t : Fin 5 → ℝ)
    (ht : t ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    t ∈ firstLabelRegion e m ↔
      logPrimeMeshHi 0 (19 / 96) m j 0 ≤ VariableEnvelope.extendedFirstStop - 4 * e := by
  constructor
  · rintro ⟨i, hlo, hhi, hstop⟩
    have hown : (fun _ : Fin 1 => i) = (fun _ : Fin 1 => j 0) := by
      apply logPrimeMeshCell_unique (by norm_num : (0 : ℝ) ≤ 19 / 96)
        (x := fun _ : Fin 1 => t 0)
      · apply mem_logPrimeMeshCell.mpr
        intro q
        fin_cases q
        exact ⟨hlo, hhi⟩
      · apply mem_logPrimeMeshCell.mpr
        intro q
        fin_cases q
        exact mem_logPrimeMeshCell.mp ht 0
    have hi : i = j 0 := congrFun hown 0
    rw [hi] at hstop
    simpa only [logPrimeMeshHi] using hstop
  · intro hs
    have ht0 := mem_logPrimeMeshCell.mp ht 0
    exact ⟨j 0, ht0.1, ht0.2, hs⟩

def firstStopCellCheck (e : ℝ) (m : ℕ) (j : Label5 m) : Bool :=
  decide (logPrimeMeshHi 0 (19 / 96) m j 0 ≤ VariableEnvelope.extendedFirstStop - 4 * e)

theorem firstStopCellCheck_iff (e : ℝ) (m : ℕ) (j : Label5 m) :
    firstStopCellCheck e m j = true ↔
      logPrimeMeshHi 0 (19 / 96) m j 0 ≤ VariableEnvelope.extendedFirstStop - 4 * e := by
  simp only [firstStopCellCheck, decide_eq_true_eq]

/-- A genuine selected fifth cell supplies whole-cell rough activation.
The firstStop check remains as a true/false guard; all three parent cubes
remain in the constant affine family. No e/chi smallness is assumed. -/
theorem candidateCell_eq_if (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5) :
    candidateCell e m omega j =
      if firstStopCellCheck (e : ℝ) m j = true then
        logPrimeMeshCell 0 (19 / 96) m j ∩
          primeAffineGateRegion historicalUnorderedThirdGateForms (parentBounds e m j)
      else ∅ := by
  by_cases hs : firstStopCellCheck (e : ℝ) m j = true
  · rw [if_pos hs]
    ext t
    constructor
    · rintro ⟨ht, hfirst, hgate, _hrough⟩
      exact ⟨ht, hgate⟩
    · rintro ⟨ht, hgate⟩
      have hfirst := (firstLabelRegion_on_cell (e : ℝ) m j t ht).mpr
        ((firstStopCellCheck_iff (e : ℝ) m j).mp hs)
      exact ⟨ht, hfirst, hgate, selected_cell_rough e chi m omega J5 j hj ht⟩
  · rw [if_neg hs]
    ext t
    constructor
    · rintro ⟨ht, hfirst, _hgate, _hrough⟩
      have hh := (firstStopCellCheck_iff (e : ℝ) m j).mpr
        ((firstLabelRegion_on_cell (e : ℝ) m j t ht).mp hfirst)
      exact (hs hh).elim
    · intro ht
      exact ht.elim


#print axioms candidateCell_eq_if
end P1OriginalHistoricalFifthOwnCubeAffineGates
namespace P1OriginalFifthLimit
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth
theorem sourceRegion_eq_if (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5) :
    sourceRegion e chi m omega j =
      if P1OriginalHistoricalFifthOwnCubeAffineGates.firstStopCellCheck (e : ℝ) m j = true then
        logPrimeMeshCell 0 (19 / 96) m j ∩ primeAffineGateRegion historicalUnorderedThirdGateForms
          (P1OriginalHistoricalFifthOwnCubeAffineGates.parentBounds e m j)
      else ∅ := by
  have heq : sourceRegion e chi m omega j =
      P1OriginalHistoricalFifthOwnCubeAffineGates.candidateCell e m omega j := by
    ext t
    constructor
    · rintro ⟨ht, hg⟩
      exact ⟨ht, (P1OriginalHistoricalFifthOwnCubeAffineGates.jointRegion_on_selected_cell
        e chi m omega J5 j hj ht).mp hg⟩
    · rintro ⟨ht, hg⟩
      exact ⟨ht, (P1OriginalHistoricalFifthOwnCubeAffineGates.jointRegion_on_selected_cell
        e chi m omega J5 j hj ht).mpr hg⟩
  rw [heq]
  exact P1OriginalHistoricalFifthOwnCubeAffineGates.candidateCell_eq_if e chi m omega J5 j hj


def positiveCellCorrection (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (N cap : ℕ) (j : Label5 m) : ℝ :=
  ∑ p ∈ (firstExitFrontierTuples 4
      (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
      (roughPrimeUniverse N cap 0 ((N : ℝ) ^ (19 / 96 : ℝ)))).filter
        (fun p => ∀ i, a ≤ actualPrimeTupleLog N p i),
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
        actualPrimeTupleOwnCubeMinus N cap (cap5 j : ℝ) p -
          actualPrimeTupleOwnCubeMinus N cap (old5 e chi m omega J4 cap4 j : ℝ) p else 0)


theorem positiveCellCorrection_eq_box_residual_difference
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ)) (j : Label5 m) :
    positiveCellCorrection e chi m omega a J4 cap4 J5 cap5 N cap j =
      actualPrimeBoxOwnCubeMinusSum 4 N cap a (19 / 96) (cap5 j : ℝ) (sourceRegion e chi m omega j) -
        actualPrimeBoxOwnCubeMinusSum 4 N cap a (19 / 96)
          (old5 e chi m omega J4 cap4 j : ℝ) (sourceRegion e chi m omega j) := by
  unfold positiveCellCorrection
  rw [positive_candidates_weighted_sum e chi m omega a N cap hN hcap j]
  unfold actualPrimeBoxOwnCubeMinusSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  split_ifs <;> ring


#print axioms sourceRegion_eq_if
#print axioms positiveCellCorrection_eq_box_residual_difference
end P1OriginalFifthLimit
end
end ImbalancedChen


namespace ImbalancedChen
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical BigOperators
namespace P1OriginalFifthIntegral
open P1OriginalCoarseFifthContinuation
def truncatedCell (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (j : Label5 m) :
    Set (Fin 5 → ℝ) :=
  logPrimeBox (fun _ => a) (fun _ => (19 / 96 : ℝ)) ∩
    (logPrimeMeshCell 0 (19 / 96) m j ∩
      HistoricalThirdCoarse.P1OriginalCoarseFifth.jointRegion (e : ℝ) chi m omega j)


end P1OriginalFifthIntegral
namespace P1OriginalFifthLimit
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth
theorem truncatedCell_eq_inter_sourceRegion (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (j : Label5 m) :
    P1OriginalFifthIntegral.truncatedCell e chi m omega a j =
      logPrimeBox (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ)) ∩ sourceRegion e chi m omega j := by
  rfl

theorem tendsto_test_cube_IcoBox_affineGates {r : ℕ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (lo hi : Fin 5 → ℝ)
    (L : Fin r → (Fin 5 → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ) (hL : ∀ i, L i ≠ 0)
    (f : (Fin 5 → ℝ) → ℝ)
    (hf : ContinuousOn f (univ.pi (fun _ : Fin 5 => Icc a b))) :
    Tendsto (fun N : ℕ => actualPrimeBoxTestSum N (fun _ : Fin 5 => a) (fun _ => b)
        ((logPrimeBox lo hi ∩ primeAffineGateRegion L c).indicator f)) atTop
      (𝓝 (∫ t in logPrimeBox (fun _ : Fin 5 => a) (fun _ => b) ∩
          (logPrimeBox lo hi ∩ primeAffineGateRegion L c), f t * ∏ i, 1 / t i)) := by
  have hlo : primeAffineGateRegion (primeIcoBoxGateForms L) (primeIcoBoxGateBounds lo hi c) ⊆
      logPrimeBox lo hi ∩ primeAffineGateRegion L c := by
    intro t ht
    obtain ⟨hbox, hg⟩ := (mem_primeIcoBoxStrictGateRegion lo hi L c t).mp ht
    exact ⟨mem_logPrimeBox.mpr (fun i => ⟨(hbox i).1.le, (hbox i).2⟩), hg⟩
  have hhi : ∀ t ∈ logPrimeBox lo hi ∩ primeAffineGateRegion L c,
      ∀ i, primeIcoBoxGateForms L i t ≤ primeIcoBoxGateBounds lo hi c i := by
    intro t ht
    simp only [primeIcoBoxGateForms, primeIcoBoxGateBounds, Fin.forall_fin_add,
      Fin.append_left, Fin.append_right, neg_apply, ContinuousLinearMap.proj_apply, neg_le_neg_iff]
    exact ⟨fun i => (mem_logPrimeBox.mp ht.1 i).1,
      fun i => (mem_logPrimeBox.mp ht.1 i).2.le, fun i => (ht.2 i).le⟩
  exact tendsto_actualPrimeBoxTestSum_cube_affineSandwich ha hab
    (primeIcoBoxGateForms L) (primeIcoBoxGateBounds lo hi c) (primeIcoBoxGateForms_ne_zero L hL)
    (logPrimeBox lo hi ∩ primeAffineGateRegion L c)
    ((measurableSet_logPrimeBox lo hi).inter (measurableSet_primeAffineGateRegion L c)) hlo hhi f hf

/-- Actual prime integration on the original parent cell, retaining the
original first-stop false branch and all seven strict parent rows. -/
theorem tendsto_test_original_sourceRegion
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a) (haRho : a < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5)
    (f : (Fin 5 → ℝ) → ℝ)
    (hf : ContinuousOn f (univ.pi (fun _ : Fin 5 => Icc a (19 / 96 : ℝ)))) :
    Tendsto (fun N : ℕ => actualPrimeBoxTestSum N (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ))
        ((sourceRegion e chi m omega j).indicator f)) atTop
      (𝓝 (∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        f t * ∏ i, 1 / t i)) := by
  simp only [truncatedCell_eq_inter_sourceRegion, sourceRegion_eq_if e chi m omega J5 j hj]
  by_cases hs : P1OriginalHistoricalFifthOwnCubeAffineGates.firstStopCellCheck (e : ℝ) m j = true
  · simp only [if_pos hs]
    exact tendsto_test_cube_IcoBox_affineGates ha haRho
      (logPrimeMeshLo 0 (19 / 96) m j) (logPrimeMeshHi 0 (19 / 96) m j)
      historicalUnorderedThirdGateForms (P1OriginalHistoricalFifthOwnCubeAffineGates.parentBounds e m j)
      historicalUnorderedThirdGateForms_ne_zero f hf
  · simp only [if_neg hs]
    simpa only [Set.indicator_empty, actualPrimeBoxTestSum, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, inter_empty, MeasureTheory.setIntegral_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))


#print axioms tendsto_test_cube_IcoBox_affineGates
#print axioms tendsto_test_original_sourceRegion
end P1OriginalFifthLimit
end
end ImbalancedChen


namespace ImbalancedChen
noncomputable section
open Filter Topology Set MeasureTheory
open MathlibNt.SieveTheory
open scoped Classical BigOperators
def primeTupleMinusProfile {k : ℕ} (lambda : ℝ) (t : Fin (k + 1) → ℝ) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last k)) *
    suzukiContinuousLowerFactor (max 2 ((lambda - ∑ i, t i) / t (Fin.last k)))


theorem continuousOn_primeTupleMinusProfile {k : ℕ} {a b : ℝ}
    (ha : 0 < a) (lambda : ℝ) :
    ContinuousOn (primeTupleMinusProfile (k := k) lambda)
      (Set.univ.pi (fun _ => Set.Icc a b)) := by
  have hlast : Continuous (fun t : Fin (k + 1) → ℝ => t (Fin.last k)) := by fun_prop
  have hsum : Continuous (fun t : Fin (k + 1) → ℝ => ∑ i, t i) := by fun_prop
  have hne : ∀ t ∈ Set.univ.pi (fun _ : Fin (k + 1) => Set.Icc a b),
      t (Fin.last k) ≠ 0 := fun t ht => (ha.trans_le (ht _ (Set.mem_univ _)).1).ne'
  have harg : ContinuousOn (fun t : Fin (k + 1) → ℝ =>
      max 2 ((lambda - ∑ i, t i) / t (Fin.last k)))
      (Set.univ.pi (fun _ => Set.Icc a b)) :=
    continuousOn_const.sup ((continuousOn_const.sub hsum.continuousOn).div
      hlast.continuousOn hne)
  exact (continuousOn_const.div hlast.continuousOn hne).mul
    (continuousOn_suzukiContinuousLowerFactor.comp harg
      (fun t _ => le_max_left (2 : ℝ) ((lambda - ∑ i, t i) / t (Fin.last k))))

theorem primeTupleMinusProfile_of_ownCube {k : ℕ} {lambda : ℝ}
    {t : Fin (k + 1) → ℝ} (ht : 0 < t (Fin.last k))
    (hgate : primeTupleOwnCubeForm t ≤ lambda) :
    primeTupleMinusProfile lambda t =
      (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last k)) *
        suzukiContinuousLowerFactor ((lambda - ∑ i, t i) / t (Fin.last k)) := by
  have hs : 2 ≤ (lambda - ∑ i, t i) / t (Fin.last k) :=
    (le_div_iff₀ ht).mpr (by dsimp [primeTupleOwnCubeForm] at hgate; linarith)
  simp only [primeTupleMinusProfile, max_eq_right hs]


theorem exists_actualPrimeTupleOwnCubeMinus_uniform_threshold
    (k : ℕ) (a b lambda : ℝ) (ha : 0 < a) (eta : ℝ) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ cap : ℕ, (N : ℝ) ^ b ≤ (cap : ℝ) →
      ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k + 1) => a) (fun _ => b),
        |actualPrimeTupleOwnCubeMinus N cap lambda p -
          (if primeTupleOwnCubeForm (actualPrimeTupleLog N p) < lambda then
            primeTupleMinusProfile lambda (actualPrimeTupleLog N p) else 0)| < eta := by
  let C : Set (Fin (k + 1) → ℝ) :=
    Set.univ.pi (fun _ => Set.Icc a b) ∩ {t | primeTupleOwnCubeForm t ≤ lambda}
  let F : (Fin (k + 1) → ℝ) → ℝ × ℝ :=
    fun t => (lambda - ∑ i, t i, t (Fin.last k))
  let T : Set (ℝ × ℝ) := F '' C
  have hform : Continuous (primeTupleOwnCubeForm (k := k)) := by
    unfold primeTupleOwnCubeForm; fun_prop
  have hC : IsCompact C := (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_le hform continuous_const)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hT : IsCompact T := hC.image hF
  have hparam : ∀ q ∈ T, 0 < q.2 ∧ 2 * q.2 ≤ q.1 := by
    rintro q ⟨t, ht, rfl⟩
    refine ⟨ha.trans_le (ht.1 _ (Set.mem_univ _)).1, ?_⟩
    have hh := ht.2
    change (∑ i, t i) + 2 * t (Fin.last k) ≤ lambda at hh
    dsimp [F]
    linarith
  obtain ⟨N₀, hN₀, hbound⟩ :=
    exists_actualSmallRosserMinusDensity_quotient_compact_normalized_threshold
      T hT hparam eta heta
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN hEven cap hcap p hp
  have hN1 : 1 < N := by omega
  have hpi := mem_actualPrimeBoxTuples_iff.mp hp
  have hpos : ∀ i, 0 < p i := fun i => (hpi i).1.pos
  have hdict := actualPrimeTupleOwnCube_iff hN1 p hpos lambda
  by_cases hg : primeTupleOwnCubeForm (actualPrimeTupleLog N p) < lambda
  · have hx := ((mem_actualPrimeBoxTuples_log_iff hN1 _ _ p).mp hp).2
    have ht : actualPrimeTupleLog N p ∈ C :=
      ⟨fun i _ => ⟨(mem_logPrimeBox.mp hx i).1, (mem_logPrimeBox.mp hx i).2.le⟩, hg.le⟩
    have hP : (0 : ℝ) < (∏ i, p i : ℕ) := by
      exact_mod_cast Finset.prod_pos (fun i _ => hpos i)
    have hy : (0 : ℝ) < p (Fin.last k) := by exact_mod_cast hpos (Fin.last k)
    have hparams : actualRosserQuotientParameters (N : ℝ) (∏ i, p i : ℕ)
        (p (Fin.last k) : ℝ) lambda = F (actualPrimeTupleLog N p) := by
      change (lambda - Real.log (∏ i, p i : ℕ) / Real.log (N : ℝ),
          actualPrimeTupleLog N p (Fin.last k)) =
        (lambda - ∑ i, actualPrimeTupleLog N p i, actualPrimeTupleLog N p (Fin.last k))
      rw [actualPrimeTupleLog_sum_prod p hpos]
    have hh := hbound N hN hEven _ _ lambda hP hy
      (by rw [hparams]; exact Set.mem_image_of_mem F ht) cap
      ((hpi (Fin.last k)).2.2.2.le.trans hcap)
    rw [actualPrimeTupleOwnCubeMinus, if_pos (hdict.mpr hg), if_pos hg,
      primeTupleMinusProfile_of_ownCube (ha.trans_le (ht.1 _ (Set.mem_univ _)).1) hg.le]
    simpa only [hparams, F] using hh
  · simp only [actualPrimeTupleOwnCubeMinus, if_neg (mt hdict.mp hg), if_neg hg,
      sub_self, abs_zero]
    exact heta


theorem tendsto_actualPrimeBoxOwnCubeMinus_error
    (k : ℕ) (a b lambda : ℝ) (ha : 0 < a) (hab : a < b)
    (R : Set (Fin (k + 1) → ℝ)) (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ b ≤ (cap N : ℝ)) :
    Tendsto (fun N : ℕ => actualPrimeBoxOwnCubeMinusSum k N (cap N) a b lambda R -
      actualPrimeBoxTestSum N (fun _ : Fin (k + 1) => a) (fun _ => b)
        (fun t => if t ∈ R then
          (if primeTupleOwnCubeForm t < lambda then primeTupleMinusProfile lambda t else 0)
          else 0))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 0) := by
  let l : Filter ℕ := atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}
  let T (N : ℕ) := actualPrimeBoxTuples N (fun _ : Fin (k + 1) => a) (fun _ => b)
  let w (_N : ℕ) (p : Fin (k + 1) → ℕ) := ∏ i, 1 / ((p i : ℝ) - 1)
  let f (N : ℕ) (p : Fin (k + 1) → ℕ) :=
    if actualPrimeTupleLog N p ∈ R then actualPrimeTupleOwnCubeMinus N (cap N) lambda p else 0
  let g (N : ℕ) (p : Fin (k + 1) → ℕ) :=
    if actualPrimeTupleLog N p ∈ R then
      (if primeTupleOwnCubeForm (actualPrimeTupleLog N p) < lambda then
        primeTupleMinusProfile lambda (actualPrimeTupleLog N p) else 0) else 0
  have hmasslimit := (tendsto_actualPrimeBoxMass (fun _ : Fin (k + 1) => a)
    (fun _ => b) (fun _ => ha) (fun _ => hab)).mono_left (show l ≤ atTop from inf_le_left)
  obtain ⟨M, hM, hmass⟩ := exists_eventually_bounded_mass_of_tendsto hmasslimit
  have hw : ∀ᶠ N in l, ∀ p ∈ T N, 0 ≤ w N p :=
    Filter.Eventually.of_forall (fun _ _ hp => actualPrimeBoxWeight_nonneg hp)
  have hfg : ∀ eta > 0, ∀ᶠ N in l, ∀ p ∈ T N, |f N p - g N p| < eta := by
    intro eta heta
    obtain ⟨N₀, _hN₀, hbound⟩ := exists_actualPrimeTupleOwnCubeMinus_uniform_threshold
      k a b lambda ha eta heta
    have hNat : ∀ᶠ N in l, N₀ ≤ N :=
      (eventually_ge_atTop N₀).filter_mono inf_le_left
    have hEven : ∀ᶠ N in l, 0 < N ∧ Even N :=
      Filter.Eventually.filter_mono inf_le_right (by simp)
    filter_upwards [hNat, hEven, hcap] with N hN hE hc p hp
    dsimp [f, g]
    by_cases hR : actualPrimeTupleLog N p ∈ R
    · simpa only [if_pos hR] using hbound N hN hE.2 (cap N) hc p hp
    · simpa only [if_neg hR, sub_self, abs_zero] using heta
  exact tendsto_nonneg_weighted_sum_sub_zero_of_uniform T w f g M hM hw hmass hfg

#print axioms exists_actualSmallRosserMinusDensity_quotient_compact_normalized_threshold
#print axioms exists_actualPrimeTupleOwnCubeMinus_uniform_threshold
#print axioms tendsto_actualPrimeBoxOwnCubeMinus_error
end
end ImbalancedChen


namespace ImbalancedChen
noncomputable section
open Filter Topology Set MeasureTheory
open MathlibNt.SieveTheory
open scoped Classical BigOperators
def primeOwnCubeGatedProfile {k : ℕ} (lambda : ℝ) (t : Fin (k + 1) → ℝ) : ℝ :=
  if primeTupleOwnCubeForm t < lambda then primeTupleMinusProfile lambda t else 0


theorem p1PrimeTupleMinusProfile_eq_lowerFactor {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    primeTupleMinusProfile lambda t =
      4 * actualExtendedThirdLowerFactor
        ((lambda - ∑ i, t i) / t (Fin.last k)) / t (Fin.last k) := by
  unfold primeTupleMinusProfile actualExtendedThirdLowerFactor thirdTailLowerFactor
  rw [Real.exp_neg]
  field_simp [ne_of_gt ht, ne_of_gt (Real.exp_pos Real.eulerMascheroniConstant)]
  <;> ring


theorem p1PrimeOwnCubeGatedProfile_eq_profile {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    primeOwnCubeGatedProfile lambda t = primeTupleMinusProfile lambda t := by
  unfold primeOwnCubeGatedProfile
  split_ifs with hg
  · rfl
  · have hratio : (lambda - ∑ i, t i) / t (Fin.last k) ≤ 2 := by
      apply (div_le_iff₀ ht).mpr
      have hh : lambda ≤ primeTupleOwnCubeForm t := le_of_not_gt hg
      unfold primeTupleOwnCubeForm at hh
      linarith
    rw [p1PrimeTupleMinusProfile_eq_lowerFactor lambda t ht,
      actualExtendedThirdLowerFactor_of_le_two hratio, mul_zero, zero_div]


namespace P1OriginalFifthIntegral
open P1OriginalCoarseFifthContinuation
theorem truncatedCell_subset_closedBox (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (j : Label5 m) :
    truncatedCell e chi m omega a j ⊆ univ.pi (fun _ : Fin 5 => Icc a (19 / 96 : ℝ)) := by
  intro t ht i _
  exact ⟨(mem_logPrimeBox.mp ht.1 i).1, (mem_logPrimeBox.mp ht.1 i).2.le⟩


theorem continuousOn_gatedProfile {a b : ℝ} (ha : 0 < a) (lambda : ℝ) :
    ContinuousOn (primeOwnCubeGatedProfile (k := 4) lambda)
      (univ.pi (fun _ : Fin 5 => Icc a b)) := by
  apply (continuousOn_primeTupleMinusProfile ha lambda).congr
  intro t ht
  exact p1PrimeOwnCubeGatedProfile_eq_profile lambda t
    (ha.trans_le (ht _ (mem_univ _)).1)


def reciprocalWeight (t : Fin 5 → ℝ) : ℝ := ∏ i, 1 / t i

theorem continuousOn_reciprocalWeight {a b : ℝ} (ha : 0 < a) :
    ContinuousOn reciprocalWeight (univ.pi (fun _ : Fin 5 => Icc a b)) := by
  unfold reciprocalWeight
  apply continuousOn_finsetProd Finset.univ
  intro i _
  exact continuousOn_const.div (continuous_apply i).continuousOn
    (fun t ht => (ha.trans_le (ht i (mem_univ _)).1).ne')

/-- Both original level-dependent strict own-cube indicators stay visible. -/
def cellKernel (old new : ℝ) (t : Fin 5 → ℝ) : ℝ :=
  (primeOwnCubeGatedProfile new t - primeOwnCubeGatedProfile old t) * reciprocalWeight t


theorem integrableOn_gatedWeightedProfile (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    {a : ℝ} (ha : 0 < a) (j : Label5 m) (lambda : ℝ) :
    IntegrableOn (fun t => primeOwnCubeGatedProfile lambda t * reciprocalWeight t)
      (truncatedCell e chi m omega a j) :=
  (((continuousOn_gatedProfile ha lambda).mul
    (continuousOn_reciprocalWeight ha)).integrableOn_compact
      (isCompact_univ_pi (fun _ => isCompact_Icc))).mono_set
        (truncatedCell_subset_closedBox e chi m omega a j)

def cellIntegral (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (cap5 : Label5 m → ℚ) (j : Label5 m) : ℝ :=
  ∫ t in truncatedCell e chi m omega a j,
    cellKernel (old5 e chi m omega J4 cap4 j : ℝ) (cap5 j : ℝ) t

def selectedIntegral (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5, cellIntegral e chi m omega a J4 cap4 cap5 j


theorem cellIntegral_eq_gated_difference (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    {a : ℝ} (ha : 0 < a) (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (cap5 : Label5 m → ℚ) (j : Label5 m) :
    cellIntegral e chi m omega a J4 cap4 cap5 j =
      (∫ t in truncatedCell e chi m omega a j,
        primeOwnCubeGatedProfile (cap5 j : ℝ) t * reciprocalWeight t) -
      ∫ t in truncatedCell e chi m omega a j,
        primeOwnCubeGatedProfile (old5 e chi m omega J4 cap4 j : ℝ) t * reciprocalWeight t := by
  unfold cellIntegral cellKernel
  simp_rw [sub_mul]
  exact integral_sub (integrableOn_gatedWeightedProfile e chi m omega ha j _)
    (integrableOn_gatedWeightedProfile e chi m omega ha j _)


#print axioms continuousOn_gatedProfile
#print axioms cellIntegral_eq_gated_difference
end P1OriginalFifthIntegral
namespace P1OriginalFifthLimit
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth
theorem tendsto_original_box_ownCubeMinus
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a) (haRho : a < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5)
    (lambda : ℝ) (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N : ℕ => actualPrimeBoxOwnCubeMinusSum 4 N (cap N) a (19 / 96) lambda
        (sourceRegion e chi m omega j))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        primeOwnCubeGatedProfile lambda t * ∏ i, 1 / t i)) := by
  have herror := tendsto_actualPrimeBoxOwnCubeMinus_error 4 a (19 / 96) lambda ha haRho
    (sourceRegion e chi m omega j) cap hcap
  change Tendsto (fun N : ℕ => actualPrimeBoxOwnCubeMinusSum 4 N (cap N) a (19 / 96) lambda
      (sourceRegion e chi m omega j) - actualPrimeBoxTestSum N (fun _ : Fin 5 => a)
      (fun _ => (19 / 96 : ℝ)) ((sourceRegion e chi m omega j).indicator (primeOwnCubeGatedProfile lambda)))
    _ (𝓝 0) at herror
  have hfixed := (tendsto_test_original_sourceRegion e chi m omega a ha haRho J5 j hj
    (primeOwnCubeGatedProfile lambda) (P1OriginalFifthIntegral.continuousOn_gatedProfile ha lambda)).mono_left
      (show (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) ≤ atTop from inf_le_left)
  have hh := herror.add hfixed
  simpa only [sub_add_cancel, zero_add] using hh


theorem tendsto_positiveCellCorrection
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a) (haRho : a < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5) (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N : ℕ => positiveCellCorrection e chi m omega a J4 cap4 J5 cap5 N (cap N) j)
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (P1OriginalFifthIntegral.cellIntegral e chi m omega a J4 cap4 cap5 j)) := by
  have hnew := tendsto_original_box_ownCubeMinus e chi m omega a ha haRho J5 j hj (cap5 j : ℝ) cap hcap
  have hold := tendsto_original_box_ownCubeMinus e chi m omega a ha haRho J5 j hj
    (old5 e chi m omega J4 cap4 j : ℝ) cap hcap
  have hlim := hnew.sub hold
  have hcell := P1OriginalFifthIntegral.cellIntegral_eq_gated_difference e chi m omega ha J4 cap4 cap5 j
  dsimp only [P1OriginalFifthIntegral.reciprocalWeight] at hcell
  rw [← hcell] at hlim
  apply hlim.congr'
  have hlarge : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}, 1 < N :=
    (eventually_gt_atTop 1).filter_mono inf_le_left
  filter_upwards [hlarge, hcap] with N hN hc
  exact (positiveCellCorrection_eq_box_residual_difference e chi m omega a J4 cap4 J5 cap5 N (cap N) hN hc j).symm


#print axioms tendsto_original_box_ownCubeMinus
#print axioms tendsto_positiveCellCorrection
end P1OriginalFifthLimit
end
end ImbalancedChen


namespace ImbalancedChen
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical BigOperators List
namespace P1OriginalCoarseFifthContinuation
theorem effectiveExponent5Q_outside (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N : ℝ) (pre : List ℕ)
    (hout : ∀ j ∈ selectedFifthCells e chi m omega J5,
      primeHistoryLogCoordinates N 5 pre ∉ logPrimeMeshCell 0 (19 / 96) m j) :
    effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 N pre =
      P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 N
        (rosserAncestor 4 pre) := by
  have hout' : ∀ j ∈ selectedFifthCells e chi m omega J5,
      primeHistoryLogCoordinates N 5 pre ∉
        logPrimeMeshCell ((0 : ℚ) : ℝ) ((19 / 96 : ℚ) : ℝ) m j := by
    simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using hout
  unfold effectiveExponent5Q
  split_ifs
  · exact historicalPrefixLookup_outside 0 (19 / 96) m _ _ _ _ hout'
  · rfl


end P1OriginalCoarseFifthContinuation
namespace P1OriginalCoarseFifthResidual
open P1OriginalCoarseFifthContinuation
def coarseCellPrimeCorrection (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (z : ℝ) (j : Label5 m) : ℝ :=
  ∑ p ∈ firstExitFrontierTuples 4
      (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
      (roughPrimeUniverse N cap 0 z),
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
        coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap p else 0)


theorem coarseTupleOwnCubeDifference_outside (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (p : Fin 5 → ℕ)
    (hout : ∀ j ∈ selectedFifthCells e chi m omega J5,
      actualPrimeTupleLog N p ∉ logPrimeMeshCell 0 (19 / 96) m j) :
    coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap p = 0 := by
  unfold coarseTupleOwnCubeDifference
  rw [effectiveExponent5Q_outside e chi m omega J4 cap4 J5 cap5 (N : ℝ) (tupleHistory p)
    (by simpa only [tupleHistory_log] using hout), sub_self]


theorem coarseTupleOwnCubeDifference_eq_cell_indicators
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (p : Fin 5 → ℕ) :
    coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap p =
      ∑ j ∈ selectedFifthCells e chi m omega J5,
        if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
          coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap p else 0 := by
  by_cases hex : ∃ j ∈ selectedFifthCells e chi m omega J5,
      actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j
  · obtain ⟨j, hj, ht⟩ := hex
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [if_pos ht]
    · intro q _hq hqj
      apply if_neg
      intro htq
      exact hqj (logPrimeMeshCell_unique (by norm_num : (0 : ℝ) ≤ 19 / 96) htq ht)
  · have hout : ∀ j ∈ selectedFifthCells e chi m omega J5,
        actualPrimeTupleLog N p ∉ logPrimeMeshCell 0 (19 / 96) m j := by
      simpa only [not_exists, not_and] using hex
    rw [coarseTupleOwnCubeDifference_outside e chi m omega J4 cap4 J5 cap5 N cap p hout]
    symm
    exact Finset.sum_eq_zero (fun j hj => if_neg (hout j hj))

/-- Complete next-candidate reindexing; the old own cube never filters
this carrier, including candidates admitted only at the new level. -/
theorem actualSaving_eq_tupleSum (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (z : ℝ) :
    actualHistoricalFifthSaving (HistoricalThirdCoarse.initialPolicy (e : ℝ) m (N : ℝ))
        (HistoricalThirdCoarse.rawLevel (e : ℝ) chi m omega (N : ℝ))
        (P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ))
        (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) N cap z *
          Real.log (N : ℝ) / singularSeries N =
      ∑ p ∈ firstExitFrontierTuples 4
          (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
          (roughPrimeUniverse N cap 0 z),
        (∏ i, 1 / ((p i : ℝ) - 1)) *
          coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap p := by
  let base := HistoricalThirdCoarse.initialPolicy (e : ℝ) m (N : ℝ)
  let parent := HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ)
  let h (q : ℕ) := 1 / ((q : ℝ) - 1)
  let states := firstExitDepthFrontier 4 parent h [] true 1 (roughPrimeUniverse N cap 0 z)
  let candidates (s : FirstExitDepthState ℕ) :=
    firstExitNextSelectionCandidates h s.selectedPrefix s.positive s.mass s.remaining
  let residual (history : List ℕ) :=
    actualOwnCubeGatedMinusDensity N cap
        (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) history -
      actualOwnCubeGatedMinusDensity N cap
        (fun pre => P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ)
          (rosserAncestor 4 pre)) history
  have hn : actualHistoricalFifthSaving base
      (HistoricalThirdCoarse.rawLevel (e : ℝ) chi m omega (N : ℝ))
      (P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ))
      (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) N cap z *
      Real.log (N : ℝ) / singularSeries N =
      (states.map (fun s => ((candidates s).map (fun c =>
        (c.selectedPrefix.map h).prod * residual c.selectedPrefix *
          (Real.log (N : ℝ) / singularSeries N))).sum)).sum := by
    simp only [List.sum_map_mul_right]
    change _ * Real.log (N : ℝ) / singularSeries N =
      actualHistoricalFifthSaving base
        (HistoricalThirdCoarse.rawLevel (e : ℝ) chi m omega (N : ℝ))
        (P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ))
        (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) N cap z *
        (Real.log (N : ℝ) / singularSeries N)
    ring
  rw [hn]
  have heq : (states.map (fun s => ((candidates s).map (fun c =>
      (c.selectedPrefix.map h).prod * residual c.selectedPrefix *
        (Real.log (N : ℝ) / singularSeries N))).sum)).sum =
      (states.map (fun s => ((candidates s).map (fun c => (c.selectedPrefix.map h).prod *
        coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap
          (primeHistoryTuple 5 c.selectedPrefix))).sum)).sum := by
    congr 1
    apply List.map_congr_left
    intro s hs
    congr 1
    apply List.map_congr_left
    intro c hc
    have hlen := (actualPrimeNextSelection_geometry 4 parent N cap z s hs c hc).1
    rw [coarseTupleOwnCubeDifference_history e chi m omega J4 cap4 J5 cap5 N cap _ hlen]
    dsimp [h, residual]
    ring
  rw [heq]
  exact actualPrimeFrontier_candidates_weighted_sum_eq_tuple_sum 4 parent h N cap 0 z
    (coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap)

theorem actualSaving_eq_cells (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (z : ℝ) :
    actualHistoricalFifthSaving (HistoricalThirdCoarse.initialPolicy (e : ℝ) m (N : ℝ))
        (HistoricalThirdCoarse.rawLevel (e : ℝ) chi m omega (N : ℝ))
        (P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ))
        (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) N cap z *
          Real.log (N : ℝ) / singularSeries N =
      ∑ j ∈ selectedFifthCells e chi m omega J5,
        coarseCellPrimeCorrection e chi m omega J4 cap4 J5 cap5 N cap z j := by
  rw [actualSaving_eq_tupleSum]
  calc
    _ = ∑ p ∈ firstExitFrontierTuples 4
        (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
        (roughPrimeUniverse N cap 0 z),
        (∏ i, 1 / ((p i : ℝ) - 1)) *
          ∑ j ∈ selectedFifthCells e chi m omega J5,
            if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
              coarseTupleOwnCubeDifference e chi m omega J4 cap4 J5 cap5 N cap p else 0 := by
      apply Finset.sum_congr rfl
      intro p _hp
      exact congrArg (fun x : ℝ => (∏ i, 1 / ((p i : ℝ) - 1)) * x)
        (coarseTupleOwnCubeDifference_eq_cell_indicators e chi m omega J4 cap4 J5 cap5 N cap p)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      rfl


theorem cellCorrection_eq_capResidualSum (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1 < N) (z : ℝ) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5) :
    coarseCellPrimeCorrection e chi m omega J4 cap4 J5 cap5 N cap z j =
      ∑ p ∈ firstExitFrontierTuples 4
          (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
          (roughPrimeUniverse N cap 0 z),
        (∏ i, 1 / ((p i : ℝ) - 1)) *
          (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
            actualPrimeTupleOwnCubeMinus N cap (cap5 j : ℝ) p -
              actualPrimeTupleOwnCubeMinus N cap (old5 e chi m omega J4 cap4 j : ℝ) p else 0) := by
  unfold coarseCellPrimeCorrection
  apply Finset.sum_congr rfl
  intro p hp
  by_cases ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j
  · rw [if_pos ht, if_pos ht,
      coarseTupleOwnCubeDifference_on_cell e chi m omega J4 cap4 J5 cap5 N cap hN p
        (candidateTuple_pos e chi m omega N cap z p hp) j hj ht]
  · rw [if_neg ht, if_neg ht]


theorem cellCorrection_eq_positiveTruncation_add_smallRemainder
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (N cap : ℕ) (hN : 1 < N) (z a : ℝ) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5) :
    coarseCellPrimeCorrection e chi m omega J4 cap4 J5 cap5 N cap z j =
      (∑ p ∈ (firstExitFrontierTuples 4
          (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
          (roughPrimeUniverse N cap 0 z)).filter
            (fun p => ∀ i, a ≤ actualPrimeTupleLog N p i),
        (∏ i, 1 / ((p i : ℝ) - 1)) *
          (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
            actualPrimeTupleOwnCubeMinus N cap (cap5 j : ℝ) p -
              actualPrimeTupleOwnCubeMinus N cap (old5 e chi m omega J4 cap4 j : ℝ) p else 0)) +
      ∑ p ∈ (firstExitFrontierTuples 4
          (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
          (roughPrimeUniverse N cap 0 z)).filter
            (fun p => ∃ i, actualPrimeTupleLog N p i < a),
        (∏ i, 1 / ((p i : ℝ) - 1)) *
          (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j then
            actualPrimeTupleOwnCubeMinus N cap (cap5 j : ℝ) p -
              actualPrimeTupleOwnCubeMinus N cap (old5 e chi m omega J4 cap4 j : ℝ) p else 0) := by
  rw [cellCorrection_eq_capResidualSum e chi m omega J4 cap4 J5 cap5 N cap hN z j hj]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hlarge : ∀ i, a ≤ actualPrimeTupleLog N p i
  · have hsmall : ¬∃ i, actualPrimeTupleLog N p i < a := by
      rintro ⟨i, hi⟩
      exact not_lt_of_ge (hlarge i) hi
    rw [if_pos hlarge, if_neg hsmall, add_zero]
  · have hsmall : ∃ i, actualPrimeTupleLog N p i < a := by
      simpa only [not_forall, not_le] using hlarge
    rw [if_neg hlarge, if_pos hsmall, zero_add]


#print axioms actualSaving_eq_cells
#print axioms cellCorrection_eq_positiveTruncation_add_smallRemainder
end P1OriginalCoarseFifthResidual
namespace P1OriginalFifthLimit
open P1OriginalCoarseFifthContinuation HistoricalThirdCoarse.P1OriginalCoarseFifth
def positiveCorrection (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (N cap : ℕ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    positiveCellCorrection e chi m omega a J4 cap4 J5 cap5 N cap j


theorem actualSaving_eq_positive_add_smallRemainder
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (N cap : ℕ) (hN : 1 < N) :
    actualHistoricalFifthSaving (HistoricalThirdCoarse.initialPolicy (e : ℝ) m (N : ℝ))
        (HistoricalThirdCoarse.rawLevel (e : ℝ) chi m omega (N : ℝ))
        (P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ))
        (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) N cap ((N : ℝ) ^ (19 / 96 : ℝ)) *
          Real.log (N : ℝ) / singularSeries N =
      positiveCorrection e chi m omega a J4 cap4 J5 cap5 N cap +
        smallRemainder e chi m omega a J4 cap4 J5 cap5 N cap := by
  rw [P1OriginalCoarseFifthResidual.actualSaving_eq_cells]
  unfold positiveCorrection smallRemainder
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact P1OriginalCoarseFifthResidual.cellCorrection_eq_positiveTruncation_add_smallRemainder
    e chi m omega J4 cap4 J5 cap5 N cap hN ((N : ℝ) ^ (19 / 96 : ℝ)) a j hj


theorem tendsto_positiveCorrection
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a) (haRho : a < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N : ℕ => positiveCorrection e chi m omega a J4 cap4 J5 cap5 N (cap N))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (P1OriginalFifthIntegral.selectedIntegral e chi m omega a J4 cap4 J5 cap5)) := by
  exact tendsto_finsetSum (selectedFifthCells e chi m omega J5) (fun j hj =>
    tendsto_positiveCellCorrection e chi m omega a ha haRho J4 cap4 J5 cap5 j hj cap hcap)

theorem tendsto_actualSaving_sub_smallRemainder
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a) (haRho : a < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N : ℕ => actualHistoricalFifthSaving
        (HistoricalThirdCoarse.initialPolicy (e : ℝ) m (N : ℝ))
        (HistoricalThirdCoarse.rawLevel (e : ℝ) chi m omega (N : ℝ))
        (P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ))
        (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ)) N (cap N) ((N : ℝ) ^ (19 / 96 : ℝ)) *
          Real.log (N : ℝ) / singularSeries N - smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (P1OriginalFifthIntegral.selectedIntegral e chi m omega a J4 cap4 J5 cap5)) := by
  apply (tendsto_positiveCorrection e chi m omega a ha haRho J4 cap4 J5 cap5 cap hcap).congr'
  have hlarge : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}, 1 < N :=
    (eventually_gt_atTop 1).filter_mono inf_le_left
  filter_upwards [hlarge] with N hN
  rw [actualSaving_eq_positive_add_smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N) hN]
  ring


#print axioms tendsto_positiveCorrection
#print axioms actualSaving_eq_positive_add_smallRemainder
#print axioms tendsto_actualSaving_sub_smallRemainder
end P1OriginalFifthLimit
end
end ImbalancedChen


namespace ImbalancedChen.P1OriginalFifthZeroCutoffLimit
noncomputable section
open Filter Topology Set
open scoped Classical BigOperators
open P1OriginalCoarseFifthContinuation P1OriginalFifthIntegral
open P1OriginalFifthMovingScaleLimit P1OriginalFifthUniformSmallRemainder

private theorem evenTargets_nonempty : NeBot evenTargets := by
  have hd : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have he : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop
      (Filter.principal {N : ℕ | 0 < N ∧ Even N}) := by
    apply tendsto_principal.2
    exact Eventually.of_forall (fun n => ⟨by omega, ⟨n + 1, by omega⟩⟩)
  exact (tendsto_inf.2 ⟨hd, he⟩).neBot

def normalizedActualSaving (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (N cap : ℕ) : ℝ :=
  actualHistoricalFifthSaving
    (HistoricalThirdCoarse.initialPolicy (e : ℝ) m (N : ℝ))
    (HistoricalThirdCoarse.rawLevel (e : ℝ) chi m omega (N : ℝ))
    (P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ))
    (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ))
    N cap ((N : ℝ) ^ (19 / 96 : ℝ)) * Real.log (N : ℝ) / singularSeries N

theorem exists_cutoff_difference_le
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    ∃ D : ℝ, 0 < D ∧ ∀ a b : ℝ,
      0 < a → a < min (19 / 96 : ℝ) (omega / 6) →
      0 < b → b < min (19 / 96 : ℝ) (omega / 6) →
      |selectedIntegral e chi m omega a J4 cap4 J5 cap5 -
        selectedIntegral e chi m omega b J4 cap4 J5 cap5| ≤ D * (a + b) := by
  obtain ⟨D, hD, hbound⟩ := exists_eventually_smallRemainder_abs_le_linear
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45
  refine ⟨D, hD, ?_⟩
  intro a b ha hamax hb hbmax
  letI : NeBot evenTargets := evenTargets_nonempty
  let cap : ℕ → ℕ := fun N => Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ))
  have hc : ∀ᶠ N : ℕ in evenTargets,
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ) :=
    Eventually.of_forall (fun N => Nat.le_ceil _)
  have hla := P1OriginalFifthLimit.tendsto_actualSaving_sub_smallRemainder
    e chi m omega a ha (hamax.trans_le (min_le_left _ _)) J4 cap4 J5 cap5 cap hc
  have hlb := P1OriginalFifthLimit.tendsto_actualSaving_sub_smallRemainder
    e chi m omega b hb (hbmax.trans_le (min_le_left _ _)) J4 cap4 J5 cap5 cap hc
  have hlim : Tendsto (fun N : ℕ =>
      P1OriginalFifthLimit.smallRemainder e chi m omega b J4 cap4 J5 cap5 N (cap N) -
      P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N))
      evenTargets (𝓝 (selectedIntegral e chi m omega a J4 cap4 J5 cap5 -
        selectedIntegral e chi m omega b J4 cap4 J5 cap5)) := by
    convert hla.sub hlb using 1
    funext N
    ring
  have hpair : ∀ᶠ N : ℕ in evenTargets,
      |P1OriginalFifthLimit.smallRemainder e chi m omega b J4 cap4 J5 cap5 N (cap N) -
        P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)| ≤
        D * (a + b) := by
    filter_upwards [hbound a ha hamax.le cap hc, hbound b hb hbmax.le cap hc]
      with N hA hB
    exact (abs_sub _ _).trans (by linarith)
  exact le_of_tendsto hlim.abs hpair

theorem cauchy_selectedIntegral_at_zero
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    Cauchy (Filter.map (fun a : ℝ => selectedIntegral e chi m omega a J4 cap4 J5 cap5)
      (𝓝[Ioi 0] (0 : ℝ))) := by
  obtain ⟨D, hD, hbound⟩ := exists_cutoff_difference_le
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45
  let I : ℝ → ℝ := fun a => selectedIntegral e chi m omega a J4 cap4 J5 cap5
  let mu : ℝ := min (19 / 96 : ℝ) (omega / 6)
  have hmu : 0 < mu := lt_min (by norm_num) (by positivity)
  apply Metric.cauchy_iff.2
  refine ⟨inferInstance, ?_⟩
  intro epsilon hepsilon
  let delta := min mu (epsilon / (2 * D))
  have hdelta : 0 < delta := lt_min hmu (by positivity)
  refine ⟨I '' Ioo 0 delta, ?_, ?_⟩
  · apply Filter.mem_map.2
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ a : ℝ in 𝓝[Ioi 0] (0 : ℝ), a < delta from
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hdelta))] with a ha haD
    exact ⟨a, ⟨ha, haD⟩, rfl⟩
  · intro x hx y hy
    obtain ⟨a, ⟨ha, had⟩, rfl⟩ := hx
    obtain ⟨b, ⟨hb, hbd⟩, rfl⟩ := hy
    have hamu : a < mu := had.trans_le (min_le_left _ _)
    have hbmu : b < mu := hbd.trans_le (min_le_left _ _)
    have hA := (lt_div_iff₀ (show 0 < 2 * D by positivity)).mp
      (had.trans_le (min_le_right _ _))
    have hB := (lt_div_iff₀ (show 0 < 2 * D by positivity)).mp
      (hbd.trans_le (min_le_right _ _))
    rw [Real.dist_eq]
    exact (hbound a b ha hamu hb hbmu).trans_lt (by nlinarith)

theorem exists_selectedIntegral_zero_cutoff_limit
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    ∃ L : ℝ, Tendsto (fun a : ℝ => selectedIntegral e chi m omega a J4 cap4 J5 cap5)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 L) :=
  cauchy_map_iff_exists_tendsto.1 (cauchy_selectedIntegral_at_zero
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45)


end
end ImbalancedChen.P1OriginalFifthZeroCutoffLimit
#print axioms ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_cutoff_difference_le
#print axioms ImbalancedChen.P1OriginalFifthZeroCutoffLimit.cauchy_selectedIntegral_at_zero
#print axioms ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_selectedIntegral_zero_cutoff_limit
```

## Actual output
```text
REPLAY=/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean
d31d653be3d38e8a23fe3b2fbbbd17669cec93aa924f77e37c1b3d3521147f8d  /workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean
239294 /workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:321:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:360:6: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:384:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:384:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:544:8: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:530:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:544:8: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exp_inverse_div_le_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualEuler_normalized_logCoordinate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_normalizedTailPair_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualMinus_normalized_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.eventually_log_four_lt_movingCutoff_mul_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.eventually_middle_physical_parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_eventually_actualMinus_middle_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.exists_actualSmallEulerProduct_le_singularSeries_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.actualSmallRosserMinusDensity_ratio_le_selected_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.actualMinus_sub_eq_deficit_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.lowerDeficit_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.abs_actualMinus_sub_le_deficits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.actualMinus_sub_le_old_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_pair_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.tailEnvelope_le_uniform_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.movingCutoff_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.eventually_moving_scale_budgets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.exists_actualT_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.root_covers_actual_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.actual_suzuki_cutoff_all_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.actual_suzukiVProduct_eq_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.exists_actual_goldbachT_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.lowerDeficit_eq_actualT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_deficit_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:685:62: warning: This simp argument is unused:
  and_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [FirstExitValidSelection, policy_even, thirdHistory]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:772:26: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.exists_eventually_cellDifference_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1ActualTuple.parent_two_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth.original_parent_valid_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth.rawLevel_on_fifth_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth.mem_candidates_iff_log_on_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseContinuation.h34Check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.old5_ge_original_third_of_h34Check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalSmallCoordinate.actual_quotient_gt_rpow_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.actualPrimeTupleOwnCube_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1234:61: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1234:61: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1450:48: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1450:60: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1457:67: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.owner_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.shellBin_subset_prime_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.penultimate_mass_le_linear_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.exists_uniform_original_shell_quadratic_bin_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.roughPrime_eulerProduct_le_inverseProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.actualPrimeBoxMass_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.P1OriginalFourthMovingPrimeIntervalBound.exists_uniform_reciprocal_interval_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFourthMovingPrimeIntervalBound.actualPrimeReciprocalMass_le_moving_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFourthMovingPrimeIntervalBound.weighted_last_prime_interval_le_terms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1617:32: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.shellMoment_eq_occupied_bin_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.occupied_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.occupied_lower_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.reciprocal_square_sum_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.finite_index_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.exists_uniform_original_middle_shell_moment_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1713:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1713:6: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.moving_index_error_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.eventually_moving_shell_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.scalarShellBudget_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.eventually_scalarShellBudget_le_five_a' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.exists_original_moving_middle_shell_quadratic_Oa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1919:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:1919:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.harmonicFactor_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.exp_neg_movingBudget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.eventually_normalizedMovingMajorant_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.normalizedMovingMajorant_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthPositiveStratumMass.stratumSelectedMass_le_card_mul_primeBoxMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.terminalPrimeMass_le_moving_harmonic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseFifthContinuation.inherited_fourth_on_selected_fifth_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseFifthContinuation.effectiveExponent5Q_on_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.sourceBudget_of_log_cutoff_and_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.original_selected_legal_uniform_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2536:5: warning: Variable name `J5` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _J5

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_originalDifference_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthWeightedSourceReduction.smallRemainder_eq_weighted_actual_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthEnvelopeTerminalReduction.weightedEnvelopeSum_eq_terminalEnvelopeSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2962:5: warning: Variable name `homega` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _homega

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2962:26: warning: Variable name `ha` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _ha

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2963:5: warning: Variable name `hT` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hT

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2963:18: warning: Variable name `haT` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _haT

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2966:5: warning: Variable name `h45` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h45

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2967:5: warning: Variable name `h34` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h34

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2970:17: warning: Variable name `hN` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hN

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2970:30: warning: Variable name `hEven` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hEven

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2971:5: warning: Variable name `hcap` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hcap

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2972:5: warning: Variable name `hbudget` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hbudget

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:2973:5: warning: Variable name `hlog` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hlog

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.sourceEnvelope_le_uniform_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.terminalEnvelopeSum_le_moving_exp_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.exists_original_smallRemainder_moving_exp_harmonic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.original_smallRemainder_movingCutoff_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.original_smallRemainder_movingCutoff_tendsto_zero_of_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:3293:25: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthMiddleShellRemainderSplit.smallRemainder_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellRemainderSplit.normalized_signedShell_le_sum_quadraticMoments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.exists_eventually_smallRemainder_abs_le_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:3445:2: warning: Try this: 
  letI̵

The goal is a proposition, so `let` is preferred over `letI`.
The difference between `let` and `letI` is that `letI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.exists_smallRemainder_limsup_le_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.smallRemainder_limsup_cutoff_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.tendsto_smallRemainder_limsup_cutoff_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalHistoricalFifthOwnCubeAffineGates.truncated_candidates_filter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.positive_candidates_weighted_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:3653:58: warning: This simp argument is unused:
  and_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [jointRegion, currentExponent, activeRegion, hr]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'ImbalancedChen.P1OriginalHistoricalFifthOwnCubeAffineGates.candidateCell_eq_if' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:3777:5: warning: Variable name `J5` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _J5

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'ImbalancedChen.P1OriginalFifthLimit.sourceRegion_eq_if' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.positiveCellCorrection_eq_box_residual_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_test_cube_IcoBox_affineGates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_test_original_sourceRegion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.exists_actualSmallRosserMinusDensity_quotient_compact_normalized_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.exists_actualPrimeTupleOwnCubeMinus_uniform_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.tendsto_actualPrimeBoxOwnCubeMinus_error' depends on axioms: [propext, Classical.choice, Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:4053:2: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthIntegral.continuousOn_gatedProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthIntegral.cellIntegral_eq_gated_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_original_box_ownCubeMinus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_positiveCellCorrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseFifthResidual.actualSaving_eq_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseFifthResidual.cellCorrection_eq_positiveTruncation_add_smallRemainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_positiveCorrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.actualSaving_eq_positive_add_smallRemainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_actualSaving_sub_smallRemainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-zero-cutoff-20261210.1L2ieZ/ZeroCutoff.lean:4550:2: warning: Try this: 
  letI̵

The goal is a proposition, so `let` is preferred over `letI`.
The difference between `let` and `letI` is that `letI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_cutoff_difference_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.cauchy_selectedIntegral_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_selectedIntegral_zero_cutoff_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Terminal delta
Actual positive-cutoff mean provider and three original zero-cutoff theorems successfully re-elaborated: exists_cutoff_difference_le, cauchy_selectedIntegral_at_zero, exists_selectedIntegral_zero_cutoff_limit. Cutoff difference <= D*(a+b) with original admissible conditions; Cauchy and real limit exist. No identification of coarse selected integral with corrected variable-old source. No new F/S1 closure or numerical coverage. Next: actual original full-cell integrability (and original full integral limit identification where needed by actual consumer), prefer reuse actual proved source over conditional replay. Do not expand scope. G3 remains OPEN.
