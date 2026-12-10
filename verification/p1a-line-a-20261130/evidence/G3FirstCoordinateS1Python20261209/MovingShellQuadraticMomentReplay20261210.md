# G3 S1 moving shell quadratic moment replay — 2026-12-10

Status: ISOLATED_ACTUAL_PROVIDER_REPLAY_PASS. Not full module or root acceptance. Complete transitive imported-object provenance and independent leanchecker replay remain open.

Base ed451a0fbcefbaf8620266b3b54541b5269cb818. Reused historical ActualRepair.lean /workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean, SHA256 f731b88e566144a9faa668aa32ce10cbcf9b2bf419202eb68bf5ec02b4406114, 96808 bytes. Task d17d90937d354b79a019f898ecb59437 matched five exact current source declarations (statement + proof): exists_original_moving_middle_shell_quadratic_Oa, eventually_moving_shell_endpoint, eventually_scalarShellBudget_le_five_a (moving source blob c7406b865bd29d5094430a933f94378ff6057c2b); exists_uniform_original_middle_shell_moment_bound (finite source d127b40fc3dd25b3735f7e1a4e2809f8a644082b); exists_uniform_original_shell_quadratic_bin_bound (bin source 5292d6a70ca82e4852e1bb4db0ec04f8d50ea391). The remaining historical replay declarations were not all text-provenance checked. No original source changes. No new assumptions.

Task 922250b1efb6418891f673e9cab47e31, exit 0, elapsed 13.140s, 2 CPU, 4096 MiB request, timeout 120s. Command lean "$src" from /workspace/goldbach-line-a with LEAN_PATH=/workspace/c-f086-enhanced-seed-positive-base-20261209/lib:/workspace/g19-runtime/lib:existing Mathlib package object roots, read-only. Source captured by cat task 9c9b063189b745948c07d5c562cc6c8b (EOF true). All 55 axiom reports contain only propext, Classical.choice, Quot.sound. Zero error diagnostics. No C/G19 mutations. No new mathematical statement or helper.

## Exact replay
```lean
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
namespace P1OriginalCoarseContinuation
abbrev FourthCell (m : ℕ) := Fin 4 → Fin (m + 1)

def thirdCellExponent (e : ℚ) (m : ℕ) (j : FourthCell m) : ℚ :=
  HistoricalThirdCoarse.gamma (e : ℝ)
      (HistoricalThirdCoarse.box m (historicalPrefixProject (by omega : 3 ≤ 4) j)) -
    2 * e

theorem cast_thirdCellExponent (e : ℚ) (m : ℕ) (j : FourthCell m) :
    (thirdCellExponent e m j : ℝ) = HistoricalThirdCoarse.levelExponent (e : ℝ)
      (HistoricalThirdCoarse.box m (historicalPrefixProject (by omega : 3 ≤ 4) j)) := by
  simp [thirdCellExponent, HistoricalThirdCoarse.levelExponent]

/-- Finite selection fixed before N; no partial rough-activation cell is used. -/
def selectedFourthCells (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (FourthCell m)) : Finset (FourthCell m) :=
  J4.filter (fun j =>
    historicalPrefixProject (by omega : 3 ≤ 4) j ∈
        HistoricalThirdCoarse.cells (e : ℝ) chi m ∧
      omega ≤ (qLogPrimeMeshLo 0 (19 / 96) m
        (historicalPrefixProject (by omega : 3 ≤ 4) j) 2 : ℝ))

theorem mem_selectedFourthCells (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (FourthCell m)) (j : FourthCell m) :
    j ∈ selectedFourthCells e chi m omega J4 ↔ j ∈ J4 ∧
      historicalPrefixProject (by omega : 3 ≤ 4) j ∈
        HistoricalThirdCoarse.cells (e : ℝ) chi m ∧
      omega ≤ (qLogPrimeMeshLo 0 (19 / 96) m
        (historicalPrefixProject (by omega : 3 ≤ 4) j) 2 : ℝ) := by
  simp only [selectedFourthCells, Finset.mem_filter]

def h34Check (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (FourthCell m)) (cap4 : FourthCell m → ℚ) : Bool :=
  @decide _ (Finset.decidableDforallFinset (s := selectedFourthCells e chi m omega J4)
    (p := fun j _ => thirdCellExponent e m j ≤ cap4 j))

theorem h34Check_sound (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (FourthCell m)) (cap4 : FourthCell m → ℚ)
    (hcheck : h34Check e chi m omega J4 cap4 = true) :
    ∀ j ∈ selectedFourthCells e chi m omega J4, thirdCellExponent e m j ≤ cap4 j := by
  simpa only [h34Check, decide_eq_true_eq] using hcheck

end P1OriginalCoarseContinuation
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

theorem residual_rpow_log_div (N y : ℝ) (hN : 1 < N) (hy : 0 < y) :
    N ^ (Real.log y / Real.log N) = y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hN)]
  have hlog : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  rw [mul_div_cancel₀ _ hlog, Real.exp_log hy]

/-- The real residual level, without any alteration of its strict ceiling. -/
theorem residual_rpow_level_div (N P lambda : ℝ) (hN : 1 < N) (hP : 0 < P) :
    N ^ (lambda - Real.log P / Real.log N) = N ^ lambda / P := by
  rw [Real.rpow_sub (zero_lt_one.trans hN), residual_rpow_log_div N P hN hP]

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

```

## Actual output
```text
SOURCE=/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean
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

/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:309:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:348:6: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:372:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:372:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:532:8: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:518:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:532:8: warning: 'ring' tactic does nothing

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
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:673:62: warning: This simp argument is unused:
  and_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [FirstExitValidSelection, policy_even, thirdHistory]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:760:26: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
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
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:1270:61: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:1270:61: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:1486:48: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:1486:60: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:1493:67: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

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
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:1653:32: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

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
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:1749:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-s1-moving-actual-20261209.kkQNMF/ActualRepair.lean:1749:6: warning: 'ring' tactic does nothing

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
```

## Terminal delta
Moving shell arithmetic quadratic moment is now independently re-elaborated with actual Mertens interval, bin partition and finite occupied-index budget. Constant D precedes all a, policy, selected labels and cap; for each admissible a the eventual threshold may depend on a. No new F/S1 root closure, no numerical coverage. Prior pointwise results not counted again. Next indispensable node: original_smallRemainder_movingCutoff_tendsto_zero_of_checks (ultratiny actual tail); then existing signed split and uniform remainder consumer. No expansion of scope.
