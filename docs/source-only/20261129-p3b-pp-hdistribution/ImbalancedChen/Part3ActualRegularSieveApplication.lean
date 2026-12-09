import ImbalancedChen.Part3ActualRegularPacketAssembly
import ImbalancedChen.Part3ActualHolomorphicTrace
import ImbalancedChen.Part3ActualContinuousCoefficientMeasurable

/-! Application of the registered Drappeau 4.7 / Pascadi H inputs to the
original S05 field. The three original spectral estimates remain explicit
hypotheses. Their proof bodies and the construction of the actual M/E basis
are not asserted here. All quantities use the original Fourier rows. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Complex Set Finset MeasureTheory
open scoped BigOperators ENNReal NNReal ComplexConjugate
open ActualCuspDenominatorClasses20261110 (Parameters)
open GeometricCriticalEisenstein20261123 (printedR nativeR_eq_geometric gammaScale)
open ActualContinuousClassFourier20261110 (nativeR)
open ActualCriticalCuspEvaluation20261110 (criticalPoint)
open ActualContinuousCoefficientMeasurable20261209 (printedR_measurable)
open ActualContinuousCriticalPrefactor20261202
open RegularPositiveMeasureExhaustion20261102
open ExceptionalWeightExtension (tau)
open private regularHeight signedRow
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
open private embedCusp embedCusp_measurableEmbedding
  from ImbalancedChen.P3BM001ActualSquareE2W4DrappeauSignedTrace
attribute [local instance] cuspMeasurable cuspSingleton sumSingleton
  holomorphicMeasurable holomorphicSingleton

local instance sieveLevelNeZero (z : ℕ+) : NeZero z.val := ⟨z.property.ne'⟩

/-- The exact classical interval, including the original half endpoint. -/
def classicalSieveInterval (L : ℝ) : Finset ℕ := Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊

private theorem mem_classicalSieveInterval {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    n ∈ classicalSieveInterval L ↔ (n : ℝ) ∈ Set.Ioc L (2 * L) := by
  simp only [classicalSieveInterval, Finset.mem_Ioc, Set.mem_Ioc,
    Nat.floor_lt hL, Nat.le_floor_iff (by positivity : 0 ≤ 2 * L)]

/-- Full Maass energy, including the exceptional labels of the same family.
The exceptional denominator is cos(pi theta), not cosh(pi theta). -/
def classicalMaassEnergy {M E : Type} [Fintype E]
    (t : M → ℝ) (RM : Bool → M → ℤ → ℂ)
    (lambda : E → ℝ) (RE : Bool → E → ℤ → ℂ)
    (one : Bool) (s : ℤ) (K L : ℝ) (a : ℕ → ℂ) : ℝ≥0∞ :=
  (∑' v : M, if |t v| ≤ K then
    ENNReal.ofReal (1 / Real.cosh (Real.pi * t v)) *
      ‖∑ n ∈ classicalSieveInterval L, a n * RM one v (s * (n : ℤ))‖ₑ ^ (2 : ℕ)
    else 0) +
  ∑ v : E, if tau (lambda v) / 2 ≤ K then
    ENNReal.ofReal (1 / Real.cos (Real.pi * (tau (lambda v) / 2))) *
      ‖∑ n ∈ classicalSieveInterval L, a n * RE one v (s * (n : ℤ))‖ₑ ^ (2 : ℕ)
    else 0

/-- The original positive holomorphic expression, on the accepted complete
Petersson labels and with its factorial normalization inside holomorphicRow. -/
def classicalHolomorphicEnergy (z : ℕ+) (one : Bool) (K L : ℝ)
    (a : ℕ → ℂ) : ℝ≥0∞ :=
  ∑' v : HolomorphicIndex z.val, if (holomorphicWeight z.val v : ℝ) ≤ K then
    ‖∑ n ∈ classicalSieveInterval L, a n * holomorphicRow z.val one v n‖ₑ ^ (2 : ℕ)
    else 0

/-- Drappeau (4.25), with all incoming cusps summed before the uniform bound.
This is the native Fourier expression, prior to the Gamma cancellation. -/
def classicalContinuousEnergy (z : ℕ+) (one : Bool) (s : ℤ)
    (K L : ℝ) (a : ℕ → ℂ) : ℝ≥0∞ :=
  ∑ c : Parameters z.val, ∫⁻ u in Set.Icc (-K) K,
    ENNReal.ofReal (1 / Real.cosh (Real.pi * u)) *
      ‖∑ n ∈ classicalSieveInterval L,
        a n * nativeR c one (s * (n : ℤ)) u‖ₑ ^ (2 : ℕ)

private theorem zero_extension_sum {L : ℝ} (hL : 0 ≤ L)
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) (R : ℕ → ℂ) :
    (∑ n ∈ classicalSieveInterval L, (if n ∈ J then b n else 0) * R n) =
      ∑ n ∈ J, b n * R n := by
  have hsub : J ⊆ classicalSieveInterval L :=
    fun n hn => (mem_classicalSieveInterval hL n).mpr (hJ n hn)
  calc
    _ = ∑ n ∈ J, (if n ∈ J then b n else 0) * R n := by
      symm
      exact Finset.sum_subset hsub (fun n _ hn => by simp only [if_neg hn, zero_mul])
    _ = _ := Finset.sum_congr rfl (fun n hn => by simp only [if_pos hn])

private theorem zero_extension_norm {L : ℝ} (hL : 0 ≤ L)
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) :
    (∑ n ∈ classicalSieveInterval L, ‖if n ∈ J then b n else 0‖ ^ 2) =
      ∑ n ∈ J, ‖b n‖ ^ 2 := by
  have hsub : J ⊆ classicalSieveInterval L :=
    fun n hn => (mem_classicalSieveInterval hL n).mpr (hJ n hn)
  calc
    _ = ∑ n ∈ J, ‖if n ∈ J then b n else 0‖ ^ 2 := by
      symm
      exact Finset.sum_subset hsub (fun n _ hn => by simp only [if_neg hn, norm_zero, zero_pow (by decide : 2 ≠ 0)])
    _ = _ := Finset.sum_congr rfl (fun n hn => by simp only [if_pos hn])

private theorem native_signed_energy_eq_printed (z : ℕ+) (one : Bool)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n) (c : Parameters z.val) (u : ℝ) :
    ENNReal.ofReal (1 / Real.cosh (Real.pi * u)) *
      ‖∑ n ∈ J, b n * nativeR c one (s * (n : ℤ)) u‖ₑ ^ (2 : ℕ) =
      ‖∑ n ∈ J, b n * printedR c one (s * (n : ℤ)) u‖ₑ ^ (2 : ℕ) := by
  have hrow : (∑ n ∈ J, b n * nativeR c one (s * (n : ℤ)) u) =
      gammaScale (criticalPoint u) *
        ∑ n ∈ J, b n * printedR c one (s * (n : ℤ)) u := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast (hJ n hn).ne'
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    rw [nativeR_eq_geometric c one _ (mul_ne_zero hs0 hnZ) u]
    ring
  have hgamma : ‖gammaScale (criticalPoint u)‖ ^ 2 = Real.cosh (Real.pi * u) :=
    critical_prefactor_norm_sq u
  have hnorm : (1 / Real.cosh (Real.pi * u)) *
      ‖∑ n ∈ J, b n * nativeR c one (s * (n : ℤ)) u‖ ^ 2 =
      ‖∑ n ∈ J, b n * printedR c one (s * (n : ℤ)) u‖ ^ 2 := by
    rw [hrow, norm_mul, mul_pow, hgamma]
    field_simp [(Real.cosh_pos _).ne']
  have hpow (x : ℂ) : ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ (2 : ℕ) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.cosh (Real.pi * u)),
    hpow] using congrArg ENNReal.ofReal hnorm

private theorem original_cut_energy_decomposition
    {M H : Type} [Countable M] [Countable H]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (z : ℕ+) (t : M → ℝ) (k : H → ℕ)
    (F : Index z.val M H → ℝ≥0∞) (V : ℝ) :
    (∫⁻ v in spectralCut (regularHeight t k) V, F v ∂regularMeasure t) =
      (∑' v : M, if |t v| ≤ V then
        ENNReal.ofReal (1 / Real.cosh (Real.pi * t v)) * F (.inl v) else 0) +
      ENNReal.ofReal (1 / (2 * Real.pi)) *
        (∑' v : H, if |(k v : ℝ) - 1| ≤ V then F (.inr (.inl v)) else 0) +
      ENNReal.ofReal (1 / Real.pi) *
        (∑ c : Parameters z.val, ∫⁻ u in Set.Icc (-V) V, F (.inr (.inr (c, u)))) := by
  have hHeight : Measurable (regularHeight (z := z.val) t k) :=
    (measurable_of_countable t).sumElim
      ((measurable_of_countable (fun v : H => (k v : ℝ) - 1)).sumElim measurable_snd)
  have hCut := measurableSet_spectralCut hHeight V
  rw [← lintegral_indicator hCut]
  simp only [regularMeasure, lintegral_add_measure, lintegral_sum_measure,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  simp_rw [(embedCusp_measurableEmbedding (M := M) (H := H) _).lintegral_map,
    lintegral_smul_measure, smul_eq_mul]
  have hc (c : Parameters z.val) :
      (fun u => (spectralCut (regularHeight t k) V).indicator F (embedCusp M H c u)) =
      (Set.Icc (-V) V).indicator (fun u => F (.inr (.inr (c, u)))) := by
    funext u
    simp only [Set.indicator, spectralCut, regularHeight, embedCusp, Set.mem_ofPred_eq,
      Set.mem_Icc, abs_le]
  simp_rw [hc, lintegral_indicator measurableSet_Icc]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  simp only [tsum_fintype]
  congr 2
  · apply tsum_congr
    intro v
    by_cases h : |t v| ≤ V <;> simp [Set.indicator, spectralCut, regularHeight, h]
private theorem s05_original_scalar_budget(δ z V L C cmu B : ℝ)
    (hδ : 0 ≤ δ) (hz : 1 ≤ z) (hV : 1 ≤ V) (hL : 1 / 2 ≤ L)
    (hC : 0 ≤ C) (hcmu : 0 ≤ cmu) (hB : 0 ≤ B) :
    cmu * C * ((V + 1) ^ 2 + L ^ (1 + δ) / z) * B ≤
      (z * L * V) ^ δ *
        ((V ^ 2 + L / z) * ((4 * (2 : ℝ) ^ δ * cmu * max C 1) * B)) := by
  have hz0 : 0 ≤ z := le_trans (by norm_num) hz
  have hV0 : 0 ≤ V := le_trans (by norm_num) hV
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hbase0 : 0 ≤ z * L * V :=
    mul_nonneg (mul_nonneg hz0 hLpos.le) hV0
  have hLbase : L ≤ z * L * V := by
    calc
      L ≤ z * L := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hz hLpos.le
      _ ≤ z * L * V := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hV (mul_nonneg hz0 hLpos.le)
  have htwobase : 1 ≤ 2 * (z * L * V) := by linarith
  let d : ℝ := (2 : ℝ) ^ δ
  let Q : ℝ := (z * L * V) ^ δ
  have hd1 : 1 ≤ d := Real.one_le_rpow (by norm_num) hδ
  have hd0 : 0 ≤ d := zero_le_one.trans hd1
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hbase0 δ
  have hdQ : 1 ≤ d * Q := by
    have h := Real.one_le_rpow htwobase hδ
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hbase0] at h
    exact h
  have hLpow : L ^ δ ≤ Q := Real.rpow_le_rpow hLpos.le hLbase hδ
  have hQle : Q ≤ 4 * d * Q := by
    have hfour : (1 : ℝ) ≤ 4 * d := by linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfour hQ0
  have hheight : (V + 1) ^ 2 ≤ 4 * V ^ 2 := by
    have hprod : 0 ≤ (V - 1) * (3 * V + 1) :=
      mul_nonneg (sub_nonneg.mpr hV) (by positivity)
    nlinarith only [hprod]
  have hhead : (V + 1) ^ 2 ≤ (4 * d * Q) * V ^ 2 := by
    calc
      (V + 1) ^ 2 ≤ 4 * V ^ 2 := hheight
      _ = 1 * (4 * V ^ 2) := by ring
      _ ≤ (d * Q) * (4 * V ^ 2) :=
        mul_le_mul_of_nonneg_right hdQ (by positivity)
      _ = (4 * d * Q) * V ^ 2 := by ring
  have htail : L ^ (1 + δ) / z ≤ (4 * d * Q) * (L / z) := by
    calc
      L ^ (1 + δ) / z = (L * L ^ δ) / z := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
      _ ≤ (L * Q) / z :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLpow hLpos.le) hz0
      _ = Q * (L / z) := by ring
      _ ≤ (4 * d * Q) * (L / z) :=
        mul_le_mul_of_nonneg_right hQle (div_nonneg hLpos.le hz0)
  have hscale :
      (V + 1) ^ 2 + L ^ (1 + δ) / z ≤
        (4 * d * Q) * (V ^ 2 + L / z) := by
    calc
      _ ≤ (4 * d * Q) * V ^ 2 + (4 * d * Q) * (L / z) :=
        add_le_add hhead htail
      _ = _ := by ring
  have hscaled0 : 0 ≤ (4 * d * Q) * (V ^ 2 + L / z) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hQ0)
      (add_nonneg (sq_nonneg V) (div_nonneg hLpos.le hz0))
  calc
    cmu * C * ((V + 1) ^ 2 + L ^ (1 + δ) / z) * B ≤
        cmu * C * ((4 * d * Q) * (V ^ 2 + L / z)) * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscale (mul_nonneg hcmu hC)) hB
    _ ≤ cmu * max C 1 * ((4 * d * Q) * (V ^ 2 + L / z)) * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left C 1) hcmu) hscaled0) hB
    _ = (z * L * V) ^ δ *
        ((V ^ 2 + L / z) * ((4 * (2 : ℝ) ^ δ * cmu * max C 1) * B)) := by
      dsimp only [d, Q]
      ring

/-- One constant fixed before every level, cusp, sign, coefficient and cutoff. -/
def classicalSieveConstant (C : ℝ≥0) (δ : ℝ) : ℝ≥0 :=
  ⟨4 * (2 : ℝ) ^ δ * (1 + 1 / (2 * Real.pi) + 1 / Real.pi) * max (C : ℝ) 1,
    by positivity⟩

/-- The complete original S05 application. The hypotheses are the registered
three separate nonnegative spectral energies on the full classical interval,
at their original K-cutoff. In particular the full Maass input retains E;
the continuous input retains the native coefficients and all incoming cusps.
No combined regular energy, local MemLp or desired S05 bound is a premise. -/
theorem regularSieve_of_classical_components
    (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    {M E : ℕ+ → Type} [∀ z, Countable (M z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (RM : ∀ z, Bool → M z → ℤ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (hMaass : ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (K L : ℝ), 1 ≤ K → 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
        classicalMaassEnergy (t z) (RM z) (lambda z) (RE z) one s K L a ≤
          ENNReal.ofReal ((C : ℝ) * (K ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) *
            ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2))
    (hHolomorphic : ∀ (z : ℕ+) (one : Bool) (K L : ℝ),
      1 ≤ K → 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
        classicalHolomorphicEnergy z one K L a ≤
          ENNReal.ofReal ((C : ℝ) * (K ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) *
            ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2))
    (hContinuous : ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (K L : ℝ), 1 ≤ K → 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
        classicalContinuousEnergy z one s K L a ≤
          ENNReal.ofReal ((C : ℝ) * (K ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) *
            ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2)) :
    ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L → ∀ (J : Finset ℕ) (b : ℕ → ℂ),
        (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
        let A (v : Index z.val (M z) (HolomorphicIndex z.val)) :=
          ∑ n ∈ J, b n * signedRow z (RM z) (holomorphicRow z.val) one v (s * (n : ℤ))
        let cut := spectralCut (regularHeight (z := z.val) (t z) (holomorphicWeight z.val)) V
        MemLp A 2 ((regularMeasure (t z)).restrict cut) ∧
        (∫ v in cut, ‖A v‖ ^ 2 ∂regularMeasure (t z)) ≤
          ((z.val : ℝ) * L * V) ^ δ * ((V ^ 2 + L / (z.val : ℝ)) *
            ((classicalSieveConstant C δ : ℝ) * ∑ n ∈ J, ‖b n‖ ^ 2)) := by
  intro z one s hs V L hV hL J b hJ
  let A (v : Index z.val (M z) (HolomorphicIndex z.val)) :=
    ∑ n ∈ J, b n * signedRow z (RM z) (holomorphicRow z.val) one v (s * (n : ℤ))
  let cut := spectralCut (regularHeight (z := z.val) (t z) (holomorphicWeight z.val)) V
  let a (n : ℕ) : ℂ := if n ∈ J then b n else 0
  let B : ℝ := ∑ n ∈ J, ‖b n‖ ^ 2
  let R : ℝ := (C : ℝ) * ((V + 1) ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) * B
  let cmu : ℝ := 1 + 1 / (2 * Real.pi) + 1 / Real.pi
  have hL0 : 0 ≤ L := by linarith
  have hK : 1 ≤ V + 1 := by linarith
  have hVK : V ≤ V + 1 := by linarith
  have hz : (1 : ℝ) ≤ z.val := by exact_mod_cast z.property
  have hJn (n : ℕ) (hn : n ∈ J) : 0 < n := by
    exact_mod_cast lt_of_le_of_lt hL0 (hJ n hn).1
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hcmu : 0 ≤ cmu := by dsimp [cmu]; positivity
  have hcoef : (∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2) = B :=
    zero_extension_norm hL0 J b hJ
  have hzero (f : ℕ → ℂ) :
      (∑ n ∈ classicalSieveInterval L, a n * f n) = ∑ n ∈ J, b n * f n :=
    zero_extension_sum hL0 J b hJ f
  have hM := hMaass z one s hs (V + 1) L hK hL a
  have hH := hHolomorphic z one (V + 1) L hK hL a
  have hE := hContinuous z one s hs (V + 1) L hK hL a
  rw [hcoef] at hM hH hE
  change classicalMaassEnergy (t z) (RM z) (lambda z) (RE z) one s (V + 1) L a ≤
    ENNReal.ofReal R at hM
  change classicalHolomorphicEnergy z one (V + 1) L a ≤ ENNReal.ofReal R at hH
  change classicalContinuousEnergy z one s (V + 1) L a ≤ ENNReal.ofReal R at hE
  have hMbound :
      (∑' v : M z, if |t z v| ≤ V then
        ENNReal.ofReal (1 / Real.cosh (Real.pi * t z v)) * ‖A (.inl v)‖ₑ ^ (2 : ℕ)
        else 0) ≤ ENNReal.ofReal R := by
    apply le_trans ?_ hM
    unfold classicalMaassEnergy
    apply le_trans ?_ (le_add_right le_rfl)
    apply ENNReal.tsum_le_tsum
    intro v
    by_cases hv : |t z v| ≤ V
    · simp only [if_pos hv, if_pos (hv.trans hVK), hzero, A, signedRow, row, le_refl]
    · simp only [if_neg hv]
      exact bot_le
  have hHbound :
      (∑' v : HolomorphicIndex z.val,
        if |(holomorphicWeight z.val v : ℝ) - 1| ≤ V then
          ‖A (.inr (.inl v))‖ₑ ^ (2 : ℕ) else 0) ≤ ENNReal.ofReal R := by
    rcases hs with hs | hs
    · apply le_trans ?_ hH
      unfold classicalHolomorphicEnergy
      apply ENNReal.tsum_le_tsum
      intro v
      have hpacket : A (.inr (.inl v)) =
          ∑ n ∈ J, b n * holomorphicRow z.val one v n := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnZ : (0 : ℤ) < n := by exact_mod_cast hJn n hn
        simp only [signedRow, row, hs, one_mul, if_pos hnZ, Int.toNat_natCast]
      by_cases hv : |(holomorphicWeight z.val v : ℝ) - 1| ≤ V
      · have hk : (holomorphicWeight z.val v : ℝ) ≤ V + 1 := by
          have := (le_abs_self ((holomorphicWeight z.val v : ℝ) - 1)).trans hv
          linarith
        simp only [if_pos hv, if_pos hk, hpacket, hzero, le_refl]
      · simp only [if_neg hv]
        exact bot_le
    · have hpacket (v : HolomorphicIndex z.val) : A (.inr (.inl v)) = 0 := by
        apply Finset.sum_eq_zero
        intro n _
        have hnZ : ¬ (0 : ℤ) < (-1) * (n : ℤ) := by omega
        simp only [signedRow, row, hs, if_neg hnZ, mul_zero]
      simp only [hpacket, enorm_zero, zero_pow (by decide : 2 ≠ 0), ite_self, tsum_zero]
      exact bot_le
  have hEbound :
      (∑ c : Parameters z.val, ∫⁻ u in Set.Icc (-V) V,
        ‖A (.inr (.inr (c, u)))‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal R := by
    apply le_trans ?_ hE
    unfold classicalContinuousEnergy
    simp_rw [hzero, native_signed_energy_eq_printed z one s hs J b hJn]
    apply Finset.sum_le_sum
    intro c _
    change (∫⁻ u in Set.Icc (-V) V,
      ‖∑ n ∈ J, b n * printedR c one (s * (n : ℤ)) u‖ₑ ^ (2 : ℕ)) ≤ _
    exact lintegral_mono_set (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hEnergy : (∫⁻ v in cut, ‖A v‖ₑ ^ (2 : ℕ) ∂regularMeasure (t z)) ≤
      ENNReal.ofReal (cmu * R) := by
    rw [original_cut_energy_decomposition z (t z) (holomorphicWeight z.val)]
    calc
      _ ≤ ENNReal.ofReal R +
          ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal R +
          ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal R :=
        add_le_add (add_le_add hMbound (mul_le_mul_of_nonneg_left hHbound bot_le))
          (mul_le_mul_of_nonneg_left hEbound bot_le)
      _ = _ := by
        rw [ENNReal.ofReal_mul hcmu]
        have hmu : ENNReal.ofReal cmu =
            1 + ENNReal.ofReal (1 / (2 * Real.pi)) + ENNReal.ofReal (1 / Real.pi) := by
          dsimp [cmu]
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
        rw [hmu]
        ring
  have hScale : cmu * R ≤ ((z.val : ℝ) * L * V) ^ δ *
      ((V ^ 2 + L / (z.val : ℝ)) * ((classicalSieveConstant C δ : ℝ) * B)) := by
    change cmu * R ≤ ((z.val : ℝ) * L * V) ^ δ *
      ((V ^ 2 + L / (z.val : ℝ)) * ((4 * (2 : ℝ) ^ δ * cmu * max (C : ℝ) 1) * B))
    simpa only [R, mul_assoc] using
      s05_original_scalar_budget δ (z.val : ℝ) V L C cmu B
        hδ.le hz hV hL C.property hcmu hB
  have hFinal := hEnergy.trans (ENNReal.ofReal_le_ofReal hScale)
  have hRow (m : ℤ) : Measurable
      (fun v : Index z.val (M z) (HolomorphicIndex z.val) =>
        signedRow z (RM z) (holomorphicRow z.val) one v m) := by
    apply Measurable.sumElim (measurable_of_countable _)
    apply Measurable.sumElim (measurable_of_countable _)
    exact measurable_from_prod_countable_right (fun c => printedR_measurable c one m)
  have hA : Measurable A := by
    apply Finset.measurable_sum
    intro n _
    exact measurable_const.mul (hRow (s * (n : ℤ)))
  have hAE : AEStronglyMeasurable A ((regularMeasure (t z)).restrict cut) :=
    hA.aestronglyMeasurable
  have hLp : MemLp A 2 ((regularMeasure (t z)).restrict cut) := by
    refine ⟨hAE, ?_⟩
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mpr
    simpa using lt_of_le_of_lt hFinal (by simp)
  refine ⟨hLp, ?_⟩
  have hreal : (0 : ℝ) ≤ ((z.val : ℝ) * L * V) ^ δ *
      ((V ^ 2 + L / (z.val : ℝ)) * ((classicalSieveConstant C δ : ℝ) * B)) := by
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun v => sq_nonneg ‖A v‖))
    ((hA.norm.pow_const 2).aestronglyMeasurable)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hFinal).trans_eq
    (ENNReal.toReal_ofReal hreal)

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
