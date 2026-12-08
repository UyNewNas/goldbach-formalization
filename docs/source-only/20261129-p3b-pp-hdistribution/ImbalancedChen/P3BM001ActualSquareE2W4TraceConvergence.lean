import ImbalancedChen.Part3OriginalPositiveMaassCentralTransform
import Mathlib.MeasureTheory.Integral.Prod
import Batteries.Tactic.OpenPrivate
import ImbalancedChen.P3BM001ActualSquareE2W4DrappeauSignedTrace
import ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
import ImbalancedChen.Part3RegularSubpowerHeightSum

/-!
F041, frozen Appendix classical: convergence at the original signed trace.
This application uses only the existing S05 large sieve and S08 test bounds
for its convergence clauses. It preserves the original direct-sum measure,
Fourier rows, signs, and scalar normalizations. The componentwise trace
equality stays an explicit external input. No spectral theorem is assumed
or re-proved here beyond the original registered input fields.
-/

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology
open OriginalPositiveMaassCentralTransform20261110
open ActualGeneralJBesselSourceOnly ActualJLocalOrderHolomorphic20261026a
open ComplexOrderKBridgeSourceOnly
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest spectralTest_contDiff)

open private density raw density_raw density_continuous_zero
  density_measurable compact_height_domination
  from ImbalancedChen.Part3OriginalPositiveMaassCentralTransform

private theorem density_height_continuous (ell : D4 → ℤ) (Y : ℝ)
    {q : ℝ} (hq : 0 < q) :
    Continuous (fun t : ℝ => density ell Y t q) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  by_cases ht₀ : t₀ = 0
  · subst t₀
    exact density_continuous_zero ell Y hq
  · have hp : 2 * I * (t₀ : ℂ) ∈ orderHalfPlane := by
      norm_num [orderHalfPlane, Complex.mul_re, Complex.mul_im]
    have hn : -(2 * I * (t₀ : ℂ)) ∈ orderHalfPlane := by
      norm_num [orderHalfPlane, Complex.mul_re, Complex.mul_im]
    have hJp : ContinuousAt
        (fun t : ℝ => generalJ (2 * I * (t : ℂ)) q) t₀ :=
      (generalJ_order_hasDerivAt hp hq).continuousAt.comp
        (f := fun t : ℝ => 2 * I * (t : ℂ)) (by fun_prop)
    have hJn : ContinuousAt
        (fun t : ℝ => generalJ (-(2 * I * (t : ℂ))) q) t₀ :=
      (generalJ_order_hasDerivAt hn hq).continuousAt.comp
        (f := fun t : ℝ => -(2 * I * (t : ℂ))) (by fun_prop)
    have hs : (Real.sinh (Real.pi * t₀) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht₀))
    have hraw : ContinuousAt (fun t : ℝ => raw ell Y t q) t₀ := by
      unfold raw
      have hsinh : ContinuousAt (fun t : ℝ => (Real.sinh (Real.pi * t) : ℂ)) t₀ := by
        fun_prop
      have hscalar : ContinuousAt
          (fun t : ℝ => 2 * (Real.pi : ℂ) * I / (Real.sinh (Real.pi * t) : ℂ)) t₀ :=
        continuousAt_const.div hsinh hs
      exact hscalar.mul
        ((hJp.sub hJn).mul continuousAt_const)
    change Tendsto (fun t : ℝ => density ell Y t q) (𝓝 t₀)
      (𝓝 (density ell Y t₀ q))
    rw [density_raw ell Y ht₀ q]
    apply hraw.tendsto.congr'
    filter_upwards [eventually_ne_nhds ht₀] with t ht
    exact (density_raw ell Y ht q).symm

private theorem plusTransform_continuous (ell : D4 → ℤ) {Y : ℝ}
    (hY : 0 < Y) : Continuous (plusTransform ell Y) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  obtain ⟨b, hb, hbound⟩ := compact_height_domination ell hY
    (by positivity : 0 ≤ |t₀| + 1)
  change Tendsto (fun t : ℝ => ∫ q in Ioi (0 : ℝ), density ell Y t q)
    (𝓝 t₀) (𝓝 (∫ q in Ioi (0 : ℝ), density ell Y t₀ q))
  apply tendsto_integral_filter_of_dominated_convergence b
  · exact Eventually.of_forall (density_measurable ell Y)
  · filter_upwards [Ioo_mem_nhds
      (show t₀ - 1 < t₀ by linarith)
      (show t₀ < t₀ + 1 by linarith)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have ht' : |t| ≤ |t₀| + 1 := by
      have hlo := neg_abs_le t₀
      have hhi := le_abs_self t₀
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hbound t ht' q hq
  · exact hb
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    exact (density_height_continuous ell Y hq).continuousAt

private theorem KIntegral_measurable (ell : D4 → ℤ) {Y : ℝ}
    (_hY : 0 < Y) : Measurable (KIntegral ell Y) := by
  -- The original `complexOrderK` is the totalized integral of this
  -- continuous integrand.  Parameter measurability does not require
  -- asserting convergence at the unused nonpositive q values.
  have hkernel : StronglyMeasurable
      (fun p : (ℝ × ℝ) × ℝ =>
        complexOrderIntegrand (((2 * p.1.1 : ℝ) : ℂ) * I) p.1.2 p.2) := by
    apply Continuous.stronglyMeasurable
    unfold complexOrderIntegrand
    fun_prop
  have hK : StronglyMeasurable
      (fun p : ℝ × ℝ =>
        complexOrderK (((2 * p.1 : ℝ) : ℂ) * I) p.2) := by
    change StronglyMeasurable
      (fun p : ℝ × ℝ => ∫ u in Ioi (0 : ℝ),
        complexOrderIntegrand (((2 * p.1 : ℝ) : ℂ) * I) p.2 u)
    exact hkernel.integral_prod_right
  have htest : Measurable
      (fun p : ℝ × ℝ => spectralTest ell Y p.2 / (p.2 : ℂ)) :=
    ((spectralTest_contDiff ell Y).continuous.measurable.comp measurable_snd).div
      (Complex.continuous_ofReal.measurable.comp measurable_snd)
  have hintegrand : StronglyMeasurable
      (fun p : ℝ × ℝ =>
        complexOrderK (((2 * p.1 : ℝ) : ℂ) * I) p.2 *
          (spectralTest ell Y p.2 / (p.2 : ℂ))) :=
    hK.mul htest.stronglyMeasurable
  have hintegral : StronglyMeasurable
      (fun t : ℝ => ∫ q in Ioi (0 : ℝ),
        complexOrderK (((2 * t : ℝ) : ℂ) * I) q *
          (spectralTest ell Y q / (q : ℂ))) :=
    hintegrand.integral_prod_right
  simpa only [← KIntegral_eq_complexOrderK] using hintegral.measurable

private theorem signedRegularTransform_measurable (opp : Bool)
    (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    Measurable (signedRegularTransform opp ell Y) := by
  cases opp
  · change Measurable (plusTransform ell Y)
    exact (plusTransform_continuous ell hY).measurable
  · have hc : Measurable (fun t : ℝ => (Real.cosh (Real.pi * t) : ℂ)) := by
      fun_prop
    change Measurable (fun t : ℝ =>
      (8 : ℂ) * (Real.cosh (Real.pi * t) : ℂ) * KIntegral ell Y t)
    exact (measurable_const.mul hc).mul (KIntegral_measurable ell hY)

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section

open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
open ActualCuspDenominatorClasses20261110 ActualContinuousClassFourier20261110
open ActualCriticalCuspEvaluation20261110 GeometricCriticalEisenstein20261123
open ActualContinuousCriticalPrefactor20261202
open OriginalPositiveMaassCentralTransform20261110 (signedRegularTransform)
open P3NativePeriod64SamplingSourceOnly (D4)

open private embedCusp embedCusp_measurableEmbedding normalized_continuous
  from ImbalancedChen.P3BM001ActualSquareE2W4DrappeauSignedTrace

attribute [local instance] cuspMeasurable cuspSingleton sumSingleton

/-- Recover the original convergence conjuncts from integrability on the
original positive direct-sum measure, retaining the original trace equality. -/
private theorem sourceTrace_of_regularAtom_integrable
    {M H E : Type*} [Countable M] [Countable H]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace H] [MeasurableSingletonClass H] [Fintype E]
    (z : ℕ+) (t : M → ℝ) (k : H → ℕ)
    (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ)
    (level : E → ℕ+) (lambda : E → ℝ) (RE : Bool → E → ℤ → ℂ)
    (l : D4 → ℤ) (Y₀ : ℝ) {m : ℤ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n)
    (hInt :
      Integrable
        (regularAtom (z := z) t k RM RH (decide (m < 0)) l Y₀ m n)
        (regularMeasure t))
    (hTrace :
      letI : NeZero z.val := ⟨z.property.ne'⟩
      let G := regularAtom (z := z) t k RM RH (decide (m < 0)) l Y₀ m n
      geometry z l Y₀ m n =
        (∑' v : M,
          ((1 / Real.cosh (Real.pi * t v) : ℝ) : ℂ) * G (.inl v)) +
        (∑' v : H,
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (∑ b : Parameters z, ∫ s, nativeContinuous b l Y₀ m n s) +
        exceptionalSum level lambda RE z l Y₀ m n) :
    sourceTrace z t k RM RH level lambda RE l Y₀ m n := by
  classical
  let : NeZero z.val := ⟨z.property.ne'⟩
  let G := regularAtom (z := z) t k RM RH (decide (m < 0)) l Y₀ m n
  let μM : Measure (Index z M H) := Measure.sum fun v : M =>
    ENNReal.ofReal (1 / Real.cosh (Real.pi * t v)) •
      Measure.dirac (.inl v)
  let μH : Measure (Index z M H) := Measure.sum fun v : H =>
    ENNReal.ofReal (1 / (2 * Real.pi)) •
      Measure.dirac (.inr (.inl v))
  let μE (b : Parameters z) :=
    Measure.map (embedCusp M H b)
      (ENNReal.ofReal (1 / Real.pi) • volume)

  have hAll : Integrable G (μM + μH + Measure.sum μE) := hInt
  have iM : Integrable G μM :=
    hAll.left_of_add_measure.left_of_add_measure
  have iH : Integrable G μH :=
    hAll.left_of_add_measure.right_of_add_measure
  have iEs : Integrable G (Measure.sum μE) :=
    hAll.right_of_add_measure

  have hmp (v : M) :
      0 ≤ 1 / Real.cosh (Real.pi * t v) :=
    div_nonneg zero_le_one (Real.cosh_pos _).le
  have hhp : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hM :
      Summable
        (fun v : M =>
          (1 / Real.cosh (Real.pi * t v)) * ‖G (.inl v)‖) := by
    simpa only [ENNReal.toReal_ofReal, hmp] using
      iM.summable_of_dirac
  have hH :
      Summable
        (fun v : H =>
          (1 / (2 * Real.pi)) * ‖G (.inr (.inl v))‖) := by
    simpa only [ENNReal.toReal_ofReal hhp] using
      iH.summable_of_dirac

  have hG (b : Parameters z) (s : ℝ) :
      G (embedCusp M H b s) = nativeContinuous b l Y₀ m n s / 4 := by
    rw [normalized_continuous b l Y₀ hm hn s]
    change
      (signedRegularTransform (decide (m < 0)) l Y₀ s / 4) *
          printedR b true m s * conj (printedR b false (n : ℤ) s) = _
    ring
  have hE (b : Parameters z) :
      Integrable (nativeContinuous b l Y₀ m n) := by
    have iEb : Integrable G (μE b) :=
      iEs.mono_measure (Measure.le_sum μE b)
    have iPull :
        Integrable (fun s => G (embedCusp M H b s))
          (ENNReal.ofReal (1 / Real.pi) • volume) :=
      (embedCusp_measurableEmbedding b).integrable_map_iff.mp iEb
    have iLeb : Integrable (fun s => G (embedCusp M H b s)) := by
      exact
        (integrable_smul_measure
          (by positivity : ENNReal.ofReal (1 / Real.pi) ≠ 0)
          ENNReal.ofReal_ne_top).mp iPull
    apply (iLeb.mul_const (4 : ℂ)).congr
    exact Filter.Eventually.of_forall fun s => by
      dsimp only
      rw [hG b s]
      simp
  exact ⟨hM, hH, hE, hTrace⟩

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate NNReal
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualSampledLatticeSourceOnly (testWeight)
open RegularPositiveMeasureExhaustion20261102 RegularCumulativeShellPayment20261102
open ActualCuspDenominatorClasses20261110 (Parameters)
open private regularHeight signedRow from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
attribute [local instance] cuspMeasurable cuspSingleton sumSingleton

private theorem regularAtom_integrable_of_test_sieve
    {M H : Type} [Countable M] [Countable H]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (z : ℕ+) (t : M → ℝ) (k : H → ℕ)
    (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ)
    (Creg DN DM : ℝ≥0) (J₀ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (l : D4 → ℤ) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    {m : ℤ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n)
    (hMultiplier : Measurable (multiplier (z := z.val) t k (decide (m < 0)) l Y₀))
    (hTest : ∀ v : Index z M H,
      (|regularHeight t k v| ≤ regularBase Y₀ →
        ‖multiplier t k (decide (m < 0)) l Y₀ v‖ ≤
          (Creg * testWeight J₀ (l 0)) * (1 + |Real.log Y₀|) / (1 + Y₀)) ∧
      (regularBase Y₀ ≤ |regularHeight t k v| →
        ‖multiplier t k (decide (m < 0)) l Y₀ v‖ ≤
          (Creg * testWeight J₀ (l 0)) *
            (1 / (|regularHeight t k v| ^ 2 * Real.sqrt |regularHeight t k v|) +
              Y₀ / |regularHeight t k v| ^ 3)))
    (hSieve : ∀ (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L → ∀ (J : Finset ℕ) (b : ℕ → ℂ),
        (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
        let A (v : Index z M H) :=
          ∑ n ∈ J, b n * signedRow z RM RH one v (s * (n : ℤ))
        let C := spectralCut (regularHeight t k) V
        MemLp A 2 ((regularMeasure t).restrict C) ∧
        (∫ v in C, ‖A v‖ ^ 2 ∂regularMeasure t) ≤
          ((z.val : ℝ) * L * V) ^ δ * ((V ^ 2 + L / (z.val : ℝ)) *
            ((if one then DN else DM) * ∑ n ∈ J, ‖b n‖ ^ 2))) :
    Integrable (regularAtom (z := z) t k RM RH (decide (m < 0)) l Y₀ m n)
      (regularMeasure t) := by
  let μ : Measure (Index z M H) := regularMeasure t
  let height : Index z M H → ℝ := regularHeight t k
  let R := signedRow z RM RH
  let L (a : ℤ) : ℝ := (a.natAbs : ℝ) - 1 / 2
  let D (one : Bool) : ℝ := if one then DN else DM
  have hz : 0 < (z.val : ℝ) := by exact_mod_cast z.property
  have hL (a : ℤ) (ha : a ≠ 0) : 1 / 2 ≤ L a := by
    have hAbs : (1 : ℝ) ≤ a.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ha
    dsimp [L]
    linarith
  have hD (one : Bool) : 0 ≤ D one := by cases one <;> simp [D]
  have hLocal (one : Bool) (a : ℤ) (ha : a ≠ 0) (V : ℝ) (hV : 1 ≤ V) :
      MemLp (fun v => R one v a) 2 (μ.restrict (spectralCut height V)) ∧
      (∫ v in spectralCut height V, ‖R one v a‖ ^ 2 ∂μ) ≤
        V ^ δ * ((V ^ 2 + L a / (z.val : ℝ)) *
          (((z.val : ℝ) * L a) ^ δ * D one)) := by
    have hSign : a.sign = 1 ∨ a.sign = -1 := by
      rcases lt_or_gt_of_ne ha with ha | ha
      · exact Or.inr (Int.sign_eq_neg_one_of_neg ha)
      · exact Or.inl (Int.sign_eq_one_of_pos ha)
    have hsupp (j : ℕ) (hj : j ∈ ({a.natAbs} : Finset ℕ)) :
        (j : ℝ) ∈ Set.Ioc (L a) (2 * L a) := by
      rw [mem_singleton.mp hj]
      have hAbs : (1 : ℝ) ≤ a.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ha
      dsimp [L]
      exact ⟨by linarith, by linarith⟩
    have h := hSieve one a.sign hSign V (L a) hV (hL a ha) {a.natAbs} (fun _ => 1) hsupp
    simp only [sum_singleton, one_mul, Int.sign_mul_natAbs, norm_one, one_pow, mul_one] at h
    refine ⟨h.1, h.2.trans_eq ?_⟩
    have hLa : 0 ≤ L a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hL a ha)
    rw [Real.mul_rpow (mul_nonneg hz.le hLa) (zero_le_one.trans hV)]
    cases one <;> simp [D] <;> ring
  have hHeight : Measurable height :=
    (measurable_of_countable t).sumElim
      ((measurable_of_countable (fun v : H => (k v : ℝ) - 1)).sumElim measurable_snd)
  have hRows (one : Bool) (a : ℤ) (ha : a ≠ 0) :
      AEStronglyMeasurable (fun v => R one v a) μ := by
    have h := AEStronglyMeasurable.iUnion (fun j : ℕ =>
      (hLocal one a ha ((4 : ℝ)^j * 1)
        (by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))).1.aestronglyMeasurable)
    simpa only [spectralCuts_iUnion height (le_refl (1 : ℝ)), Measure.restrict_univ] using h
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hF : AEStronglyMeasurable
      (fun v => multiplier t k (decide (m < 0)) l Y₀ v * R true v m *
        conj (R false v (n : ℤ))) μ :=
    (hMultiplier.aestronglyMeasurable.mul (hRows true m hm)).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (hRows false (n : ℤ) hn'))
  have hC : 0 ≤ (Creg : ℝ) * testWeight J₀ (l 0) := by dsimp [testWeight]; positivity
  have hLm : 0 ≤ L m := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hL m hm)
  have hLn : 0 ≤ L (n : ℤ) := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hL (n : ℤ) hn')
  have hInt := regular_R1_integrable_subpower μ height
    (multiplier t k (decide (m < 0)) l Y₀)
    (fun v => R true v m) (fun v => R false v (n : ℤ)) hHeight hF
    hδ hδ' hC hY₀ (div_nonneg hLm hz.le) (div_nonneg hLn hz.le)
    (mul_nonneg (Real.rpow_nonneg (mul_nonneg hz.le hLm) _) (hD true))
    (mul_nonneg (Real.rpow_nonneg (mul_nonneg hz.le hLn) _) (hD false))
    (fun V hV => (hLocal true m hm V hV).1)
    (fun V hV => (hLocal false (n : ℤ) hn' V hV).1)
    (fun V hV => (hLocal true m hm V hV).2)
    (fun V hV => (hLocal false (n : ℤ) hn' V hV).2)
    (fun v hv => (hTest v).1 hv) (fun v hv => (hTest v).2 hv)
  exact hInt.1

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate NNReal
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualSampledLatticeSourceOnly (testWeight)
open RegularPositiveMeasureExhaustion20261102 RegularCumulativeShellPayment20261102
open ActualCuspDenominatorClasses20261110 (Parameters)
open private regularHeight signedRow from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
attribute [local instance] cuspMeasurable cuspSingleton sumSingleton

open OriginalPositiveMaassCentralTransform20261110 (signedRegularTransform)

/-- The first three convergence clauses of the original signed source trace
follow from its original test estimates and regular large sieve. The last
componentwise trace equality remains the explicitly cited external input. -/
theorem sourceTrace_of_classical_bounds
    {M H E : Type} [Countable M] [Countable H]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace H] [MeasurableSingletonClass H] [Fintype E]
    (z : ℕ+) (t : M → ℝ) (k : H → ℕ)
    (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ)
    (level : E → ℕ+) (lambda : E → ℝ) (RE : Bool → E → ℤ → ℂ)
    (Creg DN DM : ℝ≥0) (J₀ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (l : D4 → ℤ) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    {m : ℤ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n)
    (hTest : ∀ v : Index z M H,
      (|regularHeight t k v| ≤ regularBase Y₀ →
        ‖multiplier t k (decide (m < 0)) l Y₀ v‖ ≤
          (Creg * testWeight J₀ (l 0)) * (1 + |Real.log Y₀|) / (1 + Y₀)) ∧
      (regularBase Y₀ ≤ |regularHeight t k v| →
        ‖multiplier t k (decide (m < 0)) l Y₀ v‖ ≤
          (Creg * testWeight J₀ (l 0)) *
            (1 / (|regularHeight t k v| ^ 2 * Real.sqrt |regularHeight t k v|) +
              Y₀ / |regularHeight t k v| ^ 3)))
    (hSieve : ∀ (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L → ∀ (J : Finset ℕ) (b : ℕ → ℂ),
        (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
        let A (v : Index z M H) :=
          ∑ n ∈ J, b n * signedRow z RM RH one v (s * (n : ℤ))
        let C := spectralCut (regularHeight t k) V
        MemLp A 2 ((regularMeasure t).restrict C) ∧
        (∫ v in C, ‖A v‖ ^ 2 ∂regularMeasure t) ≤
          ((z.val : ℝ) * L * V) ^ δ * ((V ^ 2 + L / (z.val : ℝ)) *
            ((if one then DN else DM) * ∑ n ∈ J, ‖b n‖ ^ 2)))
    (hTrace :
      letI : NeZero z.val := ⟨z.property.ne'⟩
      let G := regularAtom (z := z) t k RM RH (decide (m < 0)) l Y₀ m n
      geometry z l Y₀ m n =
        (∑' v : M,
          ((1 / Real.cosh (Real.pi * t v) : ℝ) : ℂ) * G (.inl v)) +
        (∑' v : H,
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (∑ b : Parameters z, ∫ s, nativeContinuous b l Y₀ m n s) +
        exceptionalSum level lambda RE z l Y₀ m n) :
    sourceTrace z t k RM RH level lambda RE l Y₀ m n := by
  have hMultiplier : Measurable
      (multiplier (z := z.val) t k (decide (m < 0)) l Y₀) :=
    (measurable_of_countable _).sumElim
      ((measurable_of_countable _).sumElim
        (((signedRegularTransform_measurable (decide (m < 0)) l hY₀).comp
          measurable_snd).div_const 4))
  exact sourceTrace_of_regularAtom_integrable z t k RM RH level lambda RE l Y₀ hm hn
    (regularAtom_integrable_of_test_sieve z t k RM RH Creg DN DM J₀ hδ hδ'
      l hY₀ hm hn hMultiplier hTest hSieve) hTrace

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
