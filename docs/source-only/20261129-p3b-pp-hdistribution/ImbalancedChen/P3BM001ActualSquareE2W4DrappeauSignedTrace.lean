import ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
import ImbalancedChen.Part3OriginalPositiveMaassCentralTransform
import ImbalancedChen.Part3ActualPositiveHolomorphicWeights
import ImbalancedChen.Part3ActualPrescribedPositiveJ
import ImbalancedChen.Part3ExceptionalWeightExtension
import ImbalancedChen.P3BM001ActualSquareE2W4SignedPacketNormalization
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! F041, Appendix classical: apply the componentwise signed trace at the
original cusps to the precise measure and atom used in the packet return. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section

open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
open ActualCuspDenominatorClasses20261110 ActualContinuousClassFourier20261110
open ActualCriticalCuspEvaluation20261110 GeometricCriticalEisenstein20261123
open ActualContinuousCriticalPrefactor20261202
open OriginalPositiveMaassCentralTransform20261110 (signedRegularTransform)
open ActualPrescribedPositiveJ20261112 (exceptionalWeight)
open ActualOppositeBesselTransform20261112 (kTransform)
open ActualPositiveHolomorphicWeights20261112 (moment)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open P3NativePeriod64SamplingSourceOnly (D4)
open ActualPoissonNormalizedFSourceOnly (spectralArgument)
open OriginalNonzeroCuspOneSource20261102 (cuspOneMatrixSum)
open OriginalOppositeMarkedKuznetsov20261112 (modulusTerm)
open ExceptionalWeightExtension (tau)

local instance cuspMeasurable (z : ℕ) : MeasurableSpace (Parameters z) := ⊤
local instance cuspSingleton (z : ℕ) : MeasurableSingletonClass (Parameters z) :=
  ⟨fun _ => trivial⟩

local instance sumSingleton (A B : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] :
    MeasurableSingletonClass (A ⊕ B) :=
  ⟨fun v => by
    cases v with
    | inl a => simpa only [Set.image_singleton] using (MeasurableSet.singleton a).inl_image
    | inr b => simpa only [Set.image_singleton] using (MeasurableSet.singleton b).inr_image⟩

abbrev Index (z : ℕ) (M H : Type*) := M ⊕ (H ⊕ (Parameters z × ℝ))

private def embedCusp (M H : Type*) {z : ℕ} (b : Parameters z) :
    ℝ → Index z M H := fun t => .inr (.inr (b, t))

private theorem inrEmbedding {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] :
    MeasurableEmbedding (@Sum.inr A B) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩

private theorem embedCusp_measurableEmbedding {M H : Type*}
    [MeasurableSpace M] [MeasurableSpace H] {z : ℕ} (b : Parameters z) :
    MeasurableEmbedding (embedCusp M H b) :=
  inrEmbedding.comp (inrEmbedding.comp (measurableEmbedding_prodMk_left b))

/-- Normalized Maass and holomorphic atoms, with the actual incoming continuous cusps. -/
def regularMeasure {z : ℕ} {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    (t : M → ℝ) : Measure (Index z M H) :=
  (Measure.sum fun v : M => ENNReal.ofReal (1 / Real.cosh (Real.pi * t v)) •
    Measure.dirac (.inl v)) +
  (Measure.sum fun v : H => ENNReal.ofReal (1 / (2 * Real.pi)) •
    Measure.dirac (.inr (.inl v))) +
  (Measure.sum fun b : Parameters z =>
    Measure.map (embedCusp M H b) (ENNReal.ofReal (1 / Real.pi) • volume))

/-- The signed observing rows. Holomorphic coefficients are extended by zero
at nonpositive indices. The two weight-zero rows keep their signed arguments. -/
def row {z : ℕ} [NeZero z] {M H : Type*}
    (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ) (one : Bool) :
    Index z M H → ℤ → ℂ
  | .inl v, m => RM one v m
  | .inr (.inl v), m => if 0 < m then RH one v m.toNat else 0
  | .inr (.inr b), m => printedR b.1 one m b.2

/-- Drappeau (4.9)--(4.11), with the Fourier normalizations of
the frozen regular measure. The continuous factor is divided by four. -/
def multiplier {z : ℕ} {M H : Type*} (t : M → ℝ) (k : H → ℕ)
    (opposite : Bool) (l : D4 → ℤ) (Y₀ : ℝ) : Index z M H → ℂ
  | .inl v => signedRegularTransform opposite l Y₀ (t v)
  | .inr (.inl v) =>
      if opposite then 0 else 2 * I ^ k v * moment (k v - 1) (spectralTest l Y₀)
  | .inr (.inr b) => signedRegularTransform opposite l Y₀ b.2 / 4

/-- The classical Eisenstein integrand of (4.16) and (4.18), using the
Whittaker Fourier rows before conversion to the frozen norm. -/
def nativeContinuous {z : ℕ} [NeZero z] (b : Parameters z)
    (l : D4 → ℤ) (Y₀ : ℝ) (m : ℤ) (n : ℕ) (t : ℝ) : ℂ :=
  signedRegularTransform (decide (m < 0)) l Y₀ t / (Real.cosh (Real.pi * t) : ℂ) *
    nativeR b true m t * conj (nativeR b false (n : ℤ) t)

def exceptionalMultiplier (l : D4 → ℤ) (Y₀ : ℝ) (m : ℤ) (lambda : ℝ) : ℂ :=
  if decide (m < 0) then 8 * kTransform ((tau lambda : ℂ) / 2) (spectralTest l Y₀)
  else exceptionalWeight (spectralTest l Y₀) (tau lambda / 2) /
    (Real.cos (Real.pi * (tau lambda / 2)) : ℂ)

private theorem normalized_continuous {z : ℕ} [NeZero z] (b : Parameters z)
    (l : D4 → ℤ) (Y₀ : ℝ) {m : ℤ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    nativeContinuous b l Y₀ m n t =
      signedRegularTransform (decide (m < 0)) l Y₀ t *
        printedR b true m t * conj (printedR b false (n : ℤ) t) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hg : conj (gammaScale (criticalPoint t)) * gammaScale (criticalPoint t) =
      (Real.cosh (Real.pi * t) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    exact congrArg Complex.ofReal (critical_prefactor_norm_sq t)
  have hc : (Real.cosh (Real.pi * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  unfold nativeContinuous
  rw [nativeR_eq_geometric b true m hm, nativeR_eq_geometric b false (n : ℤ) hn', map_mul]
  calc
    _ = signedRegularTransform (decide (m < 0)) l Y₀ t /
        (Real.cosh (Real.pi * t) : ℂ) *
        (conj (gammaScale (criticalPoint t)) * gammaScale (criticalPoint t)) *
        printedR b true m t * conj (printedR b false (n : ℤ) t) := by ring
    _ = _ := by rw [hg, div_mul_cancel₀ _ hc]

def regularAtom {z : ℕ+} {M H : Type*}
    (t : M → ℝ) (k : H → ℕ) (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ)
    (opposite : Bool) (l : D4 → ℤ) (Y₀ : ℝ) (m : ℤ) (n : ℕ) (v : Index z M H) : ℂ :=
  letI : NeZero z.val := ⟨z.property.ne'⟩
  multiplier t k opposite l Y₀ v * row RM RH true v m *
    conj (row RM RH false v (n : ℤ))

def geometry (z : ℕ+) (l : D4 → ℤ) (Y₀ : ℝ) (m : ℤ) (n : ℕ) : ℂ :=
  ∑' c : ℕ+, modulusTerm (spectralTest l Y₀) z n m c

def exceptionalSum {E : Type*} [Fintype E] (level : E → ℕ+) (lambda : E → ℝ)
    (RE : Bool → E → ℤ → ℂ) (z : ℕ+) (l : D4 → ℤ) (Y₀ : ℝ) (m : ℤ) (n : ℕ) : ℂ :=
  ∑ v ∈ Finset.univ.filter (fun v => level v = z),
    exceptionalMultiplier l Y₀ m (lambda v) * RE true v m *
      conj (RE false v (n : ℤ))

/-- Drappeau Lemma 4.5, (4.13)--(4.19), at the actual cusps and signed
nonzero marks. The separate sums are taken on the same classical basis
and cusp rows as the large sieves. Their absolute convergence is explicit. -/
def sourceTrace {M H E : Type*} [Fintype E] (z : ℕ+)
    (t : M → ℝ) (k : H → ℕ) (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ)
    (level : E → ℕ+) (lambda : E → ℝ) (RE : Bool → E → ℤ → ℂ)
    (l : D4 → ℤ) (Y₀ : ℝ) (m : ℤ) (n : ℕ) : Prop :=
  letI : NeZero z.val := ⟨z.property.ne'⟩
  let G := regularAtom (z := z) t k RM RH (decide (m < 0)) l Y₀ m n
  Summable (fun v : M => (1 / Real.cosh (Real.pi * t v)) * ‖G (.inl v)‖) ∧
  Summable (fun v : H => (1 / (2 * Real.pi)) * ‖G (.inr (.inl v))‖) ∧
  (∀ b : Parameters z, Integrable (nativeContinuous b l Y₀ m n)) ∧
  geometry z l Y₀ m n =
    (∑' v : M, ((1 / Real.cosh (Real.pi * t v) : ℝ) : ℂ) * G (.inl v)) +
    (∑' v : H, ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))) +
    ((1 / (4 * Real.pi) : ℝ) : ℂ) *
      (∑ b : Parameters z, ∫ s, nativeContinuous b l Y₀ m n s) +
    exceptionalSum level lambda RE z l Y₀ m n

set_option maxHeartbeats 1400000 in
/-- Convert the signed componentwise source to the regular measure and
the original level filter of the exceptional consumers. -/
theorem termwise_trace {M H E : Type*} [Countable M] [Countable H]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace H] [MeasurableSingletonClass H] [Fintype E]
    (z : ℕ+) (t : M → ℝ) (k : H → ℕ)
    (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ)
    (level : E → ℕ+) (lambda : E → ℝ) (RE : Bool → E → ℤ → ℂ)
    (l : D4 → ℤ) (Y₀ : ℝ) {m : ℤ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n)
    (hSource : sourceTrace z t k RM RH level lambda RE l Y₀ m n) :
    let G := regularAtom (z := z) t k RM RH (decide (m < 0)) l Y₀ m n
    Integrable G (regularMeasure t) ∧
      geometry z l Y₀ m n = (∫ v, G v ∂regularMeasure t) +
        exceptionalSum level lambda RE z l Y₀ m n := by
  classical
  obtain ⟨hM, hH, hE, hTrace⟩ := hSource
  let : NeZero z.val := ⟨z.property.ne'⟩
  intro G
  let μM : Measure (Index z M H) := Measure.sum fun v : M =>
    ENNReal.ofReal (1 / Real.cosh (Real.pi * t v)) • Measure.dirac (.inl v)
  let μH : Measure (Index z M H) := Measure.sum fun v : H =>
    ENNReal.ofReal (1 / (2 * Real.pi)) • Measure.dirac (.inr (.inl v))
  let μE (b : Parameters z) :=
    Measure.map (embedCusp M H b) (ENNReal.ofReal (1 / Real.pi) • volume)
  have hmp (v : M) : 0 ≤ 1 / Real.cosh (Real.pi * t v) :=
    div_nonneg zero_le_one (Real.cosh_pos _).le
  have hhp : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hcp : 0 ≤ 1 / Real.pi := by positivity
  have iM : Integrable G μM := integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    (by simpa only [ENNReal.toReal_ofReal, hmp] using hM)
  have iH : Integrable G μH := integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    (by simpa only [ENNReal.toReal_ofReal hhp] using hH)
  have hG (b : Parameters z) (s : ℝ) :
      G (embedCusp M H b s) = nativeContinuous b l Y₀ m n s / 4 := by
    rw [normalized_continuous b l Y₀ hm hn s]
    change (signedRegularTransform (decide (m < 0)) l Y₀ s / 4) *
        printedR b true m s * conj (printedR b false (n : ℤ) s) = _
    ring
  have iE (b : Parameters z) : Integrable G (μE b) := by
    apply (embedCusp_measurableEmbedding b).integrable_map_iff.mpr
    change Integrable (fun s => G (embedCusp M H b s)) _
    simp_rw [hG]
    exact
      ((hE b).div_const (4 : ℂ)).smul_measure (c := ENNReal.ofReal (1 / Real.pi))
        ENNReal.ofReal_ne_top
  have iEs : Integrable G (Measure.sum μE) :=
    integrable_sum_measure iE (summable_of_hasFiniteSupport (Set.toFinite _))
  change Integrable G (μM + μH + Measure.sum μE) ∧
    geometry z l Y₀ m n = (∫ v, G v ∂(μM + μH + Measure.sum μE)) +
      exceptionalSum level lambda RE z l Y₀ m n
  refine ⟨(iM.add_measure iH).add_measure iEs, ?_⟩
  have hMaass :
      (∫ v, G v ∂μM) = ∑' v : M, ((1 / Real.cosh (Real.pi * t v) : ℝ) : ℂ) * G (.inl v) := by
    unfold μM
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal, hmp, Complex.real_smul]
  have hHol :
      (∫ v, G v ∂μH) = ∑' v : H, ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v)) := by
    unfold μH
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal hhp, Complex.real_smul]
  have hC (b : Parameters z) :
      (∫ v, G v ∂μE b) =
        ((1 / (4 * Real.pi) : ℝ) : ℂ) * ∫ s, nativeContinuous b l Y₀ m n s := by
    rw [show μE b = Measure.map (embedCusp M H b)
      (ENNReal.ofReal (1 / Real.pi) • volume) from rfl,
      (embedCusp_measurableEmbedding b).integral_map,
      integral_smul_measure]
    simp only [ENNReal.toReal_ofReal hcp, Complex.real_smul, hG, integral_div, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hCont :
      (∫ v, G v ∂Measure.sum μE) =
        ((1 / (4 * Real.pi) : ℝ) : ℂ) * ∑ b : Parameters z, ∫ s, nativeContinuous b l Y₀ m n s := by
    rw [integral_sum_measure iEs, tsum_fintype]
    simp_rw [hC, Finset.mul_sum]
  rw [integral_add_measure (iM.add_measure iH) iEs, integral_add_measure iM iH,
    hMaass, hHol, hCont]
  exact hTrace

open Finset CommonIntervalFourier
open ActualPoissonNormalizedFSourceOnly (spectralScale)

/-- Supply the actual `hTrace` of the full-cusp packet on its original
key fibre and common interval, from the registered componentwise input.
The holomorphic mask, conjugation, level fibre, and sign in the
exceptional scalar are all the ones used by the existing consumer. -/
theorem actual_packet_trace
    {M H : ℕ+ → Type*} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    {E : Type*} [Fintype E]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (level : E → ℕ+) (lambda : E → ℝ) (RE : Bool → E → ℤ → ℂ)
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H₀ : ℝ)
    (p : F041W4Block) (Y Z X : ℝ) (r ν : ℕ)
    (negativeU negativeM : Bool) (l : D4 → ℤ) (hRes : a.residue ≠ 0)
    (levels : Finset ℕ+) :
    let T := f041SignedDyadicBetaCarrier a k S i y H₀ p Y Z negativeU
    let Eν := f041CoprimePacketFibre a T ν
    let Ez (z : ℕ+) := Eν.filter (fun q => q.2 = z.val)
    let I := commonBlock (f041CommonPoissonCutoff ((2 : ℝ)^p.1) ((2 : ℝ)^p.2.1) X) r
    let Y₀ := spectralScale (a.residue.natAbs : ℝ) ((2 : ℝ)^r) Y Z ((2 : ℝ)^p.2.1)
    let sgn : ℤ := (if negativeM then -1 else 1) * a.residue.sign *
      (if negativeU then -1 else 1)
    let mark (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
    ν ∈ f041CoprimePacketIndices a T →
    (∀ z ∈ levels, ∀ q ∈ Ez z, ∀ n ∈ I, mark q ≠ 0 → 0 < n →
      sourceTrace z (t z) (khol z) (RM z) (RH z) level lambda RE l Y₀ (mark q) n) →
    ∀ z ∈ levels, ∀ q ∈ Ez z, ∀ n ∈ I,
      let R := regularAtom (z := z) (t z) (khol z) (RM z) (RH z)
        (decide (sgn < 0)) l Y₀ (mark q) n
      Integrable R (regularMeasure (t z)) ∧
      (∑' c : ℕ, if hgate : 0 < c ∧ q.2.Coprime c then
        letI : NeZero c := ⟨hgate.1.ne'⟩
        ((1 / ((c : ℝ) * Real.sqrt (q.2 : ℝ)) : ℝ) : ℂ) *
          spectralTest l Y₀ (spectralArgument 1 n (mark q).natAbs q.2 c) *
            cuspOneMatrixSum q.2 c hgate.2 (n : ℤ) (mark q)
        else 0) =
      (∫ v, R v ∂regularMeasure (t z)) +
        ∑ v ∈ univ.filter (fun v => level v = z),
          exceptionalMultiplier l Y₀ (mark q) (lambda v) * RE true v (mark q) *
            conj (RE false v (n : ℤ)) := by
  intro T Eν Ez I Y₀ sgn mark hν hSource z hz q hq n hn R
  obtain ⟨hqν, hqz⟩ := mem_filter.mp hq
  have hm := f041ActualBeta_signedPacketNormalization a k S i y p₁ t₀ H₀ p Y Z negativeU
    negativeM l hRes ν q hν hqν
  have hmSign : (mark q).sign = sgn := hm.2.2.2.1
  have hm0 : mark q ≠ 0 := by
    intro hzero
    have hCases : (mark q).sign = 1 ∨ (mark q).sign = -1 := hm.2.2.1
    simp [hzero] at hCases
  have hneg : (mark q < 0) = (sgn < 0) := propext (by
    simp only [lt_iff_not_ge, ← hmSign, Int.sign_nonneg_iff])
  have hn0 : 0 < n := (pow_pos (by decide : 0 < (2 : ℕ)) r).trans_le (mem_Ico.mp hn).1
  have h := termwise_trace z (t z) (khol z) (RM z) (RH z) level lambda RE l Y₀ hm0 hn0
    (hSource z hz q hq n hn hm0 hn0)
  simpa only [R, hneg, geometry, f041B15_modulusTerm_tsum_eq, exceptionalSum, hqz] using h

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
