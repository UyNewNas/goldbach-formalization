import ImbalancedChen.P3BM001ActualContinuousPacket
import ImbalancedChen.P3BM001ActualSquareE2W4TraceConvergence
import ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
import Batteries.Tactic.OpenPrivate

/-! Acceptance-only check: the new continuous packet and accepted convergence suppliers reach the original
F041 production theorem. All original external bounds and the componentwise
trace equality remain explicit; no full ClassicalInputs value is assumed. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate NNReal
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualSampledLatticeSourceOnly (testWeight)
open CommonIntervalFourier RegularPositiveMeasureExhaustion20261102
open RegularCumulativeShellPayment20261102 SpectralReturn25
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly
open ActualCuspDenominatorClasses20261110 (Parameters)

open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

attribute [local instance] mediumCuspMeasurable

/-- The original F041 root consumes the proved continuous packet and accepted
trace convergence. Only the packet constant is enlarged uniformly from CR to
CRFull; all other original bounds, the trace equality and arithmetic data remain. -/
private theorem checked_f041_from_discrete_packet_and_classical_bounds
    {ι : Type*} (F : ι → MediumAtom) (B C₀ J₀ : ℕ) {σ κ c₀ : ℝ}
    (hJ : 2 ≤ J₀) (hσ : 0 < σ) (hσmax : σ < 1 / 100) (hκ : 0 ≤ κ)
    (hκmax : κ ≤ σ / 100) (hc₀ : 0 < c₀)
    (hAdm : ∀ i, MediumAdmissible B σ κ c₀ (F i)) (hSW : UniformAuxiliarySW F C₀)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (Creg CR CE CA CJ DN DM : ℝ≥0) :
    let δ : ℝ := min (1 / 4 : ℝ) (((σ / 280) / 8) / (44 * (κ + 120)))
    ∀
    (_hTest : ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y₀ : ℝ}, 0 < Y₀ →
    ∀ v : Index z (M z) (H z),
      (|regularHeight (t z) (khol z) v| ≤ regularBase Y₀ →
        ‖multiplier (t z) (khol z) opp l Y₀ v‖ ≤
          (Creg * testWeight J₀ (l 0)) * (1 + |Real.log Y₀|) / (1 + Y₀)) ∧
      (regularBase Y₀ ≤ |regularHeight (t z) (khol z) v| →
        ‖multiplier (t z) (khol z) opp l Y₀ v‖ ≤ (Creg * testWeight J₀ (l 0)) *
          (1 / (|regularHeight (t z) (khol z) v| ^ 2 *
            Real.sqrt |regularHeight (t z) (khol z) v|) +
            Y₀ / |regularHeight (t z) (khol z) v| ^ 3)))
    (_hSieve : ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
    ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L → ∀ (J : Finset ℕ) (b : ℕ → ℂ),
      (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
      let A (v : Index z (M z) (H z)) :=
        ∑ n ∈ J, b n * signedRow z (RM z) (RH z) one v (s * (n : ℤ))
      let C := spectralCut (regularHeight (t z) (khol z)) V
      MemLp A 2 ((regularMeasure (t z)).restrict C) ∧
      (∫ v in C, ‖A v‖ ^ 2 ∂regularMeasure (t z)) ≤
        ((z.val : ℝ) * L * V) ^ δ * ((V ^ 2 + L / (z.val : ℝ)) *
          ((if one then DN else DM) * ∑ n ∈ J, ‖b n‖ ^ 2)))
    (_hDiscretePacket : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
    ∀ (V : ℝ), 1 ≤ V → ∀ (A : ℕ), 0 < A → A.Coprime z.val →
    ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
    let C := spectralCut (regularHeight (t z) (khol z)) V
    (∫ v in C, ‖∑ n ∈ J, b n * dephase s A z n *
        signedRow z (RM z) (RH z) true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2
        ∂regularDiscreteMeasure (t z)) ≤
      (CR * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
      (∫ v in C, ‖∑ n ∈ J, b n * dephase s 1 z n *
        signedRow z (RM z) (RH z) true v (s * (n : ℤ))‖ ^ 2
        ∂regularDiscreteMeasure (t z)))
    (_hGap : ∀ z (v : E z), (975 : ℝ) / 4096 ≤ lambda z v ∧ lambda z v < 1 / 4)
    (_hExceptionalPacket : ∀ (levels : Finset ℕ+) (z : ℕ+) (s : ℤ),
    s = 1 ∨ s = -1 → ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ W : ℝ, 0 ≤ W →
    ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      let S := (univ : Finset (ExceptionalOn E levels)).filter (fun v => v.1.val.val = z.val)
      (∑ v ∈ S, W ^ tau (lambda v.1.val v.2) *
        ‖∑ n ∈ J, b n * dephase s A z n *
          RE v.1.val true v.2 (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      (CE * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
      (∑ v ∈ S, W ^ tau (lambda v.1.val v.2) *
        ‖∑ n ∈ J, b n * dephase s 1 z n *
          RE v.1.val true v.2 (s * (n : ℤ))‖ ^ 2))
    (_hExceptionalFixed : ∀ (levels : Finset ℕ+) (z : ℕ+) (s : ℤ),
    s = 1 ∨ s = -1 → ∀ L : ℝ, 1 / 2 ≤ L →
    ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
      (∑ v ∈ (univ : Finset (ExceptionalOn E levels)).filter (fun v => v.1.val.val = z.val),
        (max 1 ((z.val : ℝ) / L)) ^ tau (lambda v.1.val v.2) *
          ‖∑ n ∈ J, b n * RE v.1.val true v.2 (s * (n : ℤ))‖ ^ 2) ≤
      (CA * ((z.val : ℝ) * L) ^ δ) * (1 + L / (z.val : ℝ)) * ∑ n ∈ J, ‖b n‖ ^ 2)
    (_hExceptionalAverage : ∀ (levels : Finset ℕ+) (J : Finset ℕ) (N Q ω : ℝ),
    1 / 2 ≤ N → 1 / 2 ≤ Q → (∀ m : ℕ, m ∈ J ↔ (m : ℝ) ∈ Set.Ioc N (2 * N)) →
    levelEnergy J ω (threshold N Q)
      (fun v : ExceptionalOn E levels => tau (lambda v.1.val v.2))
      (fun v n => RE v.1.val false v.2 (n : ℤ)) (fun v => v.1.val.val) Q ≤
      (CJ * (Q * N) ^ δ) * N * (N + Q))
    (_hTraceEq : ∀ (levels : Finset ℕ+) (z : ℕ+), z ∈ levels →
      ∀ (l : D4 → ℤ) {Y₀ : ℝ}, 0 < Y₀ →
      ∀ (m : ℤ), m ≠ 0 → ∀ (n : ℕ), 0 < n →
      letI : NeZero z.val := ⟨z.property.ne'⟩
      let G := regularAtom (z := z) (t z) (khol z) (RM z) (RH z)
        (decide (m < 0)) l Y₀ m n
      geometry z l Y₀ m n =
        (∑' v : M z,
          ((1 / Real.cosh (Real.pi * t z v) : ℝ) : ℂ) * G (.inl v)) +
        (∑' v : H z,
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (∑ b : Parameters z, ∫ s, nativeContinuous b l Y₀ m n s) +
        exceptionalSum
          (fun v : ExceptionalOn E levels => v.1.val)
          (fun v : ExceptionalOn E levels => lambda v.1.val v.2)
          (fun one (v : ExceptionalOn E levels) => RE v.1.val one v.2)
          z l Y₀ m n),
    RestrictedMediumTarget F := by
  intro δ hTest hSieve hDiscretePacket hGap hExceptionalPacket
    hExceptionalFixed hExceptionalAverage hTraceEq
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have hδ' : δ ≤ 1 / 4 := by
    dsimp [δ]
    exact min_le_left _ _
  obtain ⟨CRFull, _hCRFull, hPacket⟩ := regularPacket_of_discrete CR hδ
  let hClassical : ClassicalInputs M H E t khol RM RH lambda RE J₀ δ :=
    { Creg := Creg
      CR := CRFull
      CE := CE
      CA := CA
      CJ := CJ
      DN := DN
      DM := DM
      trace := by
        intro levels z hz l Y₀ hY m hm n hn
        exact sourceTrace_of_classical_bounds z (t z) (khol z) (RM z) (RH z)
          (fun v : ExceptionalOn E levels => v.1.val)
          (fun v : ExceptionalOn E levels => lambda v.1.val v.2)
          (fun one (v : ExceptionalOn E levels) => RE v.1.val one v.2)
          Creg DN DM J₀ hδ hδ' l hY hm hn
          (hTest z (decide (m < 0)) l hY) (hSieve z)
          (hTraceEq levels z hz l hY m hm n hn)
      test := hTest
      regularSieve := hSieve
      regularPacket := by
        intro z s hs V hV A hA hAz J b hJn
        exact hPacket z (t z) (khol z) (RM z) (RH z)
          (fun s hs V L hV hL J b hJ => (hSieve z true s hs V L hV hL J b hJ).1)
          s hs V hV A hA hAz J b hJn
          (hDiscretePacket z s hs V hV A hA hAz J b hJn)
      gap := hGap
      exceptionalPacket := hExceptionalPacket
      exceptionalFixed := hExceptionalFixed
      exceptionalAverage := hExceptionalAverage }
  exact f041RestrictedMedium_of_classical_spectral_inputs
    F B C₀ J₀ hJ hσ hσmax hκ hκmax hc₀ hAdm hSW
    t khol RM RH lambda RE hClassical

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
