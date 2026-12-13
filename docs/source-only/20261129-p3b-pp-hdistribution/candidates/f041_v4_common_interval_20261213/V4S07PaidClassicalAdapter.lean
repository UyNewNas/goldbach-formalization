import V4S07PaidMediumRoot
import V4S07RawR22
import ImbalancedChen.Part3ActualOrdinaryTestApplication
import ImbalancedChen.Part3ActualMaassPacketApplication
import ImbalancedChen.Part3ActualExceptionalPacketApplication
import ImbalancedChen.Part3ActualSignedTraceApplication
import ImbalancedChen.Part3ActualExceptionalFixedApplication
import ImbalancedChen.Part3ActualExceptionalAverageApplication
import ImbalancedChen.Part3ActualRegularSieveApplication
import ImbalancedChen.Part3ActualRegularPacketAssembly
import ImbalancedChen.P3BM001ActualSquareE2W4TraceConvergence
import ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
import Batteries.Tactic.OpenPrivate

/-! Acceptance-only application of the registered S05 components. The original
full Maass, canonical H and native continuous bounds replace hSieve. Original
M/E basis applicability, trace, other spectral inputs and arithmetic data
remain explicit. The accepted packet and convergence suppliers are reused. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal NNReal MatrixGroups
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualSampledLatticeSourceOnly (testWeight)
open CommonIntervalFourier RegularPositiveMeasureExhaustion20261102
open RegularCumulativeShellPayment20261102 SpectralReturn25
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly
open ActualCuspDenominatorClasses20261110 (Parameters)
open OriginalHolomorphicPeterssonSpace20261112 (Forms)
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalHolomorphicCuspFrames20261110 (sieveCoeff)
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)

open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

attribute [local instance] mediumCuspMeasurable
  holomorphicMeasurable holomorphicSingleton

local instance positiveLevelNeZero (z : ℕ+) : NeZero z.val := ⟨z.property.ne'⟩

/-- The original F041 root consumes the full S05 application and the previously
accepted packet assembly. Only the registered raw component bounds are input;
no applied regularSieve, local MemLp or complete ClassicalInputs is assumed. -/
private theorem checked_f041_from_classical_envelopes_and_packets_v4_paid
    {ι : Type*} (F : ι → MediumAtom) (B C₀ J₀ : ℕ) {σ κ c₀ : ℝ}
    (hJ : 4 ≤ J₀) (hσ : 0 < σ) (hσmax : σ < 1 / 100) (hκ : 0 ≤ κ)
    (hκmax : κ ≤ σ / 100) (hc₀ : 0 < c₀)
    (hAdm : ∀ i, MediumAdmissible B σ κ c₀ (F i)) (hSW : UniformAuxiliarySW F C₀)
    {M E : ℕ+ → Type} [∀ z, Countable (M z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (RM : ∀ z, Bool → M z → ℤ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    {ν : ℕ+ → ℕ → Type*} [∀ z j, Fintype (ν z j)]
    {ιH τH : ∀ z j, ν z j → Type*}
    [∀ z j a, Fintype (ιH z j a)] [∀ z j a, Fintype (τH z j a)]
    (S : ∀ z j, ν z j → Submodule ℂ (Forms z.val (j + 1)))
    (e : ∀ z j a, OrthonormalBasis (ιH z j a) ℂ (S z j a))
    (f : ∀ z j a, τH z j a → S z j a)
    (ξ : ∀ z j a, ιH z j a → τH z j a → ℂ)
    (lam : ∀ z, ℕ → ∀ j a, τH z j a → ℂ)
    (Xi0 CD CB KMABL KABL CA CJ CSieve : ℝ≥0) :
    let δ : ℝ := min (1 / 4 : ℝ) (((σ / 280) / 8) / (44 * (κ + 120)))
    ∀
    (_hOrth : ∀ z j, Orthonormal ℂ
      (fun p : Σ a, ιH z j a => (e z j p.1 p.2 : Forms z.val (j + 1))))
    (_hSpan : ∀ z j, Submodule.span ℂ
      (Set.range (fun p : Σ a, ιH z j a =>
        (e z j p.1 p.2 : Forms z.val (j + 1)))) = ⊤)
    (_hf : ∀ z j a d, ‖f z j a d‖ = 1)
    (_hExpand : ∀ z j a i, e z j a i = ∑ d, ξ z j a i d • f z j a d)
    (_hCoeff : ∀ z j a i d, ‖ξ z j a i d‖ ≤
      (Xi0 : ℝ) * (z.val : ℝ) ^ (δ / 4))
    (_hCardBasis : ∀ z j a, Fintype.card (ιH z j a) ≤ z.val.divisors.card)
    (_hCardDilations : ∀ z j a, Fintype.card (τH z j a) ≤ z.val.divisors.card)
    (_hLam : ∀ (z : ℕ+) (A : ℕ), 0 < A → A.Coprime z.val →
      ∀ j a d, ‖lam z A j a d‖ ≤ (A.divisors.card : ℝ))
    (_hABL : ∀ (z : ℕ+) (A : ℕ), 0 < A → A.Coprime z.val →
      ∀ j a d (n : ℕ), 0 < n → n.Coprime A →
      sieveCoeff z.val (NeZero.pos z.val) (j + 1)
          (f z j a d : Forms z.val (j + 1)) cuspOneMatrix (A * n) =
        lam z A j a d * P3Period64NativeReconstructionSourceOnly.e
          (((A : ℝ) - 1) * n / z.val) *
          sieveCoeff z.val (NeZero.pos z.val) (j + 1)
            (f z j a d : Forms z.val (j + 1)) cuspOneMatrix n)
    (_hD : ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y : ℝ}, 0 < Y →
      ∀ v : Index z (M z) (HolomorphicIndex z.val),
      ‖multiplier (t z) (holomorphicWeight z.val) opp l Y v‖ ≤
        (CD * testWeight 4 (l 0)) *
          ordinaryDrappeauEnvelope Y |regularHeight (t z) (holomorphicWeight z.val) v|)
    (_hB : ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y : ℝ}, 0 < Y → Y < 1/64 →
      ∀ v : Index z (M z) (HolomorphicIndex z.val),
      1 ≤ |regularHeight (t z) (holomorphicWeight z.val) v| →
      ‖multiplier (t z) (holomorphicWeight z.val) opp l Y v‖ ≤
        (CB * testWeight 4 (l 0)) *
          (1 / (|regularHeight (t z) (holomorphicWeight z.val) v| ^ 2 *
            Real.sqrt |regularHeight (t z) (holomorphicWeight z.val) v|) +
            Y / |regularHeight (t z) (holomorphicWeight z.val) v| ^ 3))
    (_hRawMaass : ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (K L : ℝ), 1 ≤ K → 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
        classicalMaassEnergy (t z) (RM z) (lambda z) (RE z) one s K L a ≤
          ENNReal.ofReal ((CSieve : ℝ) * (K ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) *
            ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2))
    (_hRawHolomorphic : ∀ (z : ℕ+) (one : Bool) (K L : ℝ),
      1 ≤ K → 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
        classicalHolomorphicEnergy z one K L a ≤
          ENNReal.ofReal ((CSieve : ℝ) * (K ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) *
            ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2))
    (_hRawContinuous : ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (K L : ℝ), 1 ≤ K → 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
        classicalContinuousEnergy z one s K L a ≤
          ENNReal.ofReal ((CSieve : ℝ) * (K ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) *
            ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2))
    (_hMaassPacket : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (V : ℝ), 1 ≤ V → ∀ (A : ℕ), 0 < A → A.Coprime z.val →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      classicalMaassPacketEnergy (t z) (RM z) z s V A J b ≤
      ENNReal.ofReal (((KMABL : ℝ) * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7 / 32 : ℝ)) *
        classicalMaassPacketEnergy (t z) (RM z) z s V 1 J b)
    (_hGap : ∀ z (v : E z), (975 : ℝ) / 4096 ≤ lambda z v ∧ lambda z v < 1 / 4)
    (_hExceptionalPacket : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ W : ℝ, 0 ≤ W →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s A z n * RE z true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      ((KABL : ℝ) * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7 / 32 : ℝ) *
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s 1 z n * RE z true v (s * (n : ℤ))‖ ^ 2))
    (_hExceptionalFixed : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ L : ℝ, 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
      (∑ v : E z, (max 1 ((z.val : ℝ) / L)) ^ tau (lambda z v) *
        ‖∑ n ∈ classicalSieveInterval L, a n * RE z true v (s * (n : ℤ))‖ ^ 2) ≤
      (CA * ((z.val : ℝ) * L) ^ δ) * (1 + L / (z.val : ℝ)) *
        ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2)
    (_hExceptionalAverageHalf : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
        ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^(δ/2))*N*(N+Q))
    (_hTraceEq : ∀ (z : ℕ+),
      ∀ (l : D4 → ℤ) {Y₀ : ℝ}, 0 < Y₀ →
      ∀ (m : ℤ), m ≠ 0 → ∀ (n : ℕ), 0 < n →
      letI : NeZero z.val := ⟨z.property.ne'⟩
      let G := regularAtom (z := z) (t z) (holomorphicWeight z.val) (RM z) (holomorphicRow z.val)
        (decide (m < 0)) l Y₀ m n
      geometry z l Y₀ m n =
        (∑' v : M z,
          ((1 / Real.cosh (Real.pi * t z v) : ℝ) : ℂ) * G (.inl v)) +
        (if 0 < m then OriginalHolomorphicWeightSum20261112.holSpectrum z.val n m.natAbs
          (P3Period64NativeReconstructionSourceOnly.spectralTest l Y₀) else 0) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (∑ b : Parameters z, ∫ s, nativeContinuous b l Y₀ m n s) +
        (∑ v : E z, exceptionalMultiplier l Y₀ m (lambda z v) *
          RE z true v m * conj (RE z false v (n : ℤ)))),
    RestrictedMediumTarget F := by
  intro δ hOrth hSpan hf hExpand hCoeff hCardBasis hCardDilations hLam hABL
    hD hB hRawMaass hRawHolomorphic hRawContinuous hMaassPacket hGap hExceptionalPacket
    hExceptionalFixed hExceptionalAverageHalf hTraceEq
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ' : δ ≤ 1 / 4 := by
    dsimp [δ]
    exact min_le_left _ _
  let DN : ℝ≥0 := classicalSieveConstant CSieve δ
  let DM : ℝ≥0 := DN
  have hSieve : ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
    ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L → ∀ (J : Finset ℕ) (b : ℕ → ℂ),
      (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
      let A (v : Index z (M z) (HolomorphicIndex z.val)) :=
        ∑ n ∈ J, b n * signedRow z (RM z) (holomorphicRow z.val) one v (s * (n : ℤ))
      let C := spectralCut (regularHeight (t z) (holomorphicWeight z.val)) V
      MemLp A 2 ((regularMeasure (t z)).restrict C) ∧
      (∫ v in C, ‖A v‖ ^ 2 ∂regularMeasure (t z)) ≤
        ((z.val : ℝ) * L * V) ^ δ * ((V ^ 2 + L / (z.val : ℝ)) *
          ((if one then DN else DM) * ∑ n ∈ J, ‖b n‖ ^ 2)) := by
    simpa only [DN, DM, ite_self] using
      regularSieve_of_classical_components CSieve hδ t RM lambda RE
        hRawMaass hRawHolomorphic hRawContinuous
  obtain ⟨CM, hMP⟩ := maassPacket_of_classical t RM KMABL hδ
    (fun z s hs V L hV hL J b hJ => (hSieve z true s hs V L hV hL J b hJ).1) hMaassPacket
  obtain ⟨CRFull, _hCRFull, hPacket⟩ := regularPacket_of_maass Xi0 CM hδ
  obtain ⟨CE, hEP⟩ := exceptionalPacket_of_local_ABL lambda RE KABL hδ hExceptionalPacket
  obtain ⟨Creg, hTest⟩ := ordinaryTest_of_classical_envelopes t CD CB J₀ hJ hD hB
  have hExceptionalAverage := v4_s07_raw_R22_of_half_exponent lambda RE CJ hδ.le hExceptionalAverageHalf
  let hClassical : ClassicalInputs M (fun z => HolomorphicIndex z.val) E
      t (fun z => holomorphicWeight z.val) RM (fun z => holomorphicRow z.val)
      lambda RE J₀ δ :=
    { Creg := Creg
      CR := CRFull
      CE := CE
      CA := CA
      CJ := v4_s07_enlargedCJ CJ δ
      DN := DN
      DM := DM
      trace := by
        intro levels z hz l Y₀ hY m hm n hn
        exact sourceTrace_of_classical_bounds z (t z) (holomorphicWeight z.val) (RM z) (holomorphicRow z.val)
          (fun v : ExceptionalOn E levels => v.1.val)
          (fun v : ExceptionalOn E levels => lambda v.1.val v.2)
          (fun one (v : ExceptionalOn E levels) => RE v.1.val one v.2)
          Creg DN DM J₀ hδ.le hδ' l hY hm hn
          (hTest z (decide (m < 0)) l hY) (hSieve z)
          (traceEq_of_local_classical t RM lambda RE levels z hz l hY hm hn
            (hTraceEq z l hY m hm n hn))
      test := hTest
      regularSieve := hSieve
      regularPacket := by
        intro z s hs V hV A hA hAz J b hJn
        have hM := hMP z s hs V hV A hA hAz J b hJn
        have h := hPacket z.val
          (S z) (e z) (hOrth z) (hSpan z) (f z) (hf z) (ξ z)
          (hExpand z) (hCoeff z) (hCardBasis z) (hCardDilations z)
          A hA hAz (lam z A) (hLam z A hA hAz) (hABL z A hA hAz)
          J b hJn (t z) (RM z)
          (fun s hs V L hV hL J b hJ => by
            simpa only [signedRow, PNat.val] using
              (hSieve z true s hs V L hV hL J b hJ).1)
          V hV s hs (by
            convert hM using 1 <;> rfl)
        convert h using 1 <;> rfl
      gap := hGap
      exceptionalPacket := hEP
      exceptionalFixed := exceptionalFixed_of_full_classical lambda RE CA δ hExceptionalFixed
      exceptionalAverage := exceptionalAverage_of_full_classical lambda RE (v4_s07_enlargedCJ CJ δ) δ hExceptionalAverage }
  exact f041RestrictedMedium_of_classical_spectral_inputs_v4_paid_energy
    F B C₀ J₀ (by omega) hσ hσmax hκ hκmax hc₀ hAdm hSW
    t (fun z => holomorphicWeight z.val) RM (fun z => holomorphicRow z.val)
    lambda RE hClassical CJ hExceptionalAverageHalf

#print axioms checked_f041_from_classical_envelopes_and_packets_v4_paid

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
