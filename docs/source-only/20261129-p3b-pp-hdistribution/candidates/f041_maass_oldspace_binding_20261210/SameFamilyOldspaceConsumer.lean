import MaassOldspacePacket
import ImbalancedChen.Part3ActualMaassBasisBinding
import OrdinaryTestApplicationCheck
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

/-! SOURCE-ONLY candidate joint same-family application with Maass oldspace consumers.
Not compiled or accepted. The two raw packet energy premises are derived
from the original classical oldspace data instead; remaining classical
inputs unchanged. Scratch import MaassOldspacePacket is the sibling file.
Candidate acceptance application of the already checked strongest F041
consumer to one classical quotient Maass family. All original raw classical
inequalities and the signed pointwise trace remain explicit inputs on the
selected Fourier rows. Not a new production interface or proof of the
external spectrum theorem. -/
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
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b
open ActualMaassFourierODE20261026a Gamma0GeneralCuspUnitPeriod20261025a
open ActualCuspFourierSectionSourceOnly NormalizedCuspHighTailMeasure20261026b
open MaassWeightedCoordinateL220261024zz CanonicalTensorHyperbolicLaplacianForm20261024z
open NormalizedCuspCompactFourierFubini20261026b
open OriginalContinuousPoincarePackets20261110 ActualContinuousPoincarePairing20261110
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
open private checked_f041_from_classical_envelopes_and_packets from OrdinaryTestApplicationCheck

open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

attribute [local instance] mediumCuspMeasurable
  holomorphicMeasurable holomorphicSingleton

local instance sameFamilyPositiveLevelNeZero (z : ℕ+) : NeZero z.val := ⟨z.property.ne'⟩

/-- Verification candidate: preserve the same actual quotient representatives and rows. -/
private theorem candidate_f041_from_one_quotient_maass_oldspace_family
    {ι : Type*} (F : ι → MediumAtom) (B C₀ J₀ : ℕ) {σ κ c₀ : ℝ}
    (hJ : 4 ≤ J₀) (hσ : 0 < σ) (hσmax : σ < 1 / 100) (hκ : 0 ≤ κ)
    (hκmax : κ ≤ σ / 100) (hc₀ : 0 < c₀)
    (hAdm : ∀ i, MediumAdmissible B σ κ c₀ (F i)) (hSW : UniformAuxiliarySW F C₀)
    {JMaass : ℕ+ → Type} [∀ z, Countable (JMaass z)]
    [∀ z, MeasurableSpace (JMaass z)] [∀ z, MeasurableSingletonClass (JMaass z)]
    (eigenvalue : ∀ z, JMaass z → ℝ)
    [∀ z, Fintype {r : JMaass z // ¬ (1/4 : ℝ) ≤ eigenvalue z r}]
    (U : ∀ z : ℕ+, JMaass z → Gamma0OrbitSpace z.val → ℂ)
    (hU : ∀ z r, MemLp (U z r) 2 (carrierPushforward z.val))
    (hZero : ∀ z r (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      frameFourier z.val (NeZero.pos z.val) g (U z r) 0 y = 0)
    (hMaassOrth : ∀ z, Orthonormal ℂ (fun r => (hU z r).toLp (U z r)))
    (hComplete : ∀ z, allFrameCuspSubspace z.val (NeZero.pos z.val) ≤
      (Submodule.span ℂ (Set.range (fun r => (hU z r).toLp (U z r)))).topologicalClosure)
    (hu : ∀ z r one, ContDiffOn ℝ 2
      (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one))) upperDomain)
    (hPDE : ∀ z r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)))) p +
          partialY (partialY (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)))) p) =
        (eigenvalue z r : ℂ) *
          chartPullback (U z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)) p)
    {MB : ℕ+ → Type*}
    {MI MD : ∀ z, MB z → Type*}
    [∀ z k, Fintype (MI z k)] [∀ z k, Fintype (MD z k)]
    (mIdx : ∀ z, (Σ k, MI z k) ≃ JMaass z)
    (mLambda : ∀ z, MB z → ℝ)
    (hmLambda : ∀ z k i, eigenvalue z (mIdx z ⟨k,i⟩) = mLambda z k)
    (mS : ∀ z, MB z → Submodule ℂ (QuotientL2 z.val))
    (me : ∀ z k, OrthonormalBasis (MI z k) ℂ (mS z k))
    (mf : ∀ z k, MD z k → mS z k)
    (hmf : ∀ z k d, ‖mf z k d‖ = 1)
    (mξ : ∀ z k, MI z k → MD z k → ℂ)
    (hmExpand : ∀ z k i, me z k i = ∑ d, mξ z k i d • mf z k d)
    (mXi : ℝ≥0)
    (hmCoeff : ∀ z k i d, ‖mξ z k i d‖ ≤ (mXi : ℝ))
    (hmCardBasis : ∀ z k, Fintype.card (MI z k) ≤ z.val.divisors.card)
    (hmCardDilations : ∀ z k, Fintype.card (MD z k) ≤ z.val.divisors.card)
    (mF : ∀ z k, MD z k → Gamma0OrbitSpace z.val → ℂ)
    (hmF : ∀ z k d, MemLp (mF z k d) 2 (carrierPushforward z.val))
    (hmE : ∀ z k i, (me z k i : QuotientL2 z.val) =
      (hU z (mIdx z ⟨k,i⟩)).toLp (U z (mIdx z ⟨k,i⟩)))
    (hmD : ∀ z k d, (mf z k d : QuotientL2 z.val) = (hmF z k d).toLp (mF z k d))
    (mRD : ∀ z k, MD z k → ℤ → ℂ)
    (hmRowD : ∀ z k d m, m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z.val (NeZero.pos z.val) (originalFrame true) (mF z k d) m y =
        orderRadial m (maassOrderAt (mLambda z k)) y * mRD z k d m)
    (mLam : ∀ z, ℤ → ℕ → ∀ k, MD z k → ℂ)
    (hmLam : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ k d,
        ‖mLam z s A k d‖ ≤ (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ))
    (hmABL : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ k d (n : ℕ),
      0 < n → n.Coprime A →
        mRD z k d (s * (A : ℤ) * (n : ℤ)) =
          mLam z s A k d * P3Period64NativeReconstructionSourceOnly.e
            ((s : ℝ) * ((A : ℝ) - 1) * (n : ℝ) / z.val) *
            mRD z k d (s * (n : ℤ)))
    {ν : ℕ+ → ℕ → Type*} [∀ z j, Fintype (ν z j)]
    {ιH τH : ∀ z j, ν z j → Type*}
    [∀ z j a, Fintype (ιH z j a)] [∀ z j a, Fintype (τH z j a)]
    (S : ∀ z j, ν z j → Submodule ℂ (Forms z.val (j + 1)))
    (e : ∀ z j a, OrthonormalBasis (ιH z j a) ℂ (S z j a))
    (f : ∀ z j a, τH z j a → S z j a)
    (ξ : ∀ z j a, ιH z j a → τH z j a → ℂ)
    (lam : ∀ z, ℕ → ∀ j a, τH z j a → ℂ)
    (Xi0 CD CB CA CJ CSieve : ℝ≥0) :
    let R : ∀ z, Bool → JMaass z → ℤ → ℂ := fun z =>
      Classical.choose (actual_maass_basis_fourier_rows_of_quotient z.val
        (eigenvalue z) (U z) (hU z) (hu z) (hPDE z))
    let M : ℕ+ → Type := fun z => {r : JMaass z // (1/4 : ℝ) ≤ eigenvalue z r}
    let E : ℕ+ → Type := fun z => {r : JMaass z // ¬ (1/4 : ℝ) ≤ eigenvalue z r}
    let t : ∀ z, M z → ℝ := fun z r => Real.sqrt (eigenvalue z r.val - 1/4)
    let RM : ∀ z, Bool → M z → ℤ → ℂ := fun z one r m => R z one r.val m
    let lambda : ∀ z, E z → ℝ := fun z r => eigenvalue z r.val
    let RE : ∀ z, Bool → E z → ℤ → ℂ := fun z one r m => R z one r.val m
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
    (_hGapLower : ∀ z (v : E z), (975 : ℝ) / 4096 ≤ lambda z v)
    (_hExceptionalFixed : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ L : ℝ, 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
      (∑ v : E z, (max 1 ((z.val : ℝ) / L)) ^ tau (lambda z v) *
        ‖∑ n ∈ classicalSieveInterval L, a n * RE z true v (s * (n : ℤ))‖ ^ 2) ≤
      (CA * ((z.val : ℝ) * L) ^ δ) * (1 + L / (z.val : ℝ)) *
        ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2)
    (_hExceptionalAverage : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
        ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^δ)*N*(N+Q))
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
    (∀ z, ∃ basis : HilbertBasis (JMaass z) ℂ
        (allFrameCuspSubspace z.val (NeZero.pos z.val)),
      ∀ r, (basis r : QuotientL2 z.val) = (hU z r).toLp (U z r)) ∧
    (∀ z r one m, m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z.val (NeZero.pos z.val) (originalFrame one) (U z r) m y =
        orderRadial m (maassOrderAt (eigenvalue z r)) y * R z one r m) ∧
    RestrictedMediumTarget F := by
  intro R M E t RM lambda RE δ hOrth hSpan hf hExpand hCoeff hCardBasis hCardDilations hLam hABL
    hD hB hRawMaass hRawHolomorphic hRawContinuous hGapLower
    hExceptionalFixed hExceptionalAverage hTraceEq
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact actual_cuspidal_hilbertBasis_of_complete_family z.val (U z) (hU z)
      (hZero z) (hMaassOrth z) (hComplete z)
  · intro z
    exact Classical.choose_spec (actual_maass_basis_fourier_rows_of_quotient z.val
      (eigenvalue z) (U z) (hU z) (hu z) (hPDE z))
  · have hGap : ∀ z (v : E z), (975 : ℝ) / 4096 ≤ lambda z v ∧ lambda z v < 1 / 4 := by
      intro z v
      exact ⟨hGapLower z v, lt_of_not_ge v.property⟩
    -- Exact same family rows, selected by the original quotient theorem.
    have hRows : ∀ z r one m, m ≠ 0 → ∀ y : ℝ, 0 < y →
        frameFourier z.val (NeZero.pos z.val) (originalFrame one) (U z r) m y =
          orderRadial m (maassOrderAt (eigenvalue z r)) y * R z one r m := by
      intro z
      exact Classical.choose_spec (actual_maass_basis_fourier_rows_of_quotient z.val
        (eigenvalue z) (U z) (hU z) (hu z) (hPDE z))
    let K : ℝ≥0 := mXi ^ 2
    have hRaw (z : ℕ+) (s : ℤ) (hs : s = 1 ∨ s = -1)
        (A : ℕ) (hA : 0 < A) (hAz : A.Coprime z.val)
        (J : Finset ℕ) (b : ℕ → ℂ) (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A)
        (weight : ℝ → ℝ≥0∞) :
        (∑' i : JMaass z, weight (eigenvalue z i) * ENNReal.ofReal
          (‖∑ n ∈ J, b n * dephase s A z n *
            R z true i (s * (A : ℤ) * (n : ℤ))‖ ^ 2)) ≤
          ENNReal.ofReal (((K : ℝ) * (z.val.divisors.card : ℝ)^3 *
            (A.divisors.card : ℝ)^2) * (A : ℝ) ^ (7/32 : ℝ)) *
          (∑' i : JMaass z, weight (eigenvalue z i) * ENNReal.ofReal
            (‖∑ n ∈ J, b n * dephase s 1 z n *
              R z true i (s * (n : ℤ))‖ ^ 2)) := by
      have h := F041MaassOldspaceCandidate20261210.actual_maass_weighted_oldspace_packet_le
        z.val (mIdx z) (eigenvalue z) (mLambda z) (hmLambda z)
        (mS z) (me z) (mf z) (hmf z) (mξ z) (hmExpand z)
        (mXi : ℝ) mXi.coe_nonneg (hmCoeff z) (hmCardBasis z) (hmCardDilations z)
        (U z) (mF z) (hU z) (hmF z) (hmE z) (hmD z)
        (R z) (mRD z) (hRows z) (hmRowD z)
        s hs A hA hAz (mLam z s A) (hmLam z s hs A hA hAz)
        (fun hz => hmABL z s hs A hA hz) J b hJ weight
      simpa only [K, NNReal.coe_pow, Nat.cast_one, mul_one] using h
    have hMaassPacket : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
        ∀ (V : ℝ), 1 ≤ V → ∀ (A : ℕ), 0 < A → A.Coprime z.val →
        ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
        classicalMaassPacketEnergy (t z) (RM z) z s V A J b ≤
        ENNReal.ofReal (((K : ℝ) * (z.val.divisors.card : ℝ)^3 *
          (A.divisors.card : ℝ)^2) * (A : ℝ) ^ (7/32 : ℝ)) *
        classicalMaassPacketEnergy (t z) (RM z) z s V 1 J b := by
      intro z s hs V hV A hA hAz J b hJ
      let weight (l : ℝ) : ℝ≥0∞ :=
        if (1/4 : ℝ) ≤ l then
          if |Real.sqrt (l-1/4)| ≤ V then
            ENNReal.ofReal (1 / Real.cosh (Real.pi * Real.sqrt (l-1/4)))
          else 0
        else 0
      have hEq (a : ℕ) :
          classicalMaassPacketEnergy (t z) (RM z) z s V a J b =
            ∑' i : JMaass z, weight (eigenvalue z i) * ENNReal.ofReal
              (‖∑ n ∈ J, b n * dephase s a z n *
                R z true i (s * (a : ℤ) * (n : ℤ))‖ ^ 2) := by
        let p : Set (JMaass z) := {i | (1/4 : ℝ) ≤ eigenvalue z i}
        let g (i : JMaass z) : ℝ≥0∞ :=
          if |Real.sqrt (eigenvalue z i - 1/4)| ≤ V then
            ENNReal.ofReal (1 / Real.cosh (Real.pi * Real.sqrt (eigenvalue z i - 1/4))) *
              ‖∑ n ∈ J, b n * dephase s a z n *
                R z true i (s * (a : ℤ) * (n : ℤ))‖ₑ ^ (2 : ℕ)
          else 0
        change (∑' i : p, g i.val) = _
        rw [tsum_subtype]
        apply tsum_congr
        intro i
        by_cases hi : (1/4 : ℝ) ≤ eigenvalue z i
        · by_cases hv : |Real.sqrt (eigenvalue z i - 1/4)| ≤ V
          · simp [p, g, weight, hi, hv, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          · simp [p, g, weight, hi, hv]
        · simp [p, weight, hi]
      rw [hEq A, hEq 1]
      simpa only [Nat.cast_one, mul_one] using hRaw z s hs A hA hAz J b hJ weight
    have hExceptionalPacket : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
        ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ W : ℝ, 0 ≤ W →
        ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
        (∑ v : E z, W ^ tau (lambda z v) *
          ‖∑ n ∈ J, b n * dephase s A z n *
            RE z true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
        ((K : ℝ) * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
          (A : ℝ) ^ (7/32 : ℝ) *
        (∑ v : E z, W ^ tau (lambda z v) *
          ‖∑ n ∈ J, b n * dephase s 1 z n *
            RE z true v (s * (n : ℤ))‖ ^ 2) := by
      intro z s hs A hA hAz W hW J b hJ
      let weight (l : ℝ) : ℝ≥0∞ :=
        if (1/4 : ℝ) ≤ l then 0 else ENNReal.ofReal (W ^ tau l)
      let P (a : ℕ) (i : JMaass z) : ℝ :=
        ‖∑ n ∈ J, b n * dephase s a z n *
          R z true i (s * (a : ℤ) * (n : ℤ))‖ ^ 2
      let C : ℝ := ((K : ℝ) * (z.val.divisors.card : ℝ)^3 *
        (A.divisors.card : ℝ)^2) * (A : ℝ) ^ (7/32 : ℝ)
      have hC : 0 ≤ C := by dsimp [C]; positivity
      let F (a : ℕ) (i : JMaass z) : ℝ := W ^ tau (eigenvalue z i) * P a i
      have hF (a : ℕ) (i : JMaass z) : 0 ≤ F a i :=
        mul_nonneg (Real.rpow_nonneg hW _) (sq_nonneg _)
      let B (a : ℕ) : ℝ := ∑ v : E z, F a v.val
      have hB (a : ℕ) : 0 ≤ B a := Finset.sum_nonneg (fun v _ => hF a v.val)
      have hEq (a : ℕ) :
          ENNReal.ofReal (B a) = ∑' i : JMaass z,
            weight (eigenvalue z i) * ENNReal.ofReal (P a i) := by
        let p : Set (JMaass z) := {i | ¬ (1/4 : ℝ) ≤ eigenvalue z i}
        change ENNReal.ofReal (∑ v : E z, F a v.val) = _
        rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => hF a v.val), ← tsum_fintype]
        change (∑' i : p, ENNReal.ofReal (F a i.val)) = _
        rw [tsum_subtype]
        apply tsum_congr
        intro i
        by_cases hi : (1/4 : ℝ) ≤ eigenvalue z i
        · simp [p, weight, hi]
        · simp [p, weight, hi, F, ENNReal.ofReal_mul (Real.rpow_nonneg hW _)]
      have h := hRaw z s hs A hA hAz J b hJ weight
      change (∑' i : JMaass z, weight (eigenvalue z i) * ENNReal.ofReal (P A i)) ≤
        ENNReal.ofReal C * ∑' i : JMaass z, weight (eigenvalue z i) *
          ENNReal.ofReal (P 1 i) at h
      rw [← hEq A, ← hEq 1, ← ENNReal.ofReal_mul hC] at h
      have hr := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (hB 1))).mp h
      change B A ≤ C * B 1
      exact hr
    exact checked_f041_from_classical_envelopes_and_packets
      F B C₀ J₀ hJ hσ hσmax hκ hκmax hc₀ hAdm hSW
      (M := M) (E := E) t RM lambda RE S e f ξ lam
      Xi0 CD CB K K CA CJ CSieve
      hOrth hSpan hf hExpand hCoeff hCardBasis hCardDilations hLam hABL
      hD hB hRawMaass hRawHolomorphic hRawContinuous hMaassPacket hGap
      hExceptionalPacket hExceptionalFixed hExceptionalAverage hTraceEq

#print axioms candidate_f041_from_one_quotient_maass_oldspace_family

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203

