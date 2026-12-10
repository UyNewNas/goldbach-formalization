import ActualRegularOldspaceApplicationCandidate
import SameFamilyRootCandidate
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

/-! Direct application of the accepted same-family root using one classical
oldspace partition. The original raw ABL newform data remain explicit, but
both packet energy inequalities are now derived on its original selected R.
No construction of an external spectral theorem is claimed. -/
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

open private checked_f041_from_one_quotient_maass_family from SameFamilyRootCandidate

local instance oldspaceFamilyPositiveLevelNeZero (z : ℕ+) : NeZero z.val := ⟨z.property.ne'⟩

/- Verification candidate: derive both packet inequalities from one oldspace family. -/
set_option maxHeartbeats 1000000 in
private theorem checked_f041_from_one_oldspace_adapted_maass_family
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
    {ν : ℕ+ → ℕ → Type*} [∀ z j, Fintype (ν z j)]
    {ιH τH : ∀ z j, ν z j → Type*}
    [∀ z j a, Fintype (ιH z j a)] [∀ z j a, Fintype (τH z j a)]
    (S : ∀ z j, ν z j → Submodule ℂ (Forms z.val (j + 1)))
    (e : ∀ z j a, OrthonormalBasis (ιH z j a) ℂ (S z j a))
    (f : ∀ z j a, τH z j a → S z j a)
    (ξ : ∀ z j a, ιH z j a → τH z j a → ℂ)
    (lam : ∀ z, ℕ → ∀ j a, τH z j a → ℂ)
    {OB : ℕ+ → Type} [∀ z, Countable (OB z)]
    {OI OD : ∀ z, OB z → Type}
    [∀ z a, Fintype (OI z a)] [∀ z a, Fintype (OD z a)]
    (obNonempty : ∀ z a, Nonempty (OI z a))
    (obIdx : ∀ z, (Σ a, OI z a) ≃ JMaass z)
    (obEll : ∀ z, OB z → ℝ)
    (obEigen : ∀ z a i, eigenvalue z (obIdx z ⟨a,i⟩) = obEll z a)
    (obS : ∀ z, OB z → Submodule ℂ (QuotientL2 z.val))
    (obE : ∀ z a, OrthonormalBasis (OI z a) ℂ (obS z a))
    (obF : ∀ z a, OD z a → obS z a)
    (obUnit : ∀ z a d, ‖obF z a d‖ = 1)
    (obXi : ∀ z a, OI z a → OD z a → ℂ)
    (obExpand : ∀ z a i, obE z a i = ∑ d, obXi z a i d • obF z a d)
    (obBasisRep : ∀ z a i, (obE z a i : QuotientL2 z.val) =
      (hU z (obIdx z ⟨a,i⟩)).toLp (U z (obIdx z ⟨a,i⟩)))
    (D : ∀ z : ℕ+, (Σ a, OD z a) → Gamma0OrbitSpace z.val → ℂ)
    (hDLP : ∀ z r, MemLp (D z r) 2 (carrierPushforward z.val))
    (obDilationRep : ∀ z a d, (obF z a d : QuotientL2 z.val) =
      (hDLP z ⟨a,d⟩).toLp (D z ⟨a,d⟩))
    (hDu : ∀ z r one, ContDiffOn ℝ 2
      (chartPullback (D z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one))) upperDomain)
    (hDPDE : ∀ z r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (D z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)))) p +
          partialY (partialY (chartPullback (D z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)))) p) =
        (obEll z r.1 : ℂ) *
          chartPullback (D z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)) p)
    (obLam : ∀ z, ℤ → ℕ → ∀ a, OD z a → ℂ)
    (Xi0 CD CB XiM CA CJ CSieve : ℝ≥0) :
    let R : ∀ z, Bool → JMaass z → ℤ → ℂ := fun z =>
      Classical.choose (actual_maass_basis_fourier_rows_of_quotient z.val
        (eigenvalue z) (U z) (hU z) (hu z) (hPDE z))
    let M : ℕ+ → Type := fun z => {r : JMaass z // (1/4 : ℝ) ≤ eigenvalue z r}
    let E : ℕ+ → Type := fun z => {r : JMaass z // ¬ (1/4 : ℝ) ≤ eigenvalue z r}
    let t : ∀ z, M z → ℝ := fun z r => Real.sqrt (eigenvalue z r.val - 1/4)
    let RM : ∀ z, Bool → M z → ℤ → ℂ := fun z one r m => R z one r.val m
    let lambda : ∀ z, E z → ℝ := fun z r => eigenvalue z r.val
    let RE : ∀ z, Bool → E z → ℤ → ℂ := fun z one r m => R z one r.val m
    let RD : ∀ z, Bool → (Σ a, OD z a) → ℤ → ℂ := fun z =>
      Classical.choose (actual_maass_basis_fourier_rows_of_quotient z.val
        (fun r => obEll z r.1) (D z) (hDLP z) (hDu z) (hDPDE z))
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
    (_obCoeff : ∀ z a i d, ‖obXi z a i d‖ ≤ (XiM : ℝ))
    (_obCardBasis : ∀ z a, Fintype.card (OI z a) ≤ z.val.divisors.card)
    (_obCardDilation : ∀ z a, Fintype.card (OD z a) ≤ z.val.divisors.card)
    (_obLamBound : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 → ∀ A : ℕ,
      0 < A → A.Coprime z.val →
      ∀ a d, ‖obLam z s A a d‖ ≤ (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ))
    (_obABL : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 → ∀ A : ℕ,
      0 < A → A.Coprime z.val → ∀ a d (n : ℕ), 0 < n → n.Coprime A →
      RD z true ⟨a,d⟩ (s * (A : ℤ) * (n : ℤ)) =
        obLam z s A a d * P3Period64NativeReconstructionSourceOnly.e
          ((s : ℝ) * ((A : ℝ)-1) * n / z.val) * RD z true ⟨a,d⟩ (s * (n : ℤ)))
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
  intro R M E t RM lambda RE RD δ hOrth hSpan hf hExpand hCoeff hCardBasis hCardDilations hLam hABL
    hD hB hRawMaass hRawHolomorphic hRawContinuous obCoeff obCardBasis obCardDilation obLamBound obABL hGapLower
    hExceptionalFixed hExceptionalAverage hTraceEq
  classical
  have hRow (z : ℕ+) := Classical.choose_spec (actual_maass_basis_fourier_rows_of_quotient z.val
      (eigenvalue z) (U z) (hU z) (hu z) (hPDE z))
  have hDRow (z : ℕ+) := Classical.choose_spec (actual_maass_basis_fourier_rows_of_quotient z.val
      (fun r => obEll z r.1) (D z) (hDLP z) (hDu z) (hDPDE z))
  let split (z : ℕ+) (p : ℝ → Prop) :
      (Σ a : {a : OB z // p (obEll z a)}, OI z a.val) ≃
        {r : JMaass z // p (eigenvalue z r)} := by
    let map (q : Σ a : {a : OB z // p (obEll z a)}, OI z a.val) :
        {r : JMaass z // p (eigenvalue z r)} :=
      ⟨obIdx z ⟨q.1.val,q.2⟩, by rw [obEigen]; exact q.1.property⟩
    apply Equiv.ofBijective map
    constructor
    · rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ h
      have hh : (⟨a,i⟩ : Σ a, OI z a) = ⟨b,j⟩ :=
        (obIdx z).injective (congrArg Subtype.val h)
      cases hh
      rfl
    · intro r
      obtain ⟨⟨a,i⟩,hi⟩ := (obIdx z).surjective r.val
      have ha : p (obEll z a) := by rw [← obEigen z a i,hi]; exact r.property
      exact ⟨⟨⟨a,ha⟩,i⟩, Subtype.ext hi⟩
  let BM (z : ℕ+) := {a : OB z // (1/4 : ℝ) ≤ obEll z a}
  let BE (z : ℕ+) := {a : OB z // ¬ (1/4 : ℝ) ≤ obEll z a}
  let idxM (z : ℕ+) : (Σ a : BM z, OI z a.val) ≃ M z :=
    split z (fun x => (1/4 : ℝ) ≤ x)
  let idxE (z : ℕ+) : (Σ a : BE z, OI z a.val) ≃ E z :=
    split z (fun x => ¬ (1/4 : ℝ) ≤ x)
  letI (z : ℕ+) : Fintype (BE z) := Fintype.ofInjective
    (fun a => idxE z ⟨a, Classical.choice (obNonempty z a.val)⟩)
    (fun _ _ h => congrArg Sigma.fst ((idxE z).injective h))
  have hMaassPacket : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (V : ℝ), 1 ≤ V → ∀ (A : ℕ), 0 < A → A.Coprime z.val →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      classicalMaassPacketEnergy (t z) (RM z) z s V A J b ≤
      ENNReal.ofReal (((XiM : ℝ)^2 * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7 / 32 : ℝ)) *
        classicalMaassPacketEnergy (t z) (RM z) z s V 1 J b := by
    intro z s hs V _hV A hA hAN J b hJ
    exact actual_regular_packet_of_oldspace_partition z (idxM z)
      (fun r => eigenvalue z r.val) (fun a => obEll z a.val)
      (fun a i => obEigen z a.val i)
      (fun r => U z r.val) (fun r => hU z r.val) (RM z)
      (fun r m hm y hy => hRow z r.val true m hm y hy)
      (fun a => obS z a.val) (fun a => obE z a.val) (fun a => obF z a.val)
      (fun a => obUnit z a.val) (fun a => obXi z a.val) (fun a => obExpand z a.val)
      (fun a => obBasisRep z a.val)
      (fun a d => D z ⟨a.val,d⟩) (fun a d => hDLP z ⟨a.val,d⟩)
      (fun a => obDilationRep z a.val)
      (fun a d => RD z true ⟨a.val,d⟩)
      (fun a d m hm y hy => hDRow z ⟨a.val,d⟩ true m hm y hy)
      (XiM : ℝ) XiM.coe_nonneg
      (fun a => obCoeff z a.val) (fun a => obCardBasis z a.val)
      (fun a => obCardDilation z a.val)
      s hs A hA hAN (fun a => obLam z s A a.val)
      (fun a => obLamBound z s hs A hA hAN a.val)
      (fun a => obABL z s hs A hA hAN a.val) V J b hJ
  have hExceptionalPacket : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ W : ℝ, 0 ≤ W →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s A z n * RE z true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      ((XiM : ℝ)^2 * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7 / 32 : ℝ) *
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s 1 z n * RE z true v (s * (n : ℤ))‖ ^ 2) := by
    intro z s hs A hA hAN W hW J b hJ
    exact actual_exceptional_packet_of_oldspace_partition z.val (idxE z)
      (lambda z) (fun a => obEll z a.val)
      (fun a i => obEigen z a.val i)
      (fun r => U z r.val) (fun r => hU z r.val) (RE z)
      (fun r m hm y hy => hRow z r.val true m hm y hy)
      (fun a => obS z a.val) (fun a => obE z a.val) (fun a => obF z a.val)
      (fun a => obUnit z a.val) (fun a => obXi z a.val) (fun a => obExpand z a.val)
      (fun a => obBasisRep z a.val)
      (fun a d => D z ⟨a.val,d⟩) (fun a d => hDLP z ⟨a.val,d⟩)
      (fun a => obDilationRep z a.val)
      (fun a d => RD z true ⟨a.val,d⟩)
      (fun a d m hm y hy => hDRow z ⟨a.val,d⟩ true m hm y hy)
      (XiM : ℝ) XiM.coe_nonneg
      (fun a => obCoeff z a.val) (fun a => obCardBasis z a.val)
      (fun a => obCardDilation z a.val)
      s hs A hA hAN (fun a => obLam z s A a.val)
      (fun a => obLamBound z s hs A hA hAN a.val)
      (fun a => obABL z s hs A hA hAN a.val) W hW J b hJ
  exact checked_f041_from_one_quotient_maass_family
    F B C₀ J₀ hJ hσ hσmax hκ hκmax hc₀ hAdm hSW
    eigenvalue U hU hZero hMaassOrth hComplete hu hPDE
    S e f ξ lam Xi0 CD CB (XiM^2) (XiM^2) CA CJ CSieve
    hOrth hSpan hf hExpand hCoeff hCardBasis hCardDilations hLam hABL
    hD hB hRawMaass hRawHolomorphic hRawContinuous (by simpa only [NNReal.coe_pow] using hMaassPacket)
    hGapLower (by simpa only [NNReal.coe_pow] using hExceptionalPacket)
    hExceptionalFixed hExceptionalAverage hTraceEq

#print axioms checked_f041_from_one_oldspace_adapted_maass_family

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
