import V4S07PaidSameFamilyRoot
import V4MaassSameFamilyInputs

/-! F041 V4 root application candidate. Preserve the paid S07 consumer,
the exact Maass/oldspace representatives, the selected R/RD rows and
all remaining classical inequalities. This is a conditional adapter,
not a proof of the classical spectral existence/completeness input. -/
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
open private checked_f041_from_classical_envelopes_and_packets_v4_paid from V4S07PaidClassicalAdapter

open private checked_f041_exceptional_binding_min from ExceptionalBindingMin
open private checked_f041_maass_binding_min from MaassBindingMin

open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

attribute [local instance] mediumCuspMeasurable
  holomorphicMeasurable holomorphicSingleton

local instance sameFamilyPositiveLevelNeZero (z : ℕ+) : NeZero z.val := ⟨z.property.ne'⟩
open scoped UpperHalfPlane Topology
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a
open ActualCompactBruhatKernel20261025a (horizontalPoint)
open private checked_f041_same_family_root_with_S07_paid_energy from V4S07PaidSameFamilyRoot

/-- Feed P19--P25 and P55--P56 into the same existing S07 root.
The native classical and oldspace inputs remain explicit; the original
root's R, M, E, t, RM, lambda, RE, RD and δ let block is unchanged. -/
set_option maxHeartbeats 3200000 in
theorem v4_checked_f041_root_from_classical_family_inputs
    {ι : Type*} (F : ι → MediumAtom) (B C₀ J₀ : ℕ) {σ κ c₀ : ℝ}
    (hJ : 4 ≤ J₀) (hσ : 0 < σ) (hσmax : σ < 1 / 100) (hκ : 0 ≤ κ)
    (hκmax : κ ≤ σ / 100) (hc₀ : 0 < c₀)
    (hAdm : ∀ i, MediumAdmissible B σ κ c₀ (F i)) (hSW : UniformAuxiliarySW F C₀)
    {JMaass : ℕ+ → Type} [∀ z, Countable (JMaass z)]
    [∀ z, MeasurableSpace (JMaass z)] [∀ z, MeasurableSingletonClass (JMaass z)]
    (eigenvalue : ∀ z, JMaass z → ℝ)
    [∀ z, Fintype {r : JMaass z // ¬ (1/4 : ℝ) ≤ eigenvalue z r}]
    (φ : ∀ z : ℕ+, JMaass z → ℍ → ℂ)
    (hφ : ∀ z r (γ : CongruenceSubgroup.Gamma0 z.val) (w : ℍ),
      φ z r (γ • w) = φ z r w)
    (hL2 : ∀ (z : ℕ+) (r : JMaass z), MemLp (fun w : reducedCarrier z.val => φ z r w) 2
      (reducedCarrierMeasure z.val))
    (hClassicalZero : ∀ z r (g : SL(2, ℤ)), ∀ᵐ y ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))),
      (if hy : 0 < y then ∫ x in Set.Ico (0 : ℝ) 1,
        φ z r (normalizedScaling z.val (NeZero.pos z.val) g • horizontalPoint y hy x)
      else 0) = 0)
    (hClassicalOrth : ∀ z, Orthonormal ℂ (fun r => (hL2 z r).toLp
      (fun w : reducedCarrier z.val => φ z r w)))
    (hApprox : ∀ (z : ℕ+) (f : ℍ → ℂ),
      Measurable f →
      (∀ (γ : CongruenceSubgroup.Gamma0 z.val) (w : ℍ), f (γ • w) = f w) →
      ∀ (hf : MemLp (fun w : reducedCarrier z.val => f w) 2 (reducedCarrierMeasure z.val)),
      (∀ g : SL(2, ℤ), ∀ᵐ y ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))),
        (if hy : 0 < y then
          ∫ x in Set.Ico (0 : ℝ) 1,
            f (normalizedScaling z.val (NeZero.pos z.val) g • horizontalPoint y hy x)
         else 0) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (s : Finset (JMaass z)) (a : JMaass z → ℂ),
        ‖hf.toLp (fun w : reducedCarrier z.val => f w) -
          ∑ j ∈ s, a j • (hL2 z j).toLp (fun w : reducedCarrier z.val => φ z j w)‖ < ε)
    (hNative : ∀ z r, ContDiffOn ℝ 2 (chartPullback (φ z r)) upperDomain)
    (hNativePDE : ∀ z r p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (φ z r))) p +
         partialY (partialY (chartPullback (φ z r))) p) =
        (eigenvalue z r : ℂ) * chartPullback (φ z r) p) :
    let U : ∀ z : ℕ+, JMaass z → Gamma0OrbitSpace z.val → ℂ :=
      fun z r => v4MaassDescend z.val (φ z r) (hφ z r)
    let hU : ∀ z r, MemLp (U z r) 2 (carrierPushforward z.val) :=
      fun z r => v4MaassDescend_memLp z.val (φ z r) (hφ z r) (hL2 z r)
    let hInputs := v4_maass_same_classical_family_inputs eigenvalue φ hφ hL2
      hClassicalZero hClassicalOrth hApprox hNative hNativePDE
    let hZero := hInputs.1
    let hMaassOrth := hInputs.2.1
    let hComplete := hInputs.2.2.1
    let hu := hInputs.2.2.2.1
    let hPDE := hInputs.2.2.2.2
    ∀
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
    (hOldNative : ∀ z r, ContDiffOn ℝ 2
      (chartPullback (D z r ∘ orbitProjection z.val)) upperDomain)
    (hOldNativePDE : ∀ z r p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (D z r ∘ orbitProjection z.val))) p +
         partialY (partialY (chartPullback (D z r ∘ orbitProjection z.val))) p) =
        (obEll z r.1 : ℂ) * chartPullback (D z r ∘ orbitProjection z.val) p),
    let hOldFrames := v4_native_oldspace_family_frames obEll D hOldNative hOldNativePDE
    let hDu := hOldFrames.1
    let hDPDE := hOldFrames.2
    ∀
    (obLam : ∀ z, ℤ → ℕ → ∀ a, OD z a → ℂ)
    {ν : ℕ+ → ℕ → Type*} [∀ z j, Fintype (ν z j)]
    {ιH τH : ∀ z j, ν z j → Type*}
    [∀ z j a, Fintype (ιH z j a)] [∀ z j a, Fintype (τH z j a)]
    (S : ∀ z j, ν z j → Submodule ℂ (Forms z.val (j + 1)))
    (e : ∀ z j a, OrthonormalBasis (ιH z j a) ℂ (S z j a))
    (f : ∀ z j a, τH z j a → S z j a)
    (ξ : ∀ z j a, ιH z j a → τH z j a → ℂ)
    (lam : ∀ z, ℕ → ∀ j a, τH z j a → ℂ)
    (Xi0 CD CB XiM CA CJ CSieve : ℝ≥0),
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
    (_hGapLower : ∀ z (v : E z), (975 : ℝ) / 4096 ≤ lambda z v)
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
    (∀ z, ∃ basis : HilbertBasis (JMaass z) ℂ
        (allFrameCuspSubspace z.val (NeZero.pos z.val)),
      ∀ r, (basis r : QuotientL2 z.val) = (hU z r).toLp (U z r)) ∧
    (∀ z r one m, m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z.val (NeZero.pos z.val) (originalFrame one) (U z r) m y =
        orderRadial m (maassOrderAt (eigenvalue z r)) y * R z one r m) ∧
    RestrictedMediumTarget F := by
  intro U hU hInputs hZero hMaassOrth hComplete hu hPDE
  intro OB instOB OI OD instOI instOD obNonempty obIdx obEll obEigen obS obE obF
    obUnit obXi obExpand obBasisRep D hDLP obDilationRep hOldNative hOldNativePDE
  intro hOldFrames hDu hDPDE
  intro obLam ν instν ιH τH instIH instTH S e f ξ lam Xi0 CD CB XiM CA CJ CSieve
  exact checked_f041_same_family_root_with_S07_paid_energy
    F B C₀ J₀ hJ hσ hσmax hκ hκmax hc₀ hAdm hSW
    eigenvalue U hU hZero hMaassOrth hComplete hu hPDE
    obNonempty obIdx obEll obEigen obS obE obF obUnit obXi obExpand obBasisRep
    D hDLP obDilationRep hDu hDPDE obLam S e f ξ lam Xi0 CD CB XiM CA CJ CSieve

#print axioms v4_checked_f041_root_from_classical_family_inputs
end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
