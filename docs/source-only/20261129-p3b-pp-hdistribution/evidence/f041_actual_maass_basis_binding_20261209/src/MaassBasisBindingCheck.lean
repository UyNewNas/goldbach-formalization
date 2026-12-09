import ImbalancedChen.Part3ActualMaassBasisBinding
import ImbalancedChen.Part3ActualMaassBasisFourierRows
import ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeContinuousTrace
import ImbalancedChen.Part3ActualCommonOrderProbe
import ImbalancedChen.Part3ActualContinuousFramedPairing
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The opposite-sign Maass contribution on the original quotient,
using the original classical cusp eigenfunctions, with the actual HilbertBasis constructed from their complete orthonormal family. -/
namespace ImbalancedChen.Part3.M001

noncomputable section
open Set MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate ENNReal MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b ActualCuspDenominatorClasses20261110
open ActualContinuousPoincarePairing20261110
open GeometricCriticalEisenstein20261123 (printedR)
open OriginalContinuousPoincarePackets20261110 OriginalContinuousClassRemoval20261110
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b
open NormalizedCuspCompactQuotientLp20261026b
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorWindows20261112 (pattern rightPattern pattern_test right_test)
open PrescribedLogTensorExpansion20261112 (c)
open PrescribedTensorBesselGeometry20261112 (transformed_probes)
open ActualOppositeBesselTransform20261112
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open CommonIntervalFourier ActualPoissonNormalizedFSourceOnly OriginalNonzeroCuspOneSource20261102

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

local instance checkedQuotientMaassCuspComplete (N : ℕ) [NeZero N] :
    CompleteSpace (allFrameCuspSubspace N (NeZero.pos N)) :=
  (allFrameCuspSubspace_closed N _).completeSpace_coe


open ActualMaassFourierODE20261026a NormalizedCuspHighTailMeasure20261026b MaassWeightedCoordinateL220261024zz
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
private theorem checked_b15_from_complete_cuspidal_family
    {ι : Type*}
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (_ha : a.residue ≠ 0)
    (_hz : z ∈ (f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU).image Prod.snd)
    (lambda : ι → ℝ) (U : ι → Gamma0OrbitSpace z → ℂ)
    (hU : ∀ r, MemLp (U r) 2 (carrierPushforward z))
    (hZero : ∀ r (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      frameFourier z (NeZero.pos z) g (U r) 0 y = 0)
    (hOrth : Orthonormal ℂ (fun r => (hU r).toLp (U r)))
    (hComplete : allFrameCuspSubspace z (NeZero.pos z) ≤
      (Submodule.span ℂ (Set.range (fun r => (hU r).toLp (U r)))).topologicalClosure)
    (hu : ∀ r one, ContDiffOn ℝ 2
      (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one))) upperDomain)
    (hPDE : ∀ r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)))) p +
          partialY (partialY (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)))) p) =
        (lambda r : ℂ) *
          chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)) p) :
    let R := Classical.choose (actual_maass_basis_fourier_rows_of_quotient z lambda U hU hu hPDE)
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^j
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let Y₀ := spectralScale a.residue.natAbs P Y Z C
    let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let h (q : F041BetaKey) := if negativeM then -(a.residue*q.1) else a.residue*q.1
    let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
    let b₀ (q : F041BetaKey) :=
      β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
        (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
    let Pinf (b : Parameters z) (t : ℝ) :=
      ∑ n ∈ I, star (w n) * printedR b false n t
    let Pone (b : Parameters z) (t : ℝ) :=
      ∑ q ∈ Tz, b₀ q * printedR b true (h q) t
    let cross (t : ℝ) := ∑ b : Parameters z, Pone b t * star (Pinf b t)
    let Minf (r : ι) := ∑ n ∈ I, star (w n)*R false r n
    let Mone (r : ι) := ∑ q ∈ Tz, b₀ q*R true r (h q)
    let continuousPart (t : ℝ) := (oppositeWeight (spectralTest l Y₀) t/4)*cross t
    let geom (q : F041BetaKey) (n : ℕ) := ∑' d : ℕ,
      if hg : 0 < d ∧ q.2.Coprime d then
        letI : NeZero d := ⟨hg.1.ne'⟩
        ((1/((d:ℝ)*Real.sqrt (q.2:ℝ)):ℝ):ℂ) *
          spectralTest l Y₀ (spectralArgument 1 n (h q).natAbs q.2 d) *
          cuspOneMatrixSum q.2 d hg.2 (n:ℤ) (h q)
      else 0
    Integrable continuousPart ∧
      (∑ q ∈ Tz, ∑ n ∈ I, w n * b₀ q * geom q n) =
        (∑' r : ι, (8*kTransform (maassOrderAt (lambda r)) (spectralTest l Y₀)) *
          (Mone r * star (Minf r))) +
          (Real.pi⁻¹ : ℝ) • ∫ t, continuousPart t := by
  obtain ⟨basis, hBasis⟩ := actual_cuspidal_hilbertBasis_of_complete_family z U hU hZero hOrth hComplete
  exact f041B15_opposite_trace_of_maass_basis a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z _ha _hz
    basis lambda U hU hBasis
    (Classical.choose (actual_maass_basis_fourier_rows_of_quotient z lambda U hU hu hPDE))
    (Classical.choose_spec (actual_maass_basis_fourier_rows_of_quotient z lambda U hU hu hPDE))

#print axioms checked_b15_from_complete_cuspidal_family

end
end ImbalancedChen.Part3.M001
