import ImbalancedChen.Part3ActualImaginaryMaassFourierGlobal
import ImbalancedChen.Part3ActualRealMaassFourierK
import ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace

/-! Acceptance-only application of the original B15 theorem to the same
quotient representatives. The native regularity and Laplace equation of
the original eigenbasis remain explicit. Its two Fourier-shape premises
are supplied by the accepted real-K and new global imaginary-K results.
No ClassicalInputs structure or new spectral family is constructed. -/
namespace ImbalancedChen.Part3.M001

noncomputable section
open Set MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate ENNReal UpperHalfPlane MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b ActualCuspDenominatorClasses20261110
open ActualContinuousPoincarePairing20261110
open GeometricCriticalEisenstein20261123 (printedR)
open OriginalContinuousPoincarePackets20261110 OriginalContinuousClassRemoval20261110
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b
open NormalizedCuspCompactQuotientLp20261026b
open ActualOppositeBesselTransform20261112
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open CommonIntervalFourier ActualPoissonNormalizedFSourceOnly OriginalNonzeroCuspOneSource20261102
open ActualMaassFourierODE20261026a
open ActualRealMaassFourierK20261026a ActualImaginaryMaassFourierK20261026b
open NormalizedCuspHighTailMeasure20261026b MaassWeightedCoordinateL220261024zz
open ComplexOrderKBridgeSourceOnly
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
open private normalized_coefficient_eq_frameFourier
  from ImbalancedChen.Part3ActualImaginaryMaassFourierGlobal

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem native_cusp_fourier_row
    (z : ℕ) [NeZero z] (g : SL(2, ℤ))
    (U : Gamma0OrbitSpace z → ℂ) (hU : MemLp U 2 (carrierPushforward z))
    (lambda : ℝ)
    (hu : ContDiffOn ℝ 2
      (chartPullback (U ∘ normalizedCuspQuotientMap z (NeZero.pos z) g)) upperDomain)
    (hp : ∀ x y : ℝ, 0 < y →
      chartPullback (U ∘ normalizedCuspQuotientMap z (NeZero.pos z) g) (x+1,y) =
        chartPullback (U ∘ normalizedCuspQuotientMap z (NeZero.pos z) g) (x,y))
    (hPDE : ∀ p ∈ upperDomain,
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U ∘ normalizedCuspQuotientMap z (NeZero.pos z) g))) p +
          partialY (partialY (chartPullback (U ∘ normalizedCuspQuotientMap z (NeZero.pos z) g))) p) =
        (lambda : ℂ) * chartPullback (U ∘ normalizedCuspQuotientMap z (NeZero.pos z) g) p)
    (m : ℤ) (hm : m ≠ 0) :
    ∃ R : ℂ, ∀ y : ℝ, 0 < y →
      frameFourier z (NeZero.pos z) g U m y =
        orderRadial m (maassOrderAt lambda) y * R := by
  let u := chartPullback (U ∘ normalizedCuspQuotientMap z (NeZero.pos z) g)
  by_cases hreg : 1/4 ≤ lambda
  · have heigen : (1/4 + (Real.sqrt (lambda-1/4))^2 : ℝ) = lambda := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hreg)]
      ring
    have hPDE' : ∀ p ∈ upperDomain,
        -(p.2 : ℂ)^2 * (partialX (partialX u) p + partialY (partialY u) p) =
          ((1/4 + (Real.sqrt (lambda-1/4))^2 : ℝ) : ℂ) * u p := by
      intro p hp'
      rw [heigen]
      exact hPDE p hp'
    obtain ⟨R,hR,_⟩ := actual_normalized_cusp_frameFourier_eq_unique_imaginaryK
      z (NeZero.pos z) g U hU hu hp hPDE' hm
    refine ⟨R,?_⟩
    intro y hy
    simpa only [maassOrderAt,if_pos hreg] using hR y hy
  · let nu := Real.sqrt (1/4-lambda)
    have hrad : (nu : ℂ)^2 = (1/4 : ℂ) - (lambda : ℂ) := by
      have hh := Real.sq_sqrt (show 0 ≤ 1/4-lambda by linarith)
      have hc := congrArg (fun r : ℝ => (r : ℂ)) hh
      push_cast at hc
      simpa only [nu] using hc
    have hPDE' : ∀ p ∈ upperDomain,
        -(p.2 : ℂ)^2 * (partialX (partialX u) p + partialY (partialY u) p) =
          (1/4 - (nu : ℂ)^2) * u p := by
      intro p hp'
      rw [hrad]
      convert hPDE p hp' using 1
      ring
    let rho := realMaassKCoefficient u m nu
    refine ⟨rho/2,?_⟩
    intro y hy
    have hh := actual_nonzero_coefficient_eq_realK hu hp (Real.sqrt_nonneg _)
      hPDE' (show (0:ℝ)<1 by norm_num)
      (normalized_cusp_quotient_raw_strip_energy z (NeZero.pos z) g U hU
        (show (0:ℝ)<1 by norm_num)) hm hy
    rw [← normalized_coefficient_eq_frameFourier z (NeZero.pos z) g U m hy]
    change coefficient u m y = _
    rw [hh,maassOrderAt,if_neg hreg]
    dsimp only [orderRadial,rho,nu]
    ring

set_option maxHeartbeats 600000 in
private theorem checked_original_b15_from_native_cusp_PDE
    {ι : Type*}
    (z : ℕ) [NeZero z]
    (basis : HilbertBasis ι ℂ (allFrameCuspSubspace z (NeZero.pos z)))
    (lambda : ι → ℝ) (U : ι → Gamma0OrbitSpace z → ℂ)
    (hU : ∀ r, MemLp (U r) 2 (carrierPushforward z))
    (hBasis : ∀ r, (basis r : QuotientL2 z) = (hU r).toLp (U r))
    (hu : ∀ (r : ι) (one : Bool), ContDiffOn ℝ 2
      (chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)))
        upperDomain)
    (hp : ∀ (r : ι) (one : Bool) (x y : ℝ), 0 < y →
      chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)) (x+1,y) =
        chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)) (x,y))
    (hPDE : ∀ (r : ι) (one : Bool) (p : ℝ × ℝ), p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback
          (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)))) p +
          partialY (partialY (chartPullback
            (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)))) p) =
        (lambda r : ℂ) *
          chartPullback (U r ∘ normalizedCuspQuotientMap z (NeZero.pos z) (originalFrame one)) p) :
    ∃ R : Bool → ι → ℤ → ℂ,
    (∀ (r : ι) (one : Bool) (m : ℤ), m ≠ 0 → ∀ yy : ℝ, 0 < yy →
      frameFourier z (NeZero.pos z) (originalFrame one) (U r) m yy =
        orderRadial m (maassOrderAt (lambda r)) yy * R one r m) ∧
    ∀ (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
      (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
      (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ),
    a.residue ≠ 0 →
    z ∈ (f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU).image Prod.snd →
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
  classical
  have hrow (one : Bool) (r : ι) (m : ℤ) (hm : m ≠ 0) :
      ∃ R : ℂ, ∀ yy : ℝ, 0 < yy →
        frameFourier z (NeZero.pos z) (originalFrame one) (U r) m yy =
          orderRadial m (maassOrderAt (lambda r)) yy * R :=
    native_cusp_fourier_row z (originalFrame one) (U r) (hU r) (lambda r)
      (hu r one) (hp r one) (hPDE r one) m hm
  let R : Bool → ι → ℤ → ℂ := fun one r m =>
    if hm : m ≠ 0 then Classical.choose (hrow one r m hm) else 0
  have hFourier (r : ι) (one : Bool) (m : ℤ) (hm : m ≠ 0)
      (yy : ℝ) (hyy : 0 < yy) :
      frameFourier z (NeZero.pos z) (originalFrame one) (U r) m yy =
        orderRadial m (maassOrderAt (lambda r)) yy * R one r m := by
    dsimp only [R]
    rw [dif_pos hm]
    exact Classical.choose_spec (hrow one r m hm) yy hyy
  refine ⟨R,hFourier,?_⟩
  intro a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l ha hz
  exact f041B15_opposite_trace_of_maass_basis a k S i y p₁ t₀ H p Y Z negativeU
    X j negativeM l z ha hz basis lambda U hU hBasis R hFourier

end
end ImbalancedChen.Part3.M001
