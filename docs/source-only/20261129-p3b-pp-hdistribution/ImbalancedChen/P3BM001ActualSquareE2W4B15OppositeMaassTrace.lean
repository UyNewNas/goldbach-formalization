import ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeContinuousTrace
import ImbalancedChen.Part3ActualCommonOrderProbe
import ImbalancedChen.Part3ActualContinuousFramedPairing
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The opposite-sign Maass contribution on the original quotient,
conditional on the classical Maass eigenbasis and its two Fourier rows. -/
namespace ImbalancedChen.Part3.M001

noncomputable section
open Set MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate ENNReal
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

local instance oppositeMaassCuspComplete (N : ℕ) [NeZero N] :
    CompleteSpace (allFrameCuspSubspace N (NeZero.pos N)) :=
  (allFrameCuspSubspace_closed N _).completeSpace_coe

private theorem maass_packet_inner (N : ℕ) [NeZero N] (one : Bool)
    (J : Finset ℕ) (w : ℕ → ℂ) (ind : ℕ → ℤ)
    (hn : ∀ n ∈ J, ind n ≠ 0)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0:ℝ))
    (U : Gamma0OrbitSpace N → ℂ) (hU : MemLp U 2 (carrierPushforward N))
    (ν : ℂ) (R : ℤ → ℂ)
    (hFourier : ∀ m : ℤ, m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier N (NeZero.pos N) (originalFrame one) U m y = orderRadial m ν y*R m) :
    inner ℂ ((packet_L2 N one J w ind hn ψ hψ hc hp).toLp _) (hU.toLp U) =
      orderProbe 1 ψ ν * markedRow J w ind R := by
  let f := packet N one J w ind ψ
  let hf := packet_L2 N one J w ind hn ψ hψ hc hp
  let seed (n : ℕ) := originalPoincare N one (ind n) (scaledSeed (ind n) ψ)
  have hone (n : ℕ) (hnJ : n ∈ J) :
      Integrable (fun q => star (seed n q)*U q) (carrierPushforward N) ∧
      (∫ q, star (seed n q)*U q ∂carrierPushforward N) =
        orderProbe 1 ψ ν * R (ind n) := by
    obtain ⟨hs,hsc,hsp⟩ := scaled_test (ind n) (hn n hnJ) ψ hψ hc hp
    have hsLp : MemLp (seed n) 2 (carrierPushforward N) := by
      dsimp only [seed]
      rw [original_eq_framed N one _ _ hsc hsp]
      exact framePoincare_memLp_two N (NeZero.pos N) (originalFrame one) _ _ hs hsc hsp
    refine ⟨hsLp.star.integrable_mul hU,?_⟩
    dsimp only [seed]
    rw [original_eq_framed N one _ _ hsc hsp,
      framePoincare_pairing_eq_fourier N _ _ _ _ hs hsc hsp U hU,
      ← common_orderProbe (ind n) (hn n hnJ),orderProbe,← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [hFourier (ind n) (hn n hnJ) y hy]
    simp only [Complex.real_smul]
    ring
  change inner ℂ (hf.toLp f) (hU.toLp U) = _
  rw [L2.inner_def]
  have hInner :
      (∫ q, inner ℂ ((hf.toLp f) q) ((hU.toLp U) q) ∂carrierPushforward N) =
        ∫ q, star (f q)*U q ∂carrierPushforward N := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hU.coeFn_toLp] with q hq hu
    change (hf.toLp f) q = f q at hq
    simp only [RCLike.inner_apply',← Complex.star_def,hq,hu]
  rw [hInner]
  calc
    _ = ∫ q, ∑ b ∈ J, w b*(star (seed b q)*U q) ∂carrierPushforward N := by
      apply integral_congr_ae
      apply ae_of_all _
      intro q
      dsimp only [f,packet,seed]
      rw [star_sum,sum_mul]
      apply sum_congr rfl
      intro b _
      rw [star_mul,star_star]
      ring
    _ = ∑ b ∈ J, ∫ q, w b*(star (seed b q)*U q) ∂carrierPushforward N :=
      integral_finsetSum J (fun b hb => (hone b hb).1.const_mul _)
    _ = _ := by
      unfold markedRow
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      rw [integral_const_mul,(hone b hb).2]
      ring


private def maassOrderAt (lambda : ℝ) : ℂ :=
  if 1/4 ≤ lambda then (Real.sqrt (lambda-1/4):ℂ)*Complex.I else (Real.sqrt (1/4-lambda):ℂ)

private theorem maass_order_probe_conj (lambda : ℝ) (ψ : ℝ → ℂ) :
    orderProbe 1 ψ (star (maassOrderAt lambda)) = orderProbe 1 ψ (maassOrderAt lambda) := by
  by_cases hl : 1/4 ≤ lambda
  · rw [maassOrderAt,if_pos hl]
    have h : star ((Real.sqrt (lambda-1/4):ℂ)*Complex.I) =
        -((Real.sqrt (lambda-1/4):ℂ)*Complex.I) := by simp
    rw [h,probe_neg_order]
  · rw [maassOrderAt,if_neg hl]
    simp

set_option maxHeartbeats 2600000 in
/-- Expand the actual opposite-sign geometry in the classical Maass basis of
the same cusp subspace. The supplied Fourier formula uses DI coefficients
against the physical orderRadial at the original two cusps. -/
theorem f041B15_opposite_trace_of_maass_basis
    {ι : Type*}
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (_ha : a.residue ≠ 0)
    (_hz : z ∈ (f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU).image Prod.snd)
    (basis : HilbertBasis ι ℂ (allFrameCuspSubspace z (NeZero.pos z)))
    (lambda : ι → ℝ) (U : ι → Gamma0OrbitSpace z → ℂ)
    (hU : ∀ r, MemLp (U r) 2 (carrierPushforward z))
    (_hBasis : ∀ r, (basis r : QuotientL2 z) = (hU r).toLp (U r))
    (R : Bool → ι → ℤ → ℂ)
    (_hFourier : ∀ (r : ι) (one : Bool) (m : ℤ), m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z (NeZero.pos z) (originalFrame one) (U r) m y =
        orderRadial m (maassOrderAt (lambda r)) y*R one r m) :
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
  intro D C P I Y₀ w T β h Tz b₀ Pinf Pone cross Minf Mone continuousPart geom
  let K := allFrameCuspSubspace z (NeZero.pos z)
  let V₁ (ξ : Modes) :=
    f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ
  let Vinf (ξ : Modes) := f041B15_negativeAtom_infinityVector p X j l z ξ
  let proj := K.orthogonalProjectionOnto
  let B (r : ι) : QuotientL2 z := basis r
  let ν (r : ι) := maassOrderAt (lambda r)
  obtain ⟨hCont,hGeo⟩ := f041B15_opposite_continuous_printed_trace
    a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z _ha _hz
  refine ⟨hCont,?_⟩
  have hn (n : ℕ) (hn : n ∈ I) : (n : ℤ) ≠ 0 := by
    have hn' : n ∈ Finset.Ico (2^j) (min (2^(j+1)) (f041CommonPoissonCutoff D C X+1)) := hn
    have hpos := (pow_pos (by decide : 0 < (2:ℕ)) j).trans_le (Finset.mem_Ico.mp hn').1
    exact_mod_cast hpos.ne'
  have hInf (ξ : Modes) (r : ι) :
      inner ℂ (Vinf ξ) (B r) = orderProbe 1 (pattern ξ.1.1 ξ.2.1) (ν r)*Minf r := by
    rw [show B r = (hU r).toLp (U r) from _hBasis r]
    obtain ⟨hψ,hc,hp⟩ := pattern_test ξ.1.1 ξ.2.1
    exact maass_packet_inner z false I (fun n => star (w n)) (fun n => (n:ℤ)) hn _
      hψ hc hp (U r) (hU r) (ν r) (R false r) (_hFourier r false)
  let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode,Encodable.encode_injective⟩
  let labels := Tz.map enc
  let key (s : ℕ) : F041BetaKey := (Encodable.decode s).getD (0,z)
  have hkey (q : F041BetaKey) : key (enc q) = q := by
    change (Encodable.decode (Encodable.encode q) : Option F041BetaKey).getD (0,z) = q
    rw [Encodable.encodek]
    rfl
  have hnKey (s : ℕ) (hs : s ∈ labels) : (h ∘ key) s ≠ 0 := by
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hs
    exact (show h (key (enc q)) < 0 by rw [hkey]; exact (mem_filter.mp hq).2.2).ne
  have hOne (ξ : Modes) (r : ι) :
      inner ℂ (V₁ ξ) (B r) = orderProbe 1 (rightPattern ξ.1.2 ξ.2.2) (ν r)*Mone r := by
    rw [show B r = (hU r).toLp (U r) from _hBasis r]
    obtain ⟨hφ,hc,hp⟩ := right_test ξ.1.2 ξ.2.2
    have hRow : markedRow labels (b₀ ∘ key) (h ∘ key) (R true r) = Mone r := by
      unfold markedRow
      change (∑ s ∈ Tz.map enc,b₀ (key s)*R true r (h (key s))) = _
      rw [sum_map]
      simp only [hkey,Mone]
    have h := maass_packet_inner z true labels (b₀ ∘ key) (h ∘ key) hnKey _
      hφ hc hp (U r) (hU r) (ν r) (R true r) (_hFourier r true)
    rw [hRow] at h
    exact h
  let term (ξ : Modes) (r : ι) := c l Y₀ ξ * (inner ℂ (V₁ ξ) (B r)*inner ℂ (B r) (Vinf ξ))
  have hCoeff (v : QuotientL2 z) (r : ι) :
      basis.repr (proj v) r = inner ℂ (B r) v := by
    rw [HilbertBasis.repr_apply_apply]
    exact K.inner_orthogonalProjectionOnto_eq_of_mem_left (basis r) v
  have hNorm (ξ : Modes) (r : ι) :
      ‖term ξ r‖ = ‖c l Y₀ ξ‖*(‖basis.repr (proj (V₁ ξ)) r‖ *
        ‖basis.repr (proj (Vinf ξ)) r‖) := by
    dsimp only [term]
    rw [norm_mul,norm_mul,hCoeff,hCoeff]
    rw [← inner_conj_symm (𝕜 := ℂ) (B r) (V₁ ξ),Complex.norm_conj]
  have hHolder : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hRows (ξ : Modes) :
      (Summable fun r : ι => ‖term ξ r‖) ∧
        (∑' r : ι, ‖term ξ r‖) ≤ ‖c l Y₀ ξ‖*(‖Vinf ξ‖*‖V₁ ξ‖) := by
    obtain ⟨hSummable,hLe⟩ := lp.tsum_mul_le_mul_norm hHolder
      (basis.repr (proj (V₁ ξ))) (basis.repr (proj (Vinf ξ)))
    rw [show (fun r => ‖term ξ r‖) = _ from funext (hNorm ξ)]
    refine ⟨hSummable.mul_left _,?_⟩
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine hLe.trans ?_
    simp only [LinearIsometryEquiv.norm_map]
    rw [mul_comm ‖Vinf ξ‖]
    exact mul_le_mul (K.norm_orthogonalProjectionOnto_apply_le _)
      (K.norm_orthogonalProjectionOnto_apply_le _) (norm_nonneg _) (norm_nonneg _)
  have hTraceClass := f041B15_negativeAtom_trace_class_at_scale
    a k S i y p₁ t₀ H p Y Z negativeU X j negativeM _ha l z _hz
  have hAbs : Summable (fun s : Modes × ι => ‖term s.1 s.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun ξ => (hRows ξ).1, hTraceClass.of_nonneg_of_le
        (fun ξ => tsum_nonneg fun _ => norm_nonneg _) (fun ξ => (hRows ξ).2)⟩
  have hProjection (ξ : Modes) :
      (∑' r : ι, term ξ r) = c l Y₀ ξ * inner ℂ
        (K.starProjection (V₁ ξ)) (K.starProjection (Vinf ξ)) := by
    have hp := ((basis.hasSum_inner_mul_inner (proj (V₁ ξ)) (proj (Vinf ξ))).mul_left
      (c l Y₀ ξ)).tsum_eq
    have hLeft (r : ι) : inner ℂ (proj (V₁ ξ)) (basis r) = inner ℂ (V₁ ξ) (B r) :=
      K.inner_orthogonalProjectionOnto_eq_of_mem_right (basis r) (V₁ ξ)
    have hRight (r : ι) : inner ℂ (basis r) (proj (Vinf ξ)) = inner ℂ (B r) (Vinf ξ) :=
      K.inner_orthogonalProjectionOnto_eq_of_mem_left (basis r) (Vinf ξ)
    simp_rw [hLeft,hRight] at hp
    exact hp
  have hy₀ : 0 < Y₀ := by
    obtain ⟨q,hq,_⟩ := mem_image.mp _hz
    have hy : 0 < Y := by
      linarith only [(mem_filter.mp hq).2.2.2.2.1, Nat.cast_nonneg (α := ℝ) q.1.natAbs]
    have hz : 0 < Z := by
      linarith only [(mem_filter.mp hq).2.2.2.2.2.2.1, Nat.cast_nonneg (α := ℝ) q.2]
    have ha : 0 < (a.residue.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr _ha
    dsimp only [Y₀,spectralScale,P,C]
    positivity
  have hTransform (r : ι) :
      (∑' ξ : Modes, term ξ r) =
        (8*kTransform (ν r) (spectralTest l Y₀))*(Mone r*star (Minf r)) := by
    have hProbes := transformed_probes l hy₀ (ν r)
    simp_rw [show ∀ ψ, orderProbe 1 ψ (star (ν r)) = orderProbe 1 ψ (ν r) from
      fun ψ => maass_order_probe_conj (lambda r) ψ] at hProbes
    apply HasSum.tsum_eq
    apply (hProbes.mul_right (Mone r*star (Minf r))).congr_fun
    intro ξ
    dsimp only [term]
    rw [← inner_conj_symm (𝕜 := ℂ) (B r) (Vinf ξ),hOne,hInf,map_mul]
    change c l Y₀ ξ * ((orderProbe 1 (rightPattern ξ.1.2 ξ.2.2) (ν r) * Mone r) *
      (star (orderProbe 1 (pattern ξ.1.1 ξ.2.1) (ν r)) * star (Minf r))) = _
    ring
  have hDiscrete :
      (∑' ξ : Modes, c l Y₀ ξ * inner ℂ (K.starProjection (V₁ ξ)) (K.starProjection (Vinf ξ))) =
      ∑' r : ι, (8*kTransform (ν r) (spectralTest l Y₀))*(Mone r*star (Minf r)) := by
    calc
      _ = ∑' ξ : Modes, ∑' r : ι, term ξ r := tsum_congr fun ξ => (hProjection ξ).symm
      _ = ∑' r : ι, ∑' ξ : Modes, term ξ r := by
        have h := (show Summable (Function.uncurry term) from hAbs.of_norm).tsum_comm
        exact h.symm
      _ = _ := tsum_congr hTransform
  exact hGeo.trans (congrArg (fun s : ℂ => s + (Real.pi⁻¹:ℝ) • ∫ t, continuousPart t) hDiscrete)

end
end ImbalancedChen.Part3.M001
