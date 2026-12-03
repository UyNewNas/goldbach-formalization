import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomSpectralSplit
import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeTensor
import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomTraceClass
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import ImbalancedChen.Part3ActualNativeRPacketDensity
import Batteries.Tactic.OpenPrivate

/-! Change the actual opposite-sign continuous component to the printed
cusp-one and infinity Fourier coefficients and sum the original probes
at each spectral height. -/
namespace ImbalancedChen.Part3.M001

noncomputable section
open Set MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate ENNReal
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b
open ActualCuspDenominatorClasses20261110 ActualContinuousPoincarePairing20261110
open ActualCriticalCuspEvaluation20261110 ActualContinuousClassFourier20261110
open GeometricCriticalEisenstein20261123 ActualContinuousCriticalPrefactor20261202
open OriginalContinuousClassRemoval20261110
open OriginalContinuousPoincarePackets20261110 (orderProbe)
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorWindows20261112 (pattern rightPattern)
open PrescribedLogTensorExpansion20261112 (c)
open PrescribedTensorBesselGeometry20261112 (transformed_probes)
open ActualOppositeBesselTransform20261112
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open CommonIntervalFourier
open ActualPoissonNormalizedFSourceOnly
open OriginalNonzeroCuspOneSource20261102
open private b15_scales_pos from ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeTensor

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

local instance oppositeTraceCuspComplete (N : ℕ) [NeZero N] : CompleteSpace (allFrameCuspSubspace N (NeZero.pos N)) :=
  (allFrameCuspSubspace_closed N _).completeSpace_coe

private theorem markedRow_native_eq_printed (z : ℕ) [NeZero z]
    (b : Parameters z) (one : Bool) (I : Finset ℕ) (w : ℕ → ℂ)
    (ind : ℕ → ℤ) (hI : ∀ n ∈ I, ind n ≠ 0) (t : ℝ) :
    markedRow I w ind (fun m => nativeR b one m t) =
      gammaScale (criticalPoint t) * markedRow I w ind (fun m => printedR b one m t) := by
  unfold markedRow
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  change w n * nativeR b one (ind n) t =
    gammaScale (criticalPoint t) * (w n * printedR b one (ind n) t)
  rw [nativeR_eq_geometric b one (ind n) (hI n hn)]
  ring

set_option maxHeartbeats 1200000 in
/-- The exact opposite-sign rows of the original block in the manuscript's
continuous measure. The probe series is identified at every real spectral
parameter, with the same marked cusp-one and common infinity rows. -/
theorem f041B15_opposite_continuous_printed_trace
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (_ha : a.residue ≠ 0)
    (_hz : z ∈ (f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU).image Prod.snd) :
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
    let V₁ (ξ : Modes) := f041B15_negativeAtom_cuspOneVector
      a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ
    let Vinf (ξ : Modes) := f041B15_negativeAtom_infinityVector p X j l z ξ
    let proj := (allFrameCuspSubspace z (NeZero.pos z)).starProjection
    let cuspPart (ξ : Modes) := inner ℂ (proj (V₁ ξ)) (proj (Vinf ξ))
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
        (∑' ξ : Modes, c l Y₀ ξ * cuspPart ξ) +
          (Real.pi⁻¹ : ℝ) • ∫ t, continuousPart t := by
  classical
  intro D C P I Y₀ w T β h Tz b₀ Pinf Pone cross V₁ Vinf proj cuspPart continuousPart geom
  let atomWeight (ξ : Modes) (t : ℝ) :=
    ((Real.cosh (Real.pi*t)/4 : ℝ):ℂ) *
      (star (radialProbe 1 (pattern ξ.1.1 ξ.2.1) t) *
        radialProbe 1 (rightPattern ξ.1.2 ξ.2.2) t)
  let term (ξ : Modes) (t : ℝ) := c l Y₀ ξ * (atomWeight ξ t * cross t)
  have hn (n : ℕ) (hn : n ∈ I) : (n : ℤ) ≠ 0 := by
    have hn' : n ∈ Finset.Ico (2^j)
        (min (2^(j+1)) (f041CommonPoissonCutoff D C X+1)) := hn
    have hpos := (pow_pos (by decide : 0 < (2:ℕ)) j).trans_le (Finset.mem_Ico.mp hn').1
    exact_mod_cast hpos.ne'
  have hAtom (ξ : Modes) :
      Integrable (fun t => atomWeight ξ t*cross t) ∧
      (∫ t, ‖atomWeight ξ t*cross t‖) ≤ Real.pi*(‖Vinf ξ‖*‖V₁ ξ‖) ∧
      f041B15_negativeAtom_integral a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ =
        cuspPart ξ + (Real.pi⁻¹:ℝ) • ∫ t, atomWeight ξ t*cross t := by
    let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
    let labels := Tz.map enc
    let key (r : ℕ) : F041BetaKey := (Encodable.decode r).getD (0,z)
    let ψ := pattern ξ.1.1 ξ.2.1
    let φ := rightPattern ξ.1.2 ξ.2.2
    let M (b : Parameters z) (t : ℝ) :=
      radialProbe 1 ψ t * markedRow I (fun n => star (w n)) (fun n => (n:ℤ))
        (fun m => nativeR b false m t)
    let N (b : Parameters z) (t : ℝ) :=
      radialProbe 1 φ t * markedRow labels (b₀ ∘ key) (h ∘ key)
        (fun m => nativeR b true m t)
    have hkey (q : F041BetaKey) : key (enc q) = q := by
      change (Encodable.decode (Encodable.encode q) : Option F041BetaKey).getD (0,z) = q
      rw [Encodable.encodek]
      rfl
    have hnkey (r : ℕ) (hr : r ∈ labels) : (h ∘ key) r ≠ 0 := by
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hr
      exact (show h (key (enc q)) < 0 by rw [hkey]; exact (mem_filter.mp hq).2.2).ne
    have hPone (b : Parameters z) (t : ℝ) :
        markedRow labels (b₀ ∘ key) (h ∘ key) (fun m => printedR b true m t) = Pone b t := by
      unfold markedRow
      change (∑ r ∈ Tz.map enc, b₀ (key r)*printedR b true (h (key r)) t) = Pone b t
      rw [sum_map]
      simp only [hkey,Pone]
    have hnorm (t : ℝ) : star (gammaScale (criticalPoint t))*gammaScale (criticalPoint t) =
        (Real.cosh (Real.pi*t):ℂ) := by
      change conj (gammaScale (criticalPoint t))*gammaScale (criticalPoint t) = _
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
      exact congrArg Complex.ofReal (critical_prefactor_norm_sq t)
    have hcross (t : ℝ) :
        (∑ b : Parameters z, star (M b t)*N b t) = 4*(atomWeight ξ t*cross t) := by
      dsimp only [cross]
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro b _
      dsimp only [M,N]
      rw [markedRow_native_eq_printed z b false I _ _ hn t,
        markedRow_native_eq_printed z b true labels _ _ hnkey t,hPone]
      change star (radialProbe 1 ψ t * (gammaScale (criticalPoint t) * Pinf b t)) *
        (radialProbe 1 φ t * (gammaScale (criticalPoint t) * Pone b t)) = _
      simp only [star_mul,atomWeight,ψ,φ,Complex.ofReal_div,Complex.ofReal_ofNat]
      calc
        _ = (star (gammaScale (criticalPoint t))*gammaScale (criticalPoint t)) *
            (star (radialProbe 1 ψ t)*radialProbe 1 φ t) *
            (Pone b t * star (Pinf b t)) := by ring
        _ = _ := by rw [hnorm]; ring
    obtain ⟨hInt,hSplit⟩ := f041B15_negativeAtom_spectral_split
      a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ
    change Integrable (fun t => ∑ b : Parameters z, star (M b t)*N b t) at hInt
    have hInt' := hInt.congr (ae_of_all _ hcross)
    refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (4:ℂ) ≠ 0)) _).mp hInt',?_,?_⟩
    · have hBudget := (f041B15_negativeAtom_continuous_rows_norm
        a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ).2.2
      change (∫ t, ‖∑ b : Parameters z, M b t*star (N b t)‖) ≤
        4*Real.pi*(‖Vinf ξ‖*‖V₁ ξ‖) at hBudget
      have hNorm (t : ℝ) :
          ‖∑ b : Parameters z, M b t*star (N b t)‖ = 4*‖atomWeight ξ t*cross t‖ := by
        have flip : star (∑ b : Parameters z, M b t*star (N b t)) =
            ∑ b : Parameters z, star (M b t)*N b t := by
          simp only [star_sum,star_mul,star_star]
          exact sum_congr rfl fun b _ => mul_comm (N b t) (star (M b t))
        rw [← norm_star (∑ b : Parameters z, M b t*star (N b t)),flip,hcross,norm_mul]
        norm_num
      rw [integral_congr_ae (ae_of_all _ hNorm),integral_const_mul] at hBudget
      linarith only [hBudget]
    · change _ = cuspPart ξ + ((4*Real.pi)⁻¹:ℝ) • ∫ t, ∑ b : Parameters z, star (M b t)*N b t at hSplit
      rw [hSplit, integral_congr_ae (ae_of_all _ hcross), integral_const_mul]
      congr 1
      simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have pointwise_sum (t : ℝ) : HasSum (fun ξ : Modes => term ξ t) (continuousPart t) := by
    obtain ⟨q,hq,-⟩ := mem_image.mp _hz
    obtain ⟨hY,hZ,-⟩ := b15_scales_pos a k S i y H p Y Z negativeU hq
    have hA : 0 < (a.residue.natAbs:ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr _ha
    have hY₀ : 0 < Y₀ := by dsimp only [Y₀,spectralScale,P,C]; positivity
    let ν : ℂ := (t:ℂ)*Complex.I
    have he : criticalPoint t-1/2 = ν := by dsimp only [criticalPoint,ν]; ring
    have hν : star ν = -ν := by simp [ν]
    have hr (ψ : ℝ → ℂ) : radialProbe 1 ψ t = orderProbe 1 ψ ν := by
      change orderProbe 1 ψ (criticalPoint t-1/2) = _
      rw [he]
    have hProbes := transformed_probes l hY₀ ν
    simp_rw [hν, probe_neg_order, ← hr] at hProbes
    let factor := ((Real.cosh (Real.pi*t)/4:ℝ):ℂ)*cross t
    have hg := hProbes.mul_left factor
    have hs :
        HasSum (fun ξ : Modes => c l Y₀ ξ * (atomWeight ξ t * cross t))
          (factor*(8*kTransform ν (spectralTest l Y₀))) := by
      apply hg.congr_fun
      intro ξ
      dsimp only [atomWeight,factor]
      ring
    convert hs using 1
    dsimp only [continuousPart,oppositeWeight,factor,ν]
    simp only [Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  have hTraceClass := f041B15_negativeAtom_trace_class_at_scale
    a k S i y p₁ t₀ H p Y Z negativeU X j negativeM _ha l z _hz
  change Summable (fun ξ : Modes => ‖c l Y₀ ξ‖*(‖Vinf ξ‖*‖V₁ ξ‖)) at hTraceClass
  have hInt (ξ : Modes) : Integrable (term ξ) := (hAtom ξ).1.const_mul _
  have hL1 : Summable (fun ξ : Modes => ∫ t, ‖term ξ t‖) := by
    apply (hTraceClass.mul_left Real.pi).of_nonneg_of_le
      (fun ξ => integral_nonneg (fun _ => norm_nonneg _))
    intro ξ
    dsimp only [term]
    simp_rw [norm_mul (c l Y₀ ξ)]
    rw [integral_const_mul]
    calc
      _ ≤ ‖c l Y₀ ξ‖*(Real.pi*(‖Vinf ξ‖*‖V₁ ξ‖)) :=
        mul_le_mul_of_nonneg_left (hAtom ξ).2.1 (norm_nonneg _)
      _ = _ := by ring
  let u (ξ : Modes) := (hInt ξ).toL1 (term ξ)
  have hu : Summable (fun ξ : Modes => ‖u ξ‖) := by
    convert hL1 using 1
    ext ξ
    rw [Integrable.norm_toL1_eq_lintegral_norm, integral_eq_lintegral_of_nonneg_ae]
    · exact ae_of_all _ fun _ => norm_nonneg _
    · exact (hInt ξ).norm.1
  have hUAE := Lp.hasSum_coeFn_tsum (hp := ⟨le_rfl⟩) (f := u)
    (tsum_enorm_ne_top_iff_summable_norm.mpr hu)
  have hRep : ∀ᵐ t ∂volume, ∀ ξ : Modes, u ξ t = term ξ t :=
    ae_all_iff.mpr fun ξ => (hInt ξ).coeFn_toL1
  have hLimit : ⇑(∑' ξ : Modes, u ξ) =ᵐ[volume] continuousPart := by
    filter_upwards [hUAE,hRep] with t hs hr
    exact (hs.congr_fun (fun ξ => (hr ξ).symm)).unique (pointwise_sum t)
  have hExchange : (∑' ξ : Modes, ∫ t, term ξ t) = ∫ t, continuousPart t := by
    rw [integral_tsum_of_summable_integral_norm hInt hL1]
    exact integral_congr_ae (ae_of_all _ fun t => (pointwise_sum t).tsum_eq)
  have hproj (v : QuotientL2 z) : ‖proj v‖ ≤ ‖v‖ := by
    have hN : ‖proj‖ ≤ 1 := Submodule.starProjection_norm_le _
    exact (ContinuousLinearMap.le_opNorm proj v).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hN (norm_nonneg v))
  have hCusp : Summable (fun ξ : Modes => c l Y₀ ξ*cuspPart ξ) :=
    hTraceClass.of_norm_bounded fun ξ => by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      dsimp only [cuspPart]
      exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (by rw [mul_comm (‖Vinf ξ‖) (‖V₁ ξ‖)]
            exact mul_le_mul (hproj _) (hproj _) (norm_nonneg _) (norm_nonneg _))
  have hSeries := (hasSum_integral_of_summable_integral_norm hInt hL1).summable
  have hGeom : (∑' ξ : Modes, c l Y₀ ξ *
      f041B15_negativeAtom_integral a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ) =
      ∑ q ∈ Tz, ∑ n ∈ I, w n*b₀ q*geom q n := by
    have Hgeom := (f041B15_negativeLevel_tensor_reconstruction
      a k S i y p₁ t₀ H p Y Z negativeU X j negativeM _ha l z).tsum_eq
    refine Hgeom.trans ?_
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro n hn
    rw [f041B15_modulusTerm_tsum_eq]
    simp only [geom,b₀,w,Y₀,h,β,C,P,(mem_filter.mp hq).2.1]
  refine ⟨(memLp_one_iff_integrable.mp (Lp.memLp (∑' ξ : Modes, u ξ))).congr hLimit, hGeom.symm.trans ?_⟩
  calc
    _ = (∑' ξ : Modes, (c l Y₀ ξ * cuspPart ξ +
        (Real.pi⁻¹:ℝ) • ∫ t, term ξ t)) := by
      apply tsum_congr
      intro ξ
      rw [(hAtom ξ).2.2]
      dsimp only [term]
      rw [integral_const_mul]
      simp only [mul_add,Complex.real_smul]
      ring
    _ = _ := by rw [hCusp.tsum_add (hSeries.const_smul _),hSeries.tsum_const_smul,hExchange]

end
end ImbalancedChen.Part3.M001
