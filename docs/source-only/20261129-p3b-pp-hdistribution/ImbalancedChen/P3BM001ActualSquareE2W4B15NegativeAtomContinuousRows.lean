import ImbalancedChen.Part3ActualContinuousPacketSpectrum
import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomContinuousBoundary

/-! The actual continuous component of the signed B15 pairing is the
original finite-row product with the two physical radial probes. -/
namespace ImbalancedChen.Part3.M001

noncomputable section
open Set MeasureTheory Complex Matrix
open scoped UpperHalfPlane MatrixGroups BigOperators
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open ActualCuspDenominatorClasses20261110 ActualContinuousResolution20261112
open ActualContinuousPoincarePairing20261110 ActualContinuousClassFourier20261110
open OriginalContinuousPoincarePackets20261110 OriginalContinuousClassRemoval20261110
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorWindows20261112 (pattern rightPattern pattern_test right_test)
open P3NativePeriod64SamplingSourceOnly (D4)
open CommonIntervalFourier

open AngularFourierUnitary20261026b ActualMarkedContinuousCoordinates20261112

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem angular_norm_product (f g : AngularL2) :
    (∫ t, ‖f t‖*‖g t‖ ∂angularMeasure) ≤ ‖f‖*‖g‖ := by
  have hholder : Real.HolderConjugate (2:ℝ) 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hnorm (u : AngularL2) :
      (∫ t, ‖u t‖^(2:ℝ) ∂angularMeasure)^(1/2:ℝ) = ‖u‖ := by
    rw [Lp.norm_def, toReal_eLpNorm (Lp.memLp u).1,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.memLp u).1]
    norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq (f := (f : ℝ → ℂ)) (g := (g : ℝ → ℂ)) hholder
    (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  rwa [hnorm f,hnorm g] at h

private theorem squared_analysis_norm_le (z : ℕ) [NeZero z] (v : QuotientL2 z) :
    (∑ b : Parameters z, ‖analysis z b v‖^2) ≤ 2*‖v‖^2 := by
  let projection := (centeredSpace z).starProjection
  have h := continuous_projection_gram z v v
  have he : ‖projection v‖^2 = (1/2:ℝ)*(∑ b : Parameters z, ‖analysis z b v‖^2) := by
    apply Complex.ofReal_injective
    push_cast
    simpa [inner_self_eq_norm_sq_to_K,projection] using h
  have hp : ‖projection v‖ ≤ ‖v‖ := by
    simpa only [one_mul,projection] using
      (ContinuousLinearMap.le_opNorm projection v).trans
        (mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le (centeredSpace z)) (norm_nonneg v))
  nlinarith only [he, pow_le_pow_left₀ (norm_nonneg _) hp 2]

private theorem angular_analysis_cross_norm (z : ℕ) [NeZero z] (v w : QuotientL2 z) :
    (∫ t, ‖∑ b : Parameters z, star (analysis z b v t)*analysis z b w t‖ ∂angularMeasure) ≤
      2*(‖v‖*‖w‖) := by
  let f (b : Parameters z) := analysis z b v
  let g (b : Parameters z) := analysis z b w
  have hi (b : Parameters z) : Integrable (fun t => star (f b t)*g b t) angularMeasure :=
    (Lp.memLp (f b)).star.integrable_mul (Lp.memLp (g b))
  have hp (b : Parameters z) : Integrable (fun t => ‖f b t‖*‖g b t‖) angularMeasure := by
    simpa only [norm_mul,norm_star] using (hi b).norm
  calc
    _ ≤ ∫ t, (∑ b : Parameters z, ‖f b t‖*‖g b t‖) ∂angularMeasure := by
      refine integral_mono (integrable_finsetSum _ (fun b _ => hi b)).norm
        (integrable_finsetSum _ (fun b _ => hp b)) fun t => ?_
      simpa only [norm_mul,norm_star] using norm_sum_le Finset.univ (fun b => star (f b t)*g b t)
    _ = ∑ b : Parameters z, (∫ t, ‖f b t‖*‖g b t‖ ∂angularMeasure) :=
      integral_finsetSum _ (fun b _ => hp b)
    _ ≤ ∑ b : Parameters z, ‖f b‖*‖g b‖ := Finset.sum_le_sum fun b _ => angular_norm_product (f b) (g b)
    _ ≤ Real.sqrt (∑ b : Parameters z, ‖f b‖^2) * Real.sqrt (∑ b : Parameters z, ‖g b‖^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (2*‖v‖^2) * Real.sqrt (2*‖w‖^2) := by
      gcongr
      · exact squared_analysis_norm_le z v
      · exact squared_analysis_norm_le z w
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg w)]
      calc
        _ = (Real.sqrt 2)^2*(‖v‖*‖w‖) := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- For the same original signed B15 packets, the physical continuous
projection pairing has the literal marked rows in the infinity and
cusp-one frames and the same full-line measure. -/
theorem f041B15_negativeAtom_continuous_rows_norm
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) :
    let V₁ := f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ
    let Vinf := f041B15_negativeAtom_infinityVector p X j l z ξ
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
    let ψ := pattern ξ.1.1 ξ.2.1
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
    let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
    let labels := Tz.map enc
    let key (r : ℕ) : F041BetaKey := (Encodable.decode r).getD (0, z)
    let b₀ (q : F041BetaKey) :=
      β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
        (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
    let φ := rightPattern ξ.1.2 ξ.2.2
    let M (c : Parameters z) (t : ℝ) :=
      radialProbe 1 ψ t * markedRow I (fun n => star (w n)) (fun n => (n : ℤ))
        (fun n => nativeR c false n t)
    let N (c : Parameters z) (t : ℝ) :=
      radialProbe 1 φ t * markedRow labels (b₀ ∘ key) (h ∘ key) (fun n => nativeR c true n t)
    Integrable (fun t => ∑ c : Parameters z, M c t * star (N c t)) ∧
    inner ℂ ((centeredSpace z).starProjection Vinf) ((centeredSpace z).starProjection V₁) =
      ((4 * Real.pi)⁻¹ : ℝ) • ∫ t, ∑ c : Parameters z, M c t * star (N c t) ∧
    (∫ t, ‖∑ c : Parameters z,M c t * star (N c t)‖) ≤
      4*Real.pi*(‖Vinf‖*‖V₁‖) := by
  classical
  intro V₁ Vinf D C P I w ψ T β h Tz enc labels key b₀ φ M N
  let F₀ := packet z false I (fun n => star (w n)) (fun n => (n : ℤ)) ψ
  let G₀ := packet z true labels (b₀ ∘ key) (h ∘ key) φ
  have hf₀ : ∃ hv : MemLp F₀ 2 (carrierPushforward z), hv.toLp F₀=Vinf :=
    (f041B15_negativeAtom_infinity_compact p X j l z ξ).2
  have hg₀ : ∃ hv : MemLp G₀ 2 (carrierPushforward z), hv.toLp G₀=V₁ :=
    (f041B15_negativeAtom_cuspOne_compact a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ).2
  obtain ⟨hF₀,eF₀⟩ := hf₀
  obtain ⟨hG₀,eG₀⟩ := hg₀
  obtain ⟨F,G,hFc,hGc,hF,hG,eF,eG,hInt,hGram⟩ :=
    f041B15_negativeAtom_continuous_gram a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ
  have hFe := hF.coeFn_toLp
  rw [eF.trans eF₀.symm] at hFe
  have hFae := hFe.symm.trans hF₀.coeFn_toLp
  have hGe := hG.coeFn_toLp
  rw [eG.trans eG₀.symm] at hGe
  have hGae := hGe.symm.trans hG₀.coeFn_toLp
  have hnM (n : ℕ) (hn : n ∈ I) : (n : ℤ) ≠ 0 := by
    have hn' : n ∈ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (f041CommonPoissonCutoff D C X + 1)) := hn
    have hpos := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hn').1
    exact_mod_cast hpos.ne'
  have hnN (r : ℕ) (hr : r ∈ labels) : (h ∘ key) r ≠ 0 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hr
    change h ((Encodable.decode (Encodable.encode q) : Option F041BetaKey).getD (0, z)) ≠ 0
    rw [Encodable.encodek]
    exact (Finset.mem_filter.mp hq).2.2.ne
  obtain ⟨hψ,hψc,hψp⟩ := pattern_test ξ.1.1 ξ.2.1
  obtain ⟨hφ,hφc,hφp⟩ := right_test ξ.1.2 ξ.2.2
  have eM (c : Parameters z) (t : ℝ) : spectrum z F c t = M c t :=
    (spectrum_congr_ae z hFae c t).trans
      (packet_spectrum z false I (fun n => star (w n)) (fun n => (n : ℤ)) hnM ψ hψ hψc hψp c t).2
  have eN (c : Parameters z) (t : ℝ) : spectrum z G c t = N c t :=
    (spectrum_congr_ae z hGae c t).trans
      (packet_spectrum z true labels (b₀ ∘ key) (h ∘ key) hnN φ hφ hφc hφp c t).2
  simp_rw [eM,eN] at hInt hGram
  refine ⟨hInt,hGram,?_⟩
  have hZero := f041B15_negativeAtom_constant_projections_zero a k S i y p₁ t₀ H p Y Z
    negativeU X j negativeM l z ξ
  have hFZero : (ℂ ∙ constantL2 z).starProjection (hF.toLp F) = 0 := by rw [eF]; exact hZero.2
  have hGZero : (ℂ ∙ constantL2 z).starProjection (hG.toLp G) = 0 := by rw [eG]; exact hZero.1
  have hMAE := (mixed_adjoint z hF hFc hFZero).1
  have hNAE := (mixed_adjoint z hG hGc hGZero).1
  have eF' : hF.toLp F = Vinf := eF
  have eG' : hG.toLp G = V₁ := eG
  have hMA : ∀ᵐ t ∂angularMeasure, ∀ b : Parameters z, analysis z b Vinf t = star (M b t) := by
    apply ae_all_iff.mpr
    intro b
    filter_upwards [hMAE b] with t ht
    rw [← eF', ← eM b t]
    exact ht
  have hNA : ∀ᵐ t ∂angularMeasure, ∀ b : Parameters z, analysis z b V₁ t = star (N b t) := by
    apply ae_all_iff.mpr
    intro b
    filter_upwards [hNAE b] with t ht
    rw [← eG', ← eN b t]
    exact ht
  have he : (fun t => ‖∑ b : Parameters z, M b t * star (N b t)‖) =ᵐ[angularMeasure]
      (fun t => ‖∑ b : Parameters z, star (analysis z b Vinf t)*analysis z b V₁ t‖) := by
    filter_upwards [hMA,hNA] with t hm hn
    simp only [hm,hn,star_star]
  have h := (integral_congr_ae he).trans_le (angular_analysis_cross_norm z Vinf V₁)
  unfold angularMeasure at h
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  have h2pi : (0:ℝ) < 2*Real.pi := by positivity
  calc
    _ ≤ (2*(‖Vinf‖*‖V₁‖))*(2*Real.pi) := by
      rw [mul_comm _ (2*Real.pi)]
      exact (inv_mul_le_iff₀ h2pi).mp h
    _ = _ := by ring


/-- For the same original signed B15 packets, the physical continuous
projection pairing has the literal marked rows in the infinity and
cusp-one frames and the same full-line measure. -/
theorem f041B15_negativeAtom_continuous_rows
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) :
    let V₁ := f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ
    let Vinf := f041B15_negativeAtom_infinityVector p X j l z ξ
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
    let ψ := pattern ξ.1.1 ξ.2.1
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
    let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
    let labels := Tz.map enc
    let key (r : ℕ) : F041BetaKey := (Encodable.decode r).getD (0, z)
    let b₀ (q : F041BetaKey) :=
      β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
        (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
    let φ := rightPattern ξ.1.2 ξ.2.2
    let M (c : Parameters z) (t : ℝ) :=
      radialProbe 1 ψ t * markedRow I (fun n => star (w n)) (fun n => (n : ℤ))
        (fun n => nativeR c false n t)
    let N (c : Parameters z) (t : ℝ) :=
      radialProbe 1 φ t * markedRow labels (b₀ ∘ key) (h ∘ key) (fun n => nativeR c true n t)
    Integrable (fun t => ∑ c : Parameters z, M c t * star (N c t)) ∧
    inner ℂ ((centeredSpace z).starProjection Vinf) ((centeredSpace z).starProjection V₁) =
      ((4 * Real.pi)⁻¹ : ℝ) • ∫ t, ∑ c : Parameters z, M c t * star (N c t) := by
  intro V₁ Vinf D C P I w ψ T β h Tz enc labels key b₀ φ M N
  have hp := f041B15_negativeAtom_continuous_rows_norm
    a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ
  exact ⟨hp.1,hp.2.1⟩

end

end ImbalancedChen.Part3.M001
