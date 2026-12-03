import ImbalancedChen.Part3ActualMarkedContinuousCoordinates
import ImbalancedChen.Part3ActualContinuousResolution
import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomLogAdjoint

/-! The original signed B15 vectors tested against the actual native
incoming columns, with the same continuous quotient projection. -/
namespace ImbalancedChen.Part3.M001

noncomputable section
open Set MeasureTheory Complex Matrix
open scoped UpperHalfPlane MatrixGroups BigOperators
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open ActualCuspDenominatorClasses20261110 AngularFourierUnitary20261026b
open ActualMarkedContinuousCoordinates20261112 ActualContinuousResolution20261112
open ActualMarkedHorocycleSupport20261112 OriginalContinuousPoincarePackets20261110
open PrescribedLogTensorCoefficients20261112 (Modes)
open P3NativePeriod64SamplingSourceOnly (D4)

/-- The actual continuous projected pairing of the original signed
infinity and cusp-one B15 packets, with the physical full-line density. -/
theorem f041B15_negativeAtom_continuous_gram
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) :
    let V₁ := f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ
    let Vinf := f041B15_negativeAtom_infinityVector p X j l z ξ
    ∃ F G : Gamma0OrbitSpace z → ℂ,
      supportedInQuotientCompact z F ∧ supportedInQuotientCompact z G ∧
      ∃ hF : MemLp F 2 (carrierPushforward z), ∃ hG : MemLp G 2 (carrierPushforward z),
        hF.toLp F = Vinf ∧ hG.toLp G = V₁ ∧
        Integrable (fun t => ∑ c : Parameters z,spectrum z F c t * star (spectrum z G c t)) ∧
        inner ℂ ((centeredSpace z).starProjection Vinf) ((centeredSpace z).starProjection V₁) =
          ((4 * Real.pi)⁻¹ : ℝ) • ∫ t, ∑ c : Parameters z,spectrum z F c t * star (spectrum z G c t) := by
  classical
  intro V₁ Vinf
  have Zero := f041B15_negativeAtom_constant_projections_zero a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ
  obtain ⟨F,hFc,hF,eF⟩ : ∃ F : Gamma0OrbitSpace z → ℂ,
      supportedInQuotientCompact z F ∧ ∃ hF : MemLp F 2 (carrierPushforward z), hF.toLp F = Vinf :=
    ⟨_, f041B15_negativeAtom_infinity_compact p X j l z ξ⟩
  obtain ⟨G,hGc,hG,eG⟩ : ∃ G : Gamma0OrbitSpace z → ℂ,
      supportedInQuotientCompact z G ∧ ∃ hG : MemLp G 2 (carrierPushforward z), hG.toLp G = V₁ :=
    ⟨_, f041B15_negativeAtom_cuspOne_compact a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ⟩
  refine ⟨F,G,hFc,hGc,hF,hG,eF,eG,?_⟩
  obtain ⟨_,Fpair⟩ := mixed_adjoint z hF hFc (eF ▸ Zero.2)
  obtain ⟨GAE,_⟩ := mixed_adjoint z hG hGc (eG ▸ Zero.1)
  obtain ⟨I,J⟩ := Fpair (fun c => analysis z c (hG.toLp G))
  have eqF : (fun t => ∑ c : Parameters z,spectrum z F c t * analysis z c (hG.toLp G) t)
      =ᵐ[volume] (fun t => ∑ c : Parameters z,spectrum z F c t * star (spectrum z G c t)) := by
    have hk : ENNReal.ofReal ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have A := ae_all_iff.mpr GAE
    unfold angularMeasure at A
    rw [Measure.ae_ennreal_smul_measure_iff hk] at A
    filter_upwards [A] with t ht
    exact Finset.sum_congr rfl (fun c _ => congrArg (fun v : ℂ => spectrum z F c t * v) (ht c))
  refine ⟨I.congr eqF,?_⟩
  rw [integral_congr_ae eqF,nativeSynthesis_analysis_eq_projection,eF,eG] at J
  have Jp := (centeredSpace z).starProjection_inner_eq_zero Vinf
    ((centeredSpace z).starProjection V₁) ((centeredSpace z).starProjection_apply_mem V₁)
  rw [inner_sub_left,sub_eq_zero] at Jp
  exact Jp.symm.trans J

end
end ImbalancedChen.Part3.M001
