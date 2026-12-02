import ImbalancedChen.Part3ActualMarkedLogAdjoint
import ImbalancedChen.Part3ActualMarkedLogMeanSupport
import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomResidual

/-! The physical incoming adjoints of the original signed B15 quotient
vectors are their own logarithmic horocycle means. -/
namespace ImbalancedChen.Part3.M001

noncomputable section
open Set MeasureTheory Complex Matrix
open scoped UpperHalfPlane MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open ActualLogHorocycleAdjoint20261112 ActualMarkedHorocycleSupport20261112
open PrescribedLogTensorCoefficients20261112 (Modes)
open P3NativePeriod64SamplingSourceOnly (D4)

private theorem compact_representative_log_adjoint (z : ℕ) [NeZero z] (V : QuotientL2 z)
    (h : ∃ v : Gamma0OrbitSpace z → ℂ, supportedInQuotientCompact z v ∧
      ∃ hv : MemLp v 2 (carrierPushforward z), hv.toLp v = V)
    (hzero : (ℂ ∙ constantL2 z).starProjection V = 0) :
    ∃ v : Gamma0OrbitSpace z → ℂ, supportedInQuotientCompact z v ∧
      ∃ hv : MemLp v 2 (carrierPushforward z), hv.toLp v = V ∧
        ∀ g : SL(2, ℤ), (synthesis z g).adjoint V =ᵐ[volume] logMean z g v ∧
          MemLp (logMean z g v) 2 volume ∧ ∃ A : ℝ, ∀ u : ℝ, A < u → logMean z g v u = 0 := by
  obtain ⟨v,hc,hv,hV⟩ := h
  refine ⟨v,hc,hv,hV,?_⟩
  intro g
  have ae : (synthesis z g).adjoint V =ᵐ[volume] logMean z g v := by
    rw [← hV]
    exact mean_zero_adjoint z g hv (hV ▸ hzero)
  exact ⟨ae,(memLp_congr_ae ae).mp (Lp.memLp ((synthesis z g).adjoint V)),compact_logMean_cutoff z g hc⟩

/-- The same original signed B15 cusp-one and infinity vectors have
physical log-height adjoints of finite upper support at every actual frame. -/
theorem f041B15_negativeAtom_log_adjoint
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) :
    let V₁ := f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ
    let Vinf := f041B15_negativeAtom_infinityVector p X j l z ξ
    ∀ V ∈ ({V₁,Vinf} : Set (QuotientL2 z)),
      ∃ v : Gamma0OrbitSpace z → ℂ, supportedInQuotientCompact z v ∧
        ∃ hv : MemLp v 2 (carrierPushforward z), hv.toLp v = V ∧
          ∀ g : SL(2, ℤ), (synthesis z g).adjoint V =ᵐ[volume] logMean z g v ∧
            MemLp (logMean z g v) 2 volume ∧ ∃ A : ℝ, ∀ u : ℝ, A < u → logMean z g v u = 0 := by
  classical
  intro V₁ Vinf V hV
  have hs : V = V₁ ∨ V = Vinf := by simpa only [mem_insert_iff,mem_singleton_iff] using hV
  have h0 := f041B15_negativeAtom_constant_projections_zero a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ
  rcases hs with rfl|rfl
  · exact compact_representative_log_adjoint z _
      ⟨_, f041B15_negativeAtom_cuspOne_compact a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ⟩ h0.1
  · exact compact_representative_log_adjoint z _
      ⟨_, f041B15_negativeAtom_infinity_compact p X j l z ξ⟩ h0.2

end
end ImbalancedChen.Part3.M001
