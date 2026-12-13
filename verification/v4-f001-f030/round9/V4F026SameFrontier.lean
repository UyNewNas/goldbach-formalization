import ImbalancedChen.P1OriginalFourthCompleteSourceGain

/-! V4 F026.rev1: exact cancellation on the original common fourth frontier.
No fifth or higher policy update is introduced. This file is SOURCE_ONLY
until compiled in the matched historical environment. -/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical BigOperators
open HistoricalThirdCoarse
open P1OriginalFourthArchiveWireSource
open P1OriginalVariableFourthContinuation
open P1OriginalCoarseFourthResidual

/-- The changed support is a filter of the original admitted carrier,
not a carrier obtained by re-running admission with the raised cap. -/
def v4ChangedFourthCarrier (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (N cap : ℕ) : Finset (Fin 4 → ℕ) :=
  (originalFourthPositiveCarrier e chi m omega N cap).filter
    (fun p => producerLevel4 e chi m omega (N : ℝ)
      originalRows4 originalAdmission4 (tupleHistory p) ≠
      frozenLevel e chi m omega (N : ℝ) (tupleHistory p))

theorem v4ChangedFourthCarrier_subset (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (N cap : ℕ) :
    v4ChangedFourthCarrier e chi m omega N cap ⊆
      originalFourthAdmittedCarrier e chi m omega N cap := by
  exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

/-- Cancel unchanged caps exactly, before any limit or integral comparison.
The remaining terms retain their actual signed arithmetic residual. -/
theorem v4FourthSaving_eq_changedCarrier (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (N cap : ℕ) :
    originalFourthFullNormalizedSaving e chi m omega N cap =
      ∑ p ∈ v4ChangedFourthCarrier e chi m omega N cap,
        originalFourthWeightedResidual e chi m omega N cap p := by
  rw [originalFourthFullNormalizedSaving_eq_positiveCarrier]
  symm
  unfold v4ChangedFourthCarrier
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hn
  have heq : producerLevel4 e chi m omega (N : ℝ)
      originalRows4 originalAdmission4 (tupleHistory p) =
      frozenLevel e chi m omega (N : ℝ) (tupleHistory p) := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hp, h⟩)
  unfold originalFourthWeightedResidual literalTupleResidualDifference
  rw [heq]
  simp [frozenLevel]

/-- The historical full rank-four limit transfers to the changed sum
on that same actual frontier, with no finite monotonicity assumption. -/
theorem v4FourthChangedCarrier_tendsto (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (cap : ℕ → ℕ)
    (hc : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N => ∑ p ∈ v4ChangedFourthCarrier e chi m omega N (cap N),
      originalFourthWeightedResidual e chi m omega N (cap N) p)
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (originalFourthFullIntegral e chi m omega)) := by
  apply (tendsto_originalFourthFullNormalizedSaving_F026 e chi m omega cap hc).congr'
  exact Eventually.of_forall (fun N => v4FourthSaving_eq_changedCarrier e chi m omega N (cap N))

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
