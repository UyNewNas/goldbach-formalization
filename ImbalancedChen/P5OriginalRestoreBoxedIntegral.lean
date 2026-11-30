import ImbalancedChen.P5OriginalRestoreThirdEnvelope
import ImbalancedChen.P5OriginalStartsSlantedIntegral

/-! F073 for the actual boxed lower tent selector: the historical
third-cap hypothesis is discharged by the source row envelope.
The supplied finite bank and its remaining W permission are not
identified with the complete original policy here. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators
open Filter Topology MeasureTheory
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerWholeBoxBranchSelect (CandidateBank)
open P5OriginalStartsCommonBetaCount

/-- A selected restoration slab of a fixed boxed tent policy has
the literal F073 first-interval integral as its limit. The actual
third-cap inequality follows from the row envelope, not a premise. -/
theorem tendsto_boxed_restored_slab {m rdim : ℕ} (S : CompactStart)
    (bank : CandidateBank m) (buffer : ℚ) (rho r c : ℝ)
    (hb : 0<buffer) (hrho : 0≤rho) (hS : S.start = .second)
    (hr : 0<r) (hrh : r<19/125) (he : (S.epsilon:ℝ)≤r)
    (lo hi : Fin 5 → ℝ)
    (L : Fin rdim → (Fin 4 → ℝ) →L[ℝ] ℝ) (v : Fin rdim → ℝ)
    (hL : ∀ j,L j≠0)
    (hR : ∀ t ∈ primeAffineGateRegion L v,
      t ∈ logPrimeBox (fun _ => r) (fun _ => (19/125:ℝ)) ∧
      StrictAnti t ∧ 2*t 0 < baselineCap rho ∧
      t 0+3*t 1 < baselineCap rho ∧ t 0+3*t 1 < c ∧
      primeTupleOwnCubeForm (k:=3) t < c)
    (hBox : ∀ t ∈ primeAffineGateRegion L v, ∀ i : Fin 3,
      lo (Fin.castAdd 2 i) ≤ t i.castSucc ∧ t i.castSucc ≤ hi (Fin.castAdd 2 i))
    (hSlab : ∀ t ∈ primeAffineGateRegion L v,
      thirdBoxUpper lo hi ≤ primeTupleOwnCubeForm (k:=3) t)
    (hRes : ∀ t ∈ primeAffineGateRegion L v,
      2 < (c-∑ i,t i)/t 3 ∧ (c-∑ i,t i)/t 3 < 3) :
    let P := boxedPlan S (P2OriginalLowerWholeBoxBranchSelect.select S bank buffer) buffer rho
    Tendsto (fun N : ℕ =>
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (retainEven P (S.epsilon:ℝ) (startCutoff S.start:ℝ)
          (baselineCap rho) N) (slabPick N (primeAffineGateRegion L v))
          (fun _ => (N:ℝ)^c)) -
        rawFullStart N (cutoffH N) (retainEven P (S.epsilon:ℝ) (startCutoff S.start:ℝ)
          (baselineCap rho) N)) * Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (∫ t in primeAffineGateRegion L v,
        4*(Real.log ((c-∑ i,t i)/t 3-1)/((c-∑ i,t i)/t 3)) /
          (t 0*t 1*t 2*t 3^2))) := by
  dsimp only
  rw [← slanted_integral_source_formula r c hr L v
    (fun t ht => ⟨(hR t ht).1,hRes t ht⟩)]
  apply tendsto_rawFullStart_restored_slab _ _ _ _ r c hr hrh L v hL hR
  filter_upwards [(eventually_gt_atTop (1:ℕ)).filter_mono inf_le_left] with N hN
  intro p hp hreg
  let t := actualPrimeTupleLog N p
  have ht : t ∈ primeAffineGateRegion L v := hreg
  have hB := (hR t ht).1
  have hstart : (startCutoff S.start:ℝ) = 19/125 := by
    rw [hS]; norm_num [startCutoff]
  have hcoord (i : Fin 4) : coordinate N (p i) ∈
      Set.Icc (S.epsilon:ℝ) (startCutoff S.start:ℝ) := by
    have hh := mem_logPrimeBox.mp hB i
    change (S.epsilon:ℝ) ≤ t i ∧ t i ≤ (startCutoff S.start:ℝ)
    rw [hstart]
    exact ⟨he.trans hh.1,hh.2.le⟩
  have hcap := actual_boxed_third_trace_le S bank buffer rho hb hrho N
    (p 0) (p 1) (p 2) lo hi (by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl
      · exact hcoord 0
      · exact hcoord 1
      · exact hcoord 2) (by
      intro i hi'
      fin_cases i
      · exact hBox t ht 0
      · exact hBox t ht 1
      · exact hBox t ht 2
      · norm_num at hi'
      · norm_num at hi')
  apply hcap.trans
  have h := hSlab t ht
  simp [primeTupleOwnCubeForm,Fin.sum_univ_four,Fin.last,t,physicalWord,actualPrimeTupleLog,
    coordinate] at h ⊢
  linarith only [h]

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

