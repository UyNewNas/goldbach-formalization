import ImbalancedChen.P4AOriginalNewFifthUnion
import ImbalancedChen.P1ActualVariableFifthGlobalPositiveLimit

namespace ImbalancedChen.P4AOriginalNewFifthSupportCut
noncomputable section
open Filter Topology Set
open scoped Classical BigOperators
open P1OriginalPrefixRowDecodeSoundness
open P1HistoricalFifthIndexedOwnerArchive
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)
open P1OriginalVariableFifthContinuation (Label5)
open P1OriginalCoarseFifthContinuation (selectedFifthCells mem_selectedFifthCells)
open P4AOriginalNewFifthArchiveData (Position rawRow)
open P4AOriginalNewFifthUnion
open P1ActualVariableFifthGlobalSourceAssembly

/-- Geometric support, on the original runtime labels, with a weaker cutoff
than the archived X27 minimum. hNew is the finite Python-verified
Geometry projection, not a desired density or external theorem. -/
theorem unionCellFloor
    (hNew : ∀ i : Position, ∀ k : Fin 5, (1 / 50 : ℚ) ≤ (rawRow i).lower k)
    (e : ℚ) (q : ℕ) (a : ℝ) (j : Label5 (refinedMesh q))
    (hj : j ∈ (data e q a).J5)
    (t : Fin 5 → ℝ) (ht : t ∈ logPrimeMeshCell 0 (19 / 96) (refinedMesh q) j)
    (k : Fin 5) : (1 / 800 : ℝ) ≤ t k := by
  change j ∈ globalOwners e q ((e : ℝ) / 20) a ∪ newLabels e q a at hj
  rcases Finset.mem_union.mp hj with hold | hnew
  · change j ∈ licensedIndices.biUnion (fun i => licensedOwners i e q ((e : ℝ) / 20) a) at hold
    obtain ⟨i, hi, hj'⟩ := Finset.mem_biUnion.mp hold
    have hgeo := licensedIndex_geometry i hi
    have hdec := licensedOwner_decoded i e q ((e : ℝ) / 20) a j hj'
    have hb := (decodeFifthRows_source_geometry (archiveRow i) (refinedMesh q)
      (sourceOwnerRow i q j) hdec t ht).2.2.2
    have hlo : (1 : ℚ) ≤ ((archiveRow i).lo k : ℚ) := by
      exact_mod_cast (hgeo.2.2.1 k)
    have hl : (1 / 400 : ℚ) ≤ (archiveRow i).lower k := by
      simpa [FifthWireRow.lower, hgeo.1] using
        (div_le_div_of_nonneg_right hlo (show (0 : ℚ) ≤ 400 by norm_num))
    have hq : (1 / 800 : ℚ) ≤ (archiveRow i).lower k :=
      (show (1 / 800 : ℚ) ≤ 1 / 400 by norm_num).trans hl
    have hz : (1 / 800 : ℝ) ≤ ((archiveRow i).lower k : ℝ) := by
      exact_mod_cast hq
    exact hz.trans (hb k).1
  · change j ∈ Finset.univ.biUnion (fun i : Position => owners i e q a) at hnew
    obtain ⟨i, _hi, hj'⟩ := Finset.mem_biUnion.mp hnew
    have hdec := rowAt_decodes i e q a j hj'
    have hb := (decodeFifthRows_source_geometry (rawRow i) (refinedMesh q)
      (rowAt i q j) hdec t ht).2.2.2
    have hq : (1 / 800 : ℚ) ≤ (rawRow i).lower k :=
      (show (1 / 800 : ℚ) ≤ 1 / 50 by norm_num).trans (hNew i k)
    have hz : (1 / 800 : ℝ) ≤ ((rawRow i).lower k : ℝ) := by
      exact_mod_cast hq
    exact hz.trans (hb k).1

/-- No next candidate in the small-face partition can hit a selected
owner. The original signed residual (and hence both own-cube tests)
is unchanged; no finite-sign inference and no moving cut. -/
theorem unionSmallRemainder_eq_zero
    (hNew : ∀ i : Position, ∀ k : Fin 5, (1 / 50 : ℚ) ≤ (rawRow i).lower k)
    (e : ℚ) (q : ℕ) (a : ℝ) (N cap : ℕ) :
    let d := data e q a
    smallRemainder d.e d.chi d.m d.omega d.rows4 d.licensed4 d.J5 d.rows5
      (1 / 800) N cap = 0 := by
  let d := data e q a
  change smallRemainder d.e d.chi d.m d.omega d.rows4 d.licensed4 d.J5 d.rows5
    (1 / 800) N cap = 0
  unfold smallRemainder
  refine Finset.sum_eq_zero ?_
  intro j hj
  have hj' : j ∈ d.J5 := ((mem_selectedFifthCells d.e d.chi d.m d.omega d.J5 j).mp hj).1
  unfold smallCellRemainder
  refine Finset.sum_eq_zero ?_
  intro p hp
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
  have hout : actualPrimeTupleLog N p ∉ logPrimeMeshCell 0 (19 / 96) d.m j := by
    intro ht
    exact (not_le_of_gt hk) (unionCellFloor hNew e q a j hj' (actualPrimeTupleLog N p) ht k)
  simp only [if_neg hout, mul_zero]

/-- Exact zero-cut and positive-cut domain match on the selected bank
cell; avoids a new integrability/exhaustion dependency for the bound. -/
theorem unionTruncatedCell_eq_zeroCut
    (hNew : ∀ i : Position, ∀ k : Fin 5, (1 / 50 : ℚ) ≤ (rawRow i).lower k)
    (e : ℚ) (q : ℕ) (a : ℝ) (j : Label5 (refinedMesh q))
    (hj : j ∈ (data e q a).J5) :
    P1OriginalFifthIntegral.truncatedCell e ((e : ℝ) / 20) (refinedMesh q) a (1 / 800) j =
      P1OriginalFifthIntegral.truncatedCell e ((e : ℝ) / 20) (refinedMesh q) a 0 j := by
  ext t
  constructor
  · intro ht
    refine ⟨mem_logPrimeBox.mpr ?_, ht.2⟩
    intro k
    exact ⟨(show (0 : ℝ) ≤ 1 / 800 by norm_num).trans (mem_logPrimeBox.mp ht.1 k).1,
      (mem_logPrimeBox.mp ht.1 k).2⟩
  · intro ht
    refine ⟨mem_logPrimeBox.mpr ?_, ht.2⟩
    intro k
    exact ⟨unionCellFloor hNew e q a j hj t ht.2.1 k, (mem_logPrimeBox.mp ht.1 k).2⟩

/-- Actual variable-fifth joint mean on the complete three-bank support.
Both literal gates, the stored owner runtime and the original actual old4
level are those already used by the positive-cut theorem. -/
theorem tendsto_union_normalizedSaving_zeroCut
    (hNew : ∀ i : Position, ∀ k : Fin 5, (1 / 50 : ℚ) ≤ (rawRow i).lower k)
    (e : ℚ) (q : ℕ) (a : ℝ) (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    let d := data e q a
    Tendsto (fun N : ℕ => normalizedSaving d.e d.chi d.m d.omega
      d.rows4 d.licensed4 d.J5 d.rows5 N (cap N))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (selectedIntegral d.e d.chi d.m d.omega d.rows4 d.licensed4 d.J5 d.rows5 0)) := by
  let d := data e q a
  have hlim := tendsto_normalizedSaving_sub_smallRemainder d.e d.chi d.m d.omega
    d.rows4 d.licensed4 d.J5 d.rows5 (1 / 800) (by norm_num) (by norm_num) cap hcap
  have hI : selectedIntegral d.e d.chi d.m d.omega d.rows4 d.licensed4 d.J5 d.rows5 (1 / 800) =
      selectedIntegral d.e d.chi d.m d.omega d.rows4 d.licensed4 d.J5 d.rows5 0 := by
    unfold selectedIntegral
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' : j ∈ d.J5 := ((mem_selectedFifthCells d.e d.chi d.m d.omega d.J5 j).mp hj).1
    unfold P1ActualVariableFifthPositiveCellLimit.variableCellIntegral
    rw [unionTruncatedCell_eq_zeroCut hNew e q a j hj']
  rw [hI] at hlim
  refine hlim.congr' (Filter.Eventually.of_forall ?_)
  intro N
  rw [unionSmallRemainder_eq_zero hNew e q a N (cap N), sub_zero]

end
end ImbalancedChen.P4AOriginalNewFifthSupportCut

#print axioms ImbalancedChen.P4AOriginalNewFifthSupportCut.unionCellFloor
#print axioms ImbalancedChen.P4AOriginalNewFifthSupportCut.unionSmallRemainder_eq_zero
#print axioms ImbalancedChen.P4AOriginalNewFifthSupportCut.unionTruncatedCell_eq_zeroCut
#print axioms ImbalancedChen.P4AOriginalNewFifthSupportCut.tendsto_union_normalizedSaving_zeroCut
