import ImbalancedChen.P4AOriginalNewFifthRawPrefix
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

namespace ImbalancedChen.P4AOriginalNewFifthMean
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical BigOperators
open P4AOriginalNewFifthArchiveData (Position rawRow)
open P4AOriginalNewFifthUnion P4AOriginalNewFifthSupportCut
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)
open P1OriginalVariableFifthContinuation (Label5)
open P1OriginalCoarseFifthContinuation (selectedFifthCells mem_selectedFifthCells)
open P5OriginalCommonRefinedConstructor (policy4 policy5)
open P4AOriginalVariableFifthPhysicalLedger
open P5OriginalCommonFifthPhysicalCaller
open P1ActualVariableFifthGlobalSourceAssembly

/-- Exact unfolded original fullCell (not a new domain). -/
private def originalFullCell (e : ℚ) (chi : ℝ) (m : ℕ) (a : ℝ)
    (j : Label5 m) : Set (Fin 5 → ℝ) :=
  {t | ∀ i, 0 < t i} ∩
    (logPrimeBox (fun _ : Fin 5 => 0) (fun _ => (19 / 96 : ℝ)) ∩
      P1OriginalFifthLimit.sourceRegion e chi m a j)

/-- Exact unfolded original fullSelectedIntegral and actualKernel. -/
def unionIntegral (e : ℚ) (q : ℕ) (a : ℝ) : ℝ :=
  let d := data e q a
  ∑ j ∈ selectedFifthCells d.e d.chi d.m d.omega d.J5,
    ∫ t in originalFullCell d.e d.chi d.m d.omega j,
      P1ActualVariableFifthPositiveCellLimit.variableCellKernel
        d.e d.chi d.m d.omega j d.rows4 d.licensed4 d.rows5 t

def rawDifference (e : ℚ) (q : ℕ) (a : ℝ) (N cap : ℕ) : ℝ :=
  let d := data e q a
  let z := (N : ℝ) ^ (19/96 : ℝ)
  (raw (policy4 d (N : ℝ)) N cap 0 z - raw (policy5 d (N : ℝ)) N cap 0 z) *
    Real.log (N : ℝ) / singularSeries N

private theorem union_zeroCell_eq_fullCell
    (hNew : ∀ i : Position, ∀ k : Fin 5, (1 / 50 : ℚ) ≤ (rawRow i).lower k)
    (e : ℚ) (q : ℕ) (a : ℝ) (j : Label5 (refinedMesh q))
    (hj : j ∈ (data e q a).J5) :
    P1OriginalFifthIntegral.truncatedCell e ((e : ℝ) / 20) (refinedMesh q) a 0 j =
      originalFullCell e ((e : ℝ) / 20) (refinedMesh q) a j := by
  ext t
  change (t ∈ logPrimeBox (fun _ : Fin 5 => 0) (fun _ => (19 / 96 : ℝ)) ∧
    t ∈ P1OriginalFifthLimit.sourceRegion e ((e : ℝ) / 20) (refinedMesh q) a j) ↔
    ((∀ k : Fin 5, 0 < t k) ∧
      t ∈ logPrimeBox (fun _ : Fin 5 => 0) (fun _ => (19 / 96 : ℝ)) ∧
      t ∈ P1OriginalFifthLimit.sourceRegion e ((e : ℝ) / 20) (refinedMesh q) a j)
  refine ⟨?_, fun ht => ht.2⟩
  intro ht
  exact ⟨fun k => (show (0 : ℝ) < 1 / 800 by norm_num).trans_le
    (unionCellFloor hNew e q a j hj t ht.2.1 k), ht⟩

private theorem union_zeroSelected_eq_full
    (hNew : ∀ i : Position, ∀ k : Fin 5, (1 / 50 : ℚ) ≤ (rawRow i).lower k)
    (e : ℚ) (q : ℕ) (a : ℝ) :
    let d := data e q a
    selectedIntegral d.e d.chi d.m d.omega d.rows4 d.licensed4 d.J5 d.rows5 0 =
      unionIntegral e q a := by
  let d := data e q a
  unfold unionIntegral selectedIntegral
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hJ : j ∈ d.J5 :=
    ((mem_selectedFifthCells d.e d.chi d.m d.omega d.J5 j).mp hj).1
  unfold P1ActualVariableFifthPositiveCellLimit.variableCellIntegral
  rw [union_zeroCell_eq_fullCell hNew e q a j hJ]

/-- Same original raw measure and full integral. Only the two explicitly
audited rational row-geometric projections enter; no tail estimate. -/
theorem tendsto_raw_union
    (hFirst : ∀ i : Position, (rawRow i).upper 0 ≤ (39 / 200 : ℚ))
    (hNew : ∀ i : Position, ∀ k : Fin 5, (1 / 50 : ℚ) ≤ (rawRow i).lower k)
    (e : ℚ) (he : 0 ≤ e) (q : ℕ) (a : ℝ) (ha : 0 < a) (har : a < 19/96)
    (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ)^(19/96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N : ℕ => rawDifference e q a N (cap N))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 (unionIntegral e q a)) := by
  clear he ha har
  let d := data e q a
  have hlim := tendsto_union_normalizedSaving_zeroCut hNew e q a cap hcap
  change Tendsto (fun N : ℕ => normalizedSaving d.e d.chi d.m d.omega
    d.rows4 d.licensed4 d.J5 d.rows5 N (cap N)) _
    (𝓝 (selectedIntegral d.e d.chi d.m d.omega d.rows4 d.licensed4 d.J5 d.rows5 0)) at hlim
  rw [union_zeroSelected_eq_full hNew e q a] at hlim
  apply hlim.congr'
  filter_upwards [(eventually_ge_atTop (1 : ℕ)).filter_mono
    (show (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) ≤ atTop from inf_le_left)]
    with N hN
  have hR : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  change normalizedSaving d.e d.chi d.m d.omega d.rows4 d.licensed4 d.J5 d.rows5
    N (cap N) = rawDifference e q a N (cap N)
  unfold rawDifference
  rw [raw_fourth_sub_fifth_eq_actualCharge _ N (cap N) hR,
    normalized_actualCharge_eq_literalCharge, true_literal_charge hFirst,
    ← fifthSaving_normalized_eq_tupleCharge]
  rfl

end
end ImbalancedChen.P4AOriginalNewFifthMean

#print axioms ImbalancedChen.P4AOriginalNewFifthSupportCut.unionSmallRemainder_eq_zero
#print axioms ImbalancedChen.P4AOriginalNewFifthMean.tendsto_raw_union
