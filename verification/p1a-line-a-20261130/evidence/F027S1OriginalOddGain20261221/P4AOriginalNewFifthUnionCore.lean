import ImbalancedChen.P4AOriginalNewFifthArchiveData
import ImbalancedChen.P1OriginalFifthAdoptedOwnerBank
import ImbalancedChen.P5OriginalFourthFifthSourceInputs

/-! Exact rank-five runtime prefix from the frozen actual union. Later
rank-six comparison is not imported here. None of these definitions is
an arbitrary bank or an assumed owner equality. -/
namespace ImbalancedChen.P4AOriginalNewFifthUnion
noncomputable section
open scoped Classical BigOperators
open P4AOriginalNewFifthArchiveData
open P1OriginalPrefixRowDecodeSoundness
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)
open P1OriginalFifthAdoptedOwnerBank (adoptedOwners adoptedOwners_original_decoded adoptedOwners_selected_buffer)
open P1OriginalCoarseFifthContinuation (selectedFifthCells mem_selectedFifthCells)
open P1OriginalVariableFifthContinuation (FifthRow Label5 eligible gateCheck candidate)
open P1OriginalVariableFourthContinuation (finiteMax finiteMax_row_le finiteMax_le finiteMax_seed_le)
open P5OriginalCommonRefinedConstructor (OriginalData exponent4 exponent5 actualParent5)

abbrev original (e : ℚ) (q : ℕ) (a : ℝ) :=
  P5OriginalFourthFifthSourceInputs.heldData e q ((e : ℝ) / 20) a

def rowAt (i : Position) (q : ℕ) (j : Label5 (refinedMesh q)) : FifthRow (refinedMesh q) :=
  ⟨j, maskSlots 5 (rawRow i).mask.toNat⟩

def owners (i : Position) (e : ℚ) (q : ℕ) (a : ℝ) : Finset (Label5 (refinedMesh q)) :=
  (adoptedOwners (rawRow i) e q ((e : ℝ)/20) a).filter (fun j =>
    gateCheck 0 (refinedMesh q) (rowAt i q j) = true ∧
    gateCheck e (refinedMesh q) (rowAt i q j) = true)

def newLabels (e : ℚ) (q : ℕ) (a : ℝ) : Finset (Label5 (refinedMesh q)) :=
  Finset.univ.biUnion (fun i : Position => owners i e q a)

def newRows (e : ℚ) (q : ℕ) (a : ℝ) : Finset (FifthRow (refinedMesh q)) :=
  Finset.univ.biUnion (fun i : Position => (owners i e q a).image (rowAt i q))

def data (e : ℚ) (q : ℕ) (a : ℝ) : OriginalData :=
  { original e q a with
    J5 := (original e q a).J5 ∪ newLabels e q a
    rows5 := (original e q a).rows5 ∪ newRows e q a }

@[simp] theorem same_fourth (e : ℚ) (q : ℕ) (a N : ℝ) (pre : List ℕ) :
    exponent4 (data e q a) N pre = exponent4 (original e q a) N pre := rfl

theorem rowAt_decodes (i : Position) (e : ℚ) (q : ℕ) (a : ℝ)
    (j : Label5 (refinedMesh q)) (hj : j ∈ owners i e q a) :
    rowAt i q j ∈ decodeFifthRows (rawRow i) (refinedMesh q) := by
  obtain ⟨r, hr, hcell⟩ := adoptedOwners_original_decoded _ _ _ _ _ _ (Finset.mem_filter.mp hj).1
  have hmask := decodeFifthRows_selected_eq _ _ r hr
  have heq : r = rowAt i q j := by
    cases r
    simp only [rowAt, FifthRow.mk.injEq] at *
    exact ⟨hcell,hmask⟩
  exact heq ▸ hr

theorem rowAt_eligible (i : Position) (e : ℚ) (q : ℕ) (a : ℝ)
    (j : Label5 (refinedMesh q)) (hj : j ∈ owners i e q a)
    (t : Fin 5 → ℝ) (ht : t ∈ logPrimeMeshCell 0 (19/96) (refinedMesh q) j) :
    eligible e ((e : ℝ)/20) (refinedMesh q) a (data e q a).J5 (rowAt i q j) t := by
  have ha := (Finset.mem_filter.mp hj).1
  have hs := (mem_selectedFifthCells _ _ _ _ _ _).mp (adoptedOwners_selected_buffer _ _ _ _ _ _ ha)
  have hJ : j ∈ (data e q a).J5 :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
  exact ⟨(mem_selectedFifthCells _ _ _ _ _ _).mpr ⟨hJ,hs.2⟩, (Finset.mem_filter.mp hj).2.2, ht⟩

/-- Enlarging J5 cannot activate an old row that lacked its original
label. Every source member of the old licensed rows already owns that label. -/
theorem old_row_eligible_iff (e : ℚ) (q : ℕ) (a : ℝ) (r : FifthRow (refinedMesh q))
    (hr : r ∈ (original e q a).rows5) (t : Fin 5 → ℝ) :
    eligible e ((e : ℝ)/20) (refinedMesh q) a (data e q a).J5 r t ↔
      eligible e ((e : ℝ)/20) (refinedMesh q) a (original e q a).J5 r t := by
  obtain ⟨i, hi, hcell, _, _⟩ := P1HistoricalFifthCommonPolicyInputs.full_archive_licensed_rows_source
    P5OriginalFourthFifthSourceInputs.originalRows4 P5OriginalFourthFifthSourceInputs.originalAdmission4
    e q ((e : ℝ)/20) a r hr
  have hJ : r.cell ∈ (original e q a).J5 := Finset.mem_biUnion.mpr ⟨i,hi,hcell⟩
  have hJ' : r.cell ∈ (data e q a).J5 := Finset.mem_union_left _ hJ
  simp only [eligible, mem_selectedFifthCells, hJ, hJ', true_and]

end
end ImbalancedChen.P4AOriginalNewFifthUnion

#print axioms ImbalancedChen.P4AOriginalNewFifthUnion.rowAt_decodes
#print axioms ImbalancedChen.P4AOriginalNewFifthUnion.old_row_eligible_iff
