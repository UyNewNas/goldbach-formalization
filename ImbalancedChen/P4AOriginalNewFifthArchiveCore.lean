import ImbalancedChen.P4AOriginalNewFifthArchiveData
import ImbalancedChen.P4AOriginalNewFifthBoxIntegral
import ImbalancedChen.P5OriginalHistoryGapCorner

/-! Numeric tests read only actual original row fields. One third component
must beat the H3 test throughout the box. The two selected fifth tent
planes must beat every support gate. The integral comparison is proved
separately from these rational checks. -/
namespace ImbalancedChen.P4AOriginalNewFifthArchive
open P4AOriginalNewFifthArchiveData P4AOriginalNewFifthArchiveReader
open P4AOriginalNewFifthBoxIntegral
open P1OriginalPrefixRowDecodeSoundness
open P1OriginalFifthCorrelatedRawBoxGates
open scoped BigOperators

def Geometry (r : FifthWireRow) : Prop :=
  (∀ i, 0 ≤ r.lo i) ∧ (∀ i, 1/50 ≤ r.lower i) ∧ r.upper 0 ≤ 39/200 ∧
    (∀ j : Fin 4, r.upper j.succ ≤ r.lower j.castSucc) ∧
    17 ≤ r.mask ∧ r.mask ≤ 31 ∧ 0 < r.ratioB ∧ 0 < r.vertexGapSum ∧
    correlatedRawBoxGateCheck 0 r = true ∧ 1/1600 ≤ gateMarginQ 0 r ∧
    1/1600 ≤ P5OriginalHistoryGapCorner.rawThirdGapQ r

instance (r : FifthWireRow) : Decidable (Geometry r) := by
  unfold Geometry
  infer_instance

def CheckRow (g : ℕ) (x : ℕ × ℕ) : Prop :=
  (wire x).grid = (g : ℤ) ∧ saved? x = some (saved x) ∧ 0 < saved x ∧
    Geometry (wire x) ∧ RowFacts (wire x) (saved x)

instance (g : ℕ) (x : ℕ × ℕ) : Decidable (CheckRow g x) := by unfold CheckRow; infer_instance

def Checked (b : BlockIndex) : Prop :=
  (block b).cellsHeader = expectedHeader (count b) false ∧
  (block b).floorsHeader = expectedHeader (count b) true ∧
  (block b).words.size = count b ∧ (block b).words.total saved = floorSum b ∧
  (block b).words.all (fun x => decide (CheckRow (grid b) x)) = true

instance (b : BlockIndex) : Decidable (Checked b) := by unfold Checked; infer_instance


theorem position_checks_of_checked (hc : ∀ b, Checked b) (i : Position) : CheckRow (grid i.1) (packed i) :=
  of_decide_eq_true ((block i.1).words.all_spec _ (hc i.1).2.2.2.2 _
    (List.getElem_mem i.2.isLt))

theorem geometry_of_checked (hc : ∀ b, Checked b) (i : Position) : Geometry (rawRow i) := (position_checks_of_checked hc i).2.2.2.1
theorem facts_of_checked (hc : ∀ b, Checked b) (i : Position) : RowFacts (rawRow i) (floorNumerator i) := (position_checks_of_checked hc i).2.2.2.2
theorem row_grid_of_checked (hc : ∀ b, Checked b) (i : Position) : (rawRow i).grid = (grid i.1 : ℤ) := (position_checks_of_checked hc i).1

private theorem indexed_list_sum {α : Type*} [AddCommMonoid α] (xs : List (ℕ × ℕ))
    (f : ℕ × ℕ → α) : (∑ i : Fin xs.length, f xs[i.val]) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  have h : List.ofFn (fun i : Fin xs.length => xs[i.val]) = xs := List.ofFn_getElem
  simpa only [List.map_ofFn, Function.comp_def] using
    congrArg (fun ys : List (ℕ × ℕ) => (ys.map f).sum) h

theorem block_floor_sum_of_checked (hc : ∀ b, Checked b) (b : BlockIndex) :
    (∑ j : Fin (block b).words.list.length, floorNumerator ⟨b,j⟩) = floorSum b := by
  change (∑ j : Fin _, saved (block b).words.list[j.val]) = _
  rw [indexed_list_sum, Words.sum_list]
  exact (hc b).2.2.2.1

set_option maxRecDepth 32768 in
theorem exact_counts : (∑ k : Fin 47, count (false,k)) = 43236 ∧
    (∑ k : Fin 47, count (true,k)) = 1720184 := by decide

set_option maxRecDepth 32768 in
theorem original_block_totals : (∑ b : BlockIndex, floorSum b) = 1648717268323516459667 := by decide

theorem original_sum_Q80_of_checked (hc : ∀ b, Checked b) : (∑ i : Position, floorNumerator i) = 1648717268323516459667 := by
  rw [Fintype.sum_sigma]
  simpa only [block_floor_sum_of_checked hc] using original_block_totals

noncomputable section
open MeasureTheory
open P1OriginalFifthActualB13IntegralError (positiveKernel)

def literalIntegral (i : Position) : ℝ := ∫ t in (rawRow i).originalBox, positiveKernel (rawRow i) 0 t

/-- Exact G3 from every position in the 94 actual arrays. Each
summand is the physical-coordinate integral on that position's box,
before transferring to the mesh and its signed arithmetic mean. -/
theorem original_floor_le_full_sum_of_checked (hc : ∀ b, Checked b) :
    (1648717268323516459667 : ℝ)/2^80 ≤ ∑ i : Position, literalIntegral i := by
  calc
    (1648717268323516459667 : ℝ)/2^80 = (∑ i : Position, (floorNumerator i : ℝ))/2^80 := by
      exact congrArg (fun z : ℝ => z / 2^80)
        (by exact_mod_cast (original_sum_Q80_of_checked hc).symm)
    _ = ∑ i : Position, (floorNumerator i : ℝ)/2^80 := Finset.sum_div _ _ _
    _ ≤ ∑ i : Position, literalIntegral i := Finset.sum_le_sum (fun i _ =>
      saved_floor_le_literal_integral (rawRow i) (floorNumerator i) (facts_of_checked hc i))

end
end ImbalancedChen.P4AOriginalNewFifthArchive
