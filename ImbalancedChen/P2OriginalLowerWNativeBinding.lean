import ImbalancedChen.P2OriginalLowerWCover
import ImbalancedChen.P2OriginalLowerRoundedCellOwnership

/-!
The literal third-slot W branch meets the geometry tested on its native
whole box. The existing selected-mask eligibility still requires a source
license for W. We identify the exact chronological row and the historical
cube wall used by that row, with the current selector definitions intact.
-/

namespace ImbalancedChen.P2OriginalLowerWNativeBinding

noncomputable section

open scoped Classical
open P2PhysicalIncomingPrefixCells (exponentCode exponentCode_membership incomingCode physicalCode CapChoice)
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactTraceBinding (codeAt compact_step_three_cap)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff boxOfCode compactPlan
  baselineCap cap3 checkedCap checkedChoice cellLower cellUpper cellLower_le_of_mem qCellHi_cast)
open P2OriginalLowerSelectedCapConstructor (Code BranchTable prefixCode strictSquareGates)
open P2OriginalLowerWholeBoxBranchSelect (SourceForm SelectedBranchData bufferedCap formRankEligible
  supportCheck sideCheck ownSlot ownPrefixSlots)
open P2OriginalLowerBoxAuxiliary (auxiliary physical rescueFloor)
open P2OriginalLowerWCover (W_buffered_row_eq_physical W_buffered_row_passes_native_geometry
  whole_box_W_full_selected_prefix_gates)

/-- For the literal W row, all geometry in the source checker is paid on
the original code. Its own mask is empty and the original inherited marks
remain. The existing eligibility case still rejects the W form. -/
theorem literal_W_source_geometry (S : CompactStart) {mesh : ℕ} (code : Code mesh)
    (e : ℚ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (row : SelectedBranchData) (hrow : row.form = SourceForm.wSlot 2) :
    let slots := ownPrefixSlots S 3 code row.form.supportMask
    let cap := (bufferedCap S code (2 * e) row : ℝ)
    sideCheck row (boxOfCode S code) ∧
      strictSquareGates cap 0 (slots.map Slot.exponent) ∧
      strictSquareGates cap (selectedWord slots).sum (remainingWord slots) ∧
      (∀ i ∈ row.form.supportMask, i.val < 3) ∧
      ¬ supportCheck S 3 code (2 * e) row := by
  have hown : ownPrefixSlots S 3 code row.form.supportMask =
      P2OriginalLowerCompactStartCapConstructor.prefixSlots S 3 code := by
    simp [hrow, SourceForm.supportMask, ownPrefixSlots, ownSlot,
      P2OriginalLowerCompactStartCapConstructor.prefixSlots,
      P2OriginalLowerCompactStartCapConstructor.upperSlot]
  have hcap := W_buffered_row_eq_physical S code e he hW row hrow
  have hgates := whole_box_W_full_selected_prefix_gates S code e he hmesh hW
  dsimp only
  rw [hcap, hown]
  refine ⟨by simp [sideCheck, hrow, SourceForm.otherTent], hgates.1, hgates.2, ?_, ?_⟩
  · simp [hrow, SourceForm.supportMask]
  · intro h
    simpa [formRankEligible, hrow] using h.1

/-- The native third-prefix row key of the original chronological prime
history. Newer primes are stored at the head of the integer history. -/
def nativeThirdCode (S : CompactStart) (mesh N p0 p1 p2 : ℕ) : Code mesh :=
  prefixCode 3 (codeAt S mesh 3 (physicalWord N [p2, p1, p0]))

private theorem native_exponent_cell_upper_add_width (S : CompactStart) (mesh : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ)) :
    cellUpper S mesh (exponentCode (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh x) ≤
      x + logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh := by
  let c := exponentCode (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh x
  have heps : (S.epsilon : ℝ) < (startCutoff S.start : ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  have hlo : cellLower S mesh c ≤ x := cellLower_le_of_mem S mesh (exponentCode_membership hx)
  have hwidth : cellUpper S mesh c - cellLower S mesh c ≤
      logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh := by
    cases c with
    | none => simpa only [cellUpper, cellLower, sub_self] using (logPrimeMeshStep_pos heps mesh).le
    | some j =>
        change logPrimeMeshPoint _ _ mesh (j.val + 1) - logPrimeMeshPoint _ _ mesh j.val ≤ _
        rw [logPrimeMeshPoint_succ]
        linarith
  change cellUpper S mesh c ≤ _
  linarith

/-- If the actual retained third history is rejected by the whole-box
historical check, its genuine second cube lies in the four-width strip
below the original incoming cap. -/
theorem retained_native_third_historical_wall (S : CompactStart) {mesh N : ℕ}
    (table : BranchTable mesh) (seedBuffer : ℝ) (p0 p1 p2 : ℕ)
    (h0 : coordinate N p0 ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (h1 : coordinate N p1 ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (hret : retainEven (compactPlan S table seedBuffer) (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) (baselineCap seedBuffer) N [p2, p1, p0] = true)
    (hmiss : ¬ P2OriginalLowerCompactStartCapConstructor.historicalGate S 3 (baselineCap seedBuffer)
      (nativeThirdCode S mesh N p0 p1 p2)) :
    0 < baselineCap seedBuffer - (coordinate N p0 + 3 * coordinate N p1) ∧
      baselineCap seedBuffer - (coordinate N p0 + 3 * coordinate N p1) ≤
        4 * logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh := by
  let P := compactPlan S table seedBuffer
  let a := (S.epsilon : ℝ)
  let b := (startCutoff S.start : ℝ)
  let seed := baselineCap seedBuffer
  let code := nativeThirdCode S mesh N p0 p1 p2
  have hretain2 := ((retainEven_cons_iff P a b seed N p2 [p1, p0]).mp hret).1
  have hadm := ((retainEven_cons_iff P a b seed N p1 [p0]).mp hretain2).2
  have hc := (even_rank_cube P a b seed N p1 [p0] (by simp) (by simp)).mp hadm
  have hseed : (integerTrace P a b seed N [p0]).cap = seed := by
    simp [integerTrace, physicalWord, run, step, root, planChoice, CapChoice.freeze]
  have hcube : coordinate N p0 + 3 * coordinate N p1 < seed := by
    rw [hseed] at hc
    simpa [physicalWord] using hc
  have hc0 : (code 0).1 = exponentCode a b mesh (coordinate N p0) := by
    simp [code, nativeThirdCode, codeAt, prefixCode, incomingCode, physicalCode, marked, physicalWord, a, b]
  have hc1 : (code 1).1 = exponentCode a b mesh (coordinate N p1) := by
    simp [code, nativeThirdCode, codeAt, prefixCode, incomingCode, physicalCode, marked, physicalWord, a, b]
  have hu0 := native_exponent_cell_upper_add_width S mesh _ h0
  have hu1 := native_exponent_cell_upper_add_width S mesh _ h1
  have hupper : seed ≤ cellUpper S mesh (code 0).1 + 3 * cellUpper S mesh (code 1).1 := by
    apply le_of_not_gt
    simpa [P2OriginalLowerCompactStartCapConstructor.historicalGate, seed, code] using hmiss
  rw [hc0, hc1] at hupper
  exact ⟨by linarith, by linarith⟩

/-- If the actual buffered third cap does not improve the parent, the
pointwise W gain is bounded by its original physical buffer and the
third slot's exact mesh displacement. -/
theorem native_W_parent_miss_le_point_gain (S : CompactStart) {mesh N : ℕ}
    (p0 p1 p2 : ℕ) (e : ℚ) (parent : ℝ)
    (h2 : coordinate N p2 ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (hmiss : (physical S (nativeThirdCode S mesh N p0 p1 p2) e : ℝ) ≤ parent) :
    VariableEnvelope.B (coordinate N p2) - parent ≤ 2 * (e : ℝ) +
      3 / 8 * logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh := by
  let code := nativeThirdCode S mesh N p0 p1 p2
  have hc2 : (code 2).1 = exponentCode (S.epsilon : ℝ) (startCutoff S.start : ℝ)
      mesh (coordinate N p2) := by
    simp [code, nativeThirdCode, codeAt, prefixCode, incomingCode, physicalCode, marked, physicalWord]
  have hu2 := native_exponent_cell_upper_add_width S mesh _ h2
  have hhi : ((boxOfCode S code).hi 2 : ℝ) = cellUpper S mesh (code 2).1 :=
    qCellHi_cast S mesh (code 2).1
  rw [hc2] at hhi
  have hiBound : ((boxOfCode S code).hi 2 : ℝ) ≤ coordinate N p2 +
      logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh := by
    rw [hhi]
    exact hu2
  have hfloorQ : 153 / 256 - 3 * (boxOfCode S code).hi 2 / 8 ≤ rescueFloor S code :=
    le_max_right _ _
  have hfloor : 153 / 256 - 3 * ((boxOfCode S code).hi 2 : ℝ) / 8 ≤ (rescueFloor S code : ℝ) := by
    have hcast : ((153 / 256 - 3 * (boxOfCode S code).hi 2 / 8 : ℚ) : ℝ) ≤
        (rescueFloor S code : ℝ) := by exact_mod_cast hfloorQ
    push_cast at hcast
    exact hcast
  have hphys : (physical S code e : ℝ) = (rescueFloor S code : ℝ) - 2 * (e : ℝ) := by
    simp [physical]
  change (physical S code e : ℝ) ≤ parent at hmiss
  dsimp [VariableEnvelope.B, VariableEnvelope.cap]
  linarith

/-- A stored literal W scalar row that passes the actual historical and
parent checks freezes at the physical W cap in the unchanged native
integer trace. The stored-row equality is the selector's data port. -/
theorem native_third_W_cap_from_row (S : CompactStart) {mesh N : ℕ}
    (table : BranchTable mesh) (seedBuffer : ℝ) (p0 p1 p2 : ℕ) (e : ℚ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (row : SelectedBranchData) (hrow : row.form = SourceForm.wSlot 2) :
    let code := nativeThirdCode S mesh N p0 p1 p2
    auxiliary S code e = physical S code e + e →
    baselineCap seedBuffer < (physical S code e : ℝ) →
    P2OriginalLowerCompactStartCapConstructor.historicalGate S 3 (baselineCap seedBuffer) code →
    table.row 3 code = some (bufferedCap S code (2 * e) row, row.argument) →
    (integerTrace (compactPlan S table seedBuffer) (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) (baselineCap seedBuffer) N [p2, p1, p0]).cap =
        (physical S code e : ℝ) := by
  dsimp only
  intro hW hparent hhist hstored
  let P := compactPlan S table seedBuffer
  let a := (S.epsilon : ℝ)
  let b := (startCutoff S.start : ℝ)
  let seed := baselineCap seedBuffer
  let H := integerTrace P a b seed N [p1, p0]
  let code := nativeThirdCode S mesh N p0 p1 p2
  have hlen : H.word.length = 2 := by simp [H, physicalWord]
  have hseed : H.cap = seed := by
    simp [H, integerTrace, physicalWord, run, step, root, planChoice, CapChoice.freeze]
  have hgate := W_buffered_row_passes_native_geometry S code e he hmesh hW row hrow seed hparent hhist
  have hc := W_buffered_row_eq_physical S code e he hW row hrow
  rw [integerTrace_cons, compact_step_three_cap S table seedBuffer (coordinate N p2) H hlen hseed]
  have hword : H.word ++ [coordinate N p2] = physicalWord N [p2, p1, p0] := by
    rw [physicalWord_cons]
    simp [H]
  rw [hword]
  unfold cap3 checkedCap checkedChoice
  change (match table.row 3 code with
        | none => CapChoice.inherit 2
        | some (candidate, argument) =>
          if P2OriginalLowerCompactStartCapConstructor.branchGates S 3 seed candidate code
          then CapChoice.fresh candidate argument else CapChoice.inherit 2).freeze seed =
    (physical S code e : ℝ)
  change table.row 3 code = some (bufferedCap S code (2 * e) row, row.argument) at hstored
  rw [hstored]
  change (if P2OriginalLowerCompactStartCapConstructor.branchGates S 3 seed
        (bufferedCap S code (2 * e) row : ℝ) code then
      CapChoice.fresh (bufferedCap S code (2 * e) row : ℝ) row.argument
    else CapChoice.inherit 2).freeze seed = (physical S code e : ℝ)
  rw [if_pos hgate]
  change (bufferedCap S code (2 * e) row : ℝ) = (physical S code e : ℝ)
  rw [hc]

end

end ImbalancedChen.P2OriginalLowerWNativeBinding
