import ImbalancedChen.P2OriginalLowerWOwnerCandidate

/-!
The native lower selector compares rational affine cap rows throughout
the coarse box. An actual W point whose lead exceeds the exact slope
displacement passes those existing comparisons. This pays the geometric
comparison for the original row while retaining the separate W licence.
-/

namespace ImbalancedChen.P2OriginalLowerWComparison

noncomputable section

open scoped Classical BigOperators
open P2OriginalLowerAffineTieSelector (AffineBranch)
open P2OriginalLowerBufferedAffineBoxes (inBox lowerVertex wholeBoxInfimum)
open P2OriginalLowerSelectedCapConstructor (Code strictSquareGates)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff boxOfCode cellUpper cellLower
  qCellLo_cast qCellHi_cast)
open P2OriginalLowerWholeBoxBranchSelect (SourceForm SelectedBranchData CandidateBank gapLower
  gapLower_le_eval_gap stableBase stableAlternative supportCheck sideCheck ownPrefixSlots bufferedCap)
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2OriginalLowerWNativeBinding (nativeThirdCode literal_W_source_geometry)
open P2OriginalLowerWOwnerCandidate (nativeThirdPoint nativeThirdPoint_in_box)
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)
open P2LowerCapPlanIntegerRetention (coordinate)

private theorem compact_box_width (S : CompactStart) {mesh : ℕ} (code : Code mesh) (i : Fin 5) :
    ((boxOfCode S code).hi i : ℝ) - (boxOfCode S code).lo i ≤
      logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh := by
  have ha : (S.epsilon : ℝ) < (startCutoff S.start : ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  change (P2OriginalLowerCompactStartCapConstructor.qCellHi S mesh (code i).1 : ℝ) -
      (P2OriginalLowerCompactStartCapConstructor.qCellLo S mesh (code i).1 : ℝ) ≤ _
  rw [qCellLo_cast, qCellHi_cast]
  cases (code i).1 with
  | none => simpa only [cellUpper, cellLower, sub_self] using (logPrimeMeshStep_pos ha mesh).le
  | some j =>
      change logPrimeMeshPoint _ _ mesh (j.val + 1) - logPrimeMeshPoint _ _ mesh j.val ≤ _
      rw [logPrimeMeshPoint_succ]
      linarith

/-- The rational lower vertex used by the actual comparison differs from
a point in the same coarse box by at most one width in each coordinate. -/
theorem native_gap_lower_bound (S : CompactStart) {mesh : ℕ} (code : Code mesh)
    (a b : AffineBranch 5) (t : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t) :
    a.eval t - b.eval t - (logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh) *
        (∑ i : Fin 5, |(a.slope i : ℝ) - (b.slope i : ℝ)|) ≤
      (gapLower a b (boxOfCode S code) : ℝ) := by
  let box := boxOfCode S code
  let slope := fun i => a.slope i - b.slope i
  let v := fun i => (lowerVertex slope box i : ℝ)
  let chi := logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh
  let slopeR := fun i => (a.slope i : ℝ) - (b.slope i : ℝ)
  have hv : inBox box v := by
    intro i
    obtain ⟨hl, hh⟩ := ht i
    by_cases h : 0 ≤ slope i
    · simp only [v, lowerVertex, if_pos h]
      exact ⟨le_rfl, hl.trans hh⟩
    · simp only [v, lowerVertex, if_neg h]
      exact ⟨hl.trans hh, le_rfl⟩
  have hdist (i : Fin 5) : |t i - v i| ≤ chi := by
    have hw := compact_box_width S code i
    obtain ⟨hl, hh⟩ := ht i
    obtain ⟨vl, vh⟩ := hv i
    change ((box.hi i : ℝ) - (box.lo i : ℝ)) ≤ chi at hw
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm (i : Fin 5) : slopeR i * t i ≤ slopeR i * v i + chi * |slopeR i| := by
    have h : slopeR i * (t i - v i) ≤ chi * |slopeR i| :=
      (le_abs_self _).trans (by
      rw [abs_mul, mul_comm chi]
      exact mul_le_mul_of_nonneg_left (hdist i) (abs_nonneg _))
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hgap : (gapLower a b box : ℝ) =
      (a.constant : ℝ) - (b.constant : ℝ) + ∑ i : Fin 5, slopeR i * v i := by
    unfold gapLower wholeBoxInfimum
    push_cast
    rfl
  have hpoint : a.eval t - b.eval t =
      (a.constant : ℝ) - (b.constant : ℝ) + ∑ i : Fin 5, slopeR i * t i := by
    simp [AffineBranch.eval, slopeR, sub_mul, Finset.sum_sub_distrib]
    ring
  change a.eval t - b.eval t - chi * (∑ i : Fin 5, |slopeR i|) ≤ (gapLower a b box : ℝ)
  rw [hpoint, hgap]
  linarith

/-- No tent or other W slot has the third W row's slope in slot three.
An identical affine third W cap therefore has the same original form. -/
theorem source_form_third_W_iff_third_slope (c : SourceForm) :
    c.affine.slope 2 = -(3 / 8 : ℚ) ↔ c = SourceForm.wSlot 2 := by
  cases c with
  | tentLeft mask =>
      constructor
      · intro heq
        by_cases h : (2 : Fin 5) ∈ mask <;> norm_num [SourceForm.affine, h] at heq
      · intro heq
        cases heq
  | tentRight mask =>
      constructor
      · intro heq
        by_cases h : (2 : Fin 5) ∈ mask <;> norm_num [SourceForm.affine, h] at heq
      · intro heq
        cases heq
  | wSlot j =>
      by_cases h : j = 2
      · subst j
        simp [SourceForm.affine]
      · norm_num [SourceForm.affine, h, Ne.symm h]

/-- The existing rational comparison and geometry are paid for the actual
third W candidate by its strict pointwise lead on the original native
box and the exact displacement of each competing affine row. -/
theorem native_W_comparison_geometry (S : CompactStart) {mesh N : ℕ}
    (bank : CandidateBank mesh) (e : ℚ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (row : SelectedBranchData) (hrow : row.form = SourceForm.wSlot 2)
    (p : Fin 3 → ℕ) (hp : ∀ i, coordinate N (p i) ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ)) :
    let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
    let box := boxOfCode S code
    let t := nativeThirdPoint S N p
    let chi := logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh
    let base := bank.inherited 3 code
    let rest := bank.alternatives 3 code
    let win := fun c : AffineBranch 5 => chi * (∑ i : Fin 5, |(row.cap.slope i : ℝ) - (c.slope i : ℝ)|) <
      row.cap.eval t - c.eval t
    auxiliary S code e = physical S code e + e → row ∈ rest → win base.cap →
      (∀ c ∈ rest, c.form = SourceForm.wSlot 2 ∨ win c.cap) →
      let slots := ownPrefixSlots S 3 code row.form.supportMask
      let cap := (bufferedCap S code (2 * e) row : ℝ)
      ¬ stableBase box base rest ∧ 0 < gapLower row.cap base.cap box ∧
      (∀ c ∈ rest, row.cap = c.cap ∨ 0 < gapLower row.cap c.cap box) ∧
      sideCheck row box ∧ strictSquareGates cap 0 (slots.map Slot.exponent) ∧
      strictSquareGates cap (selectedWord slots).sum (remainingWord slots) ∧
      ¬ stableAlternative S 3 code (2 * e) box base rest row := by
  dsimp only
  intro hW hmem hbase hwin
  let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
  let box := boxOfCode S code
  let t := nativeThirdPoint S N p
  let chi := logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh
  let base := bank.inherited 3 code
  let rest := bank.alternatives 3 code
  have ht : inBox box t := nativeThirdPoint_in_box S mesh N p hp
  have hgap (c : AffineBranch 5) (h : chi * (∑ i : Fin 5, |(row.cap.slope i : ℝ) - (c.slope i : ℝ)|) <
      row.cap.eval t - c.eval t) : 0 < gapLower row.cap c box := by
    have hlow := native_gap_lower_bound S code row.cap c t ht
    have hreal : (0 : ℝ) < (gapLower row.cap c box : ℝ) := by linarith
    exact_mod_cast hreal
  have hbase' := hgap base.cap hbase
  have hpos : (0 : ℝ) < (gapLower row.cap base.cap box : ℝ) := by exact_mod_cast hbase'
  have hb : ¬ stableBase box base rest := by
    intro h
    have hd := gapLower_le_eval_gap row.cap base.cap box t ht
    rcases h row hmem with heq | hbad
    · rw [heq] at hd hpos
      linarith
    · have hbad' : (0 : ℝ) < (gapLower base.cap row.cap box : ℝ) := by exact_mod_cast hbad
      have hopp := gapLower_le_eval_gap base.cap row.cap box t ht
      linarith
  have hcompetitors : ∀ c ∈ rest, row.cap = c.cap ∨ 0 < gapLower row.cap c.cap box := by
    intro c hc
    rcases hwin c hc with heq | hc'
    · exact Or.inl (by simp [SelectedBranchData.cap, hrow, heq])
    · exact Or.inr (hgap c.cap hc')
  obtain ⟨hside, hfull, hselected, _, hreject⟩ := literal_W_source_geometry S code e he hmesh hW row hrow
  exact ⟨hb, hbase', hcompetitors, hside, hfull, hselected, fun h => hreject h.1⟩

end

end ImbalancedChen.P2OriginalLowerWComparison
