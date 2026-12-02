import ImbalancedChen.P5OriginalLowerGainTuple
import ImbalancedChen.P2OriginalLowerCompactTraceBinding

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerCompactTraceBinding
open P2PhysicalIncomingPrefixCells
open P2OriginalLowerSelectedCapConstructor
open P2LowerCapPlanIntegerRetention

/-- The literal incoming code of the lower endpoint of a rank-r half-open
mesh cell. Padding is the original top singleton, not a physical slot. -/
def lowerGainCellCode (S : CompactStart) (m r : ℕ)
    (j : Fin r → Fin (m+1)) : Code m :=
  codeAt S m r (List.ofFn (logPrimeMeshLo (S.epsilon:ℝ)
    (startCutoff S.start:ℝ) m j))

private theorem lowerGain_exponentCode_of_mesh_cell
    (S : CompactStart) (m r : ℕ) (j : Fin r → Fin (m+1))
    (t : Fin r → ℝ) (ht : t ∈ logPrimeMeshCell
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) (i : Fin r) :
    exponentCode (S.epsilon:ℝ) (startCutoff S.start:ℝ) m (t i) = some (j i) := by
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  have hbox := logPrimeMeshCell_subset_box hab m j ht
  apply exponentCode_eq_of_cell hab
  · exact ⟨(mem_logPrimeBox.mp hbox i).1, (mem_logPrimeBox.mp hbox i).2.le⟩
  · change t i ∈ Set.Ico
      (logPrimeMeshPoint (S.epsilon:ℝ) (startCutoff S.start:ℝ) m (j i).val)
      (logPrimeMeshPoint (S.epsilon:ℝ) (startCutoff S.start:ℝ) m ((j i).val+1))
    exact (mem_logPrimeMeshCell.mp ht) i

private theorem lowerGain_exponentCode_of_mesh_lower
    (S : CompactStart) (m r : ℕ) (j : Fin r → Fin (m+1)) (i : Fin r) :
    exponentCode (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
      (logPrimeMeshLo (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j i) = some (j i) := by
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  have hb := logPrimeMeshLoHi_bounds hab m j i
  apply exponentCode_eq_of_cell hab
  · exact ⟨hb.1, hb.2.1.le.trans hb.2.2⟩
  · change logPrimeMeshLo (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j i ∈
      Set.Ico
        (logPrimeMeshPoint (S.epsilon:ℝ) (startCutoff S.start:ℝ) m (j i).val)
        (logPrimeMeshPoint (S.epsilon:ℝ) (startCutoff S.start:ℝ) m ((j i).val+1))
    exact ⟨le_rfl, hb.2.1⟩

/-- A physical tuple in a mesh cell has exactly the same entire five-slot
incoming code as that cell's lower endpoint, including padding bits. -/
theorem lowerGainCodeAt_eq_cell
    (S : CompactStart) (m r : ℕ) (_hr : r ≤ 5)
    (j : Fin r → Fin (m+1)) (t : Fin r → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    codeAt S m r (List.ofFn t) = lowerGainCellCode S m r j := by
  unfold lowerGainCellCode
  funext i
  by_cases hi : i.val < r
  · let k : Fin r := ⟨i.val, hi⟩
    have htcode := lowerGain_exponentCode_of_mesh_cell S m r j t ht k
    have hlocode := lowerGain_exponentCode_of_mesh_lower S m r j k
    simp [codeAt, incomingCode, physicalCode, P2LowerCapPlanIntegerRetention.marked, hi, k, htcode, hlocode]
  · simp [codeAt, incomingCode, physicalCode, P2LowerCapPlanIntegerRetention.marked, hi]




private theorem lowerGainStage_choice_cell {m : ℕ}
    (P : CapPlan 5 m) (k : ℕ) (a b : ℝ) (xs : List ℝ)
    (hlen : xs.length = k+1) (hklo : 2 ≤ k) (hk : k+1 ≤ 5) :
    planChoice (lowerGainStagePlan P (k+1)) a b xs =
      planChoice P a b xs := by
  unfold planChoice
  have hrank : xs.length = 3 ∨ xs.length = 4 ∨ xs.length = 5 := by omega
  rw [if_pos hrank]
  unfold incomingChoice
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with hk2 | hk3 | hk4
  · subst k
    simp [lowerGainStagePlan, hlen]
  · subst k
    simp [lowerGainStagePlan, hlen]
  · subst k
    simp [lowerGainStagePlan, hlen]

/-- At the newly admitted rank, the truncated stage uses the exact
original checked choice. All earlier trace entries are byte-identical. -/
private theorem lowerGainLevel_current_step
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (k N p : ℕ) (pre : List ℕ) (hpre : pre.length = k)
    (hklo : 2 ≤ k) (hk : k+1 ≤ 5) :
    lowerGainLevel S m e rho (k+1) N (p::pre) =
      (N:ℝ)^((planChoice
        (compactPlan S (originalLowerSourceTable S m e rho) rho)
        (S.epsilon:ℝ) (startCutoff S.start:ℝ)
        (physicalWord N (p::pre))).freeze
        (integerTrace (compactPlan S (originalLowerSourceTable S m e rho) rho)
          (S.epsilon:ℝ) (startCutoff S.start:ℝ)
          (baselineCap rho) N pre).cap) := by
  let P := compactPlan S (originalLowerSourceTable S m e rho) rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed : ℝ := baselineCap rho
  have htrace : integerTrace (lowerGainStagePlan P (k+1)) a b seed N pre =
      integerTrace P a b seed N pre := by
    have hh := lowerGainStage_trace_agree P (k+1) 5 a b seed N pre
      (by omega) (by omega)
    simpa only [lowerGainStagePlan_five] using hh
  have hword : (integerTrace P a b seed N pre).word ++ [coordinate N p] =
      physicalWord N (p::pre) := by
    rw [integerTrace_word, physicalWord_cons]
  unfold lowerGainLevel
  rw [integerTrace_cons, htrace]
  simp only [step]
  have hlen : ((integerTrace P a b seed N pre).word ++ [coordinate N p]).length = k+1 := by
    rw [integerTrace_word]
    simp [physicalWord, hpre]
  have hchoice := lowerGainStage_choice_cell P k a b
    ((integerTrace P a b seed N pre).word ++ [coordinate N p]) hlen hklo hk
  rw [hchoice, hword]

/-- The same first r physical slots are read by the next rank. -/
theorem lowerGainCodeAt_prefix_invariant
    (S : CompactStart) (m r : ℕ) (word : List ℝ) (x : ℝ)
    (hword : word.length = r) :
    prefixCode r (codeAt S m (r+1) (word ++ [x])) =
      codeAt S m r word := by
  funext i
  by_cases hi : i.val < r
  · have htake :
      List.take (r+1)
        (P2LowerCapPlanIntegerRetention.marked (word ++ [x])) =
        P2LowerCapPlanIntegerRetention.marked word ++ [(x,false)] := by
      calc
        _ = P2LowerCapPlanIntegerRetention.marked (word ++ [x]) :=
          List.take_of_length_le (by simp [P2LowerCapPlanIntegerRetention.marked, hword])
        _ = P2LowerCapPlanIntegerRetention.marked word ++ [(x,false)] := by
          simp [P2LowerCapPlanIntegerRetention.marked]
    simp only [codeAt, incomingCode,
      P2OriginalLowerSelectedCapConstructor.prefixCode, if_pos hi]
    change (physicalCode (S.epsilon:ℝ) (startCutoff S.start:ℝ) 5 m
        (List.take (r+1) (P2LowerCapPlanIntegerRetention.marked (word ++ [x])))) i =
      (physicalCode (S.epsilon:ℝ) (startCutoff S.start:ℝ) 5 m
        (List.take r (P2LowerCapPlanIntegerRetention.marked word))) i
    rw [htake, List.take_of_length_le (by simp [P2LowerCapPlanIntegerRetention.marked, hword])]
    change
      (P2PhysicalIncomingPrefixCells.exponentCode (S.epsilon:ℝ)
          (startCutoff S.start:ℝ) m
          ((P2LowerCapPlanIntegerRetention.marked word ++ [(x,false)]).getD i.val
            ((startCutoff S.start:ℝ), false)).1,
        ((P2LowerCapPlanIntegerRetention.marked word ++ [(x,false)]).getD i.val
          ((startCutoff S.start:ℝ), false)).2) =
      (P2PhysicalIncomingPrefixCells.exponentCode (S.epsilon:ℝ)
          (startCutoff S.start:ℝ) m
          ((P2LowerCapPlanIntegerRetention.marked word).getD i.val
            ((startCutoff S.start:ℝ), false)).1,
        ((P2LowerCapPlanIntegerRetention.marked word).getD i.val
          ((startCutoff S.start:ℝ), false)).2)
    rw [List.getD_append _ _ _ _ (by simp [P2LowerCapPlanIntegerRetention.marked, hword, hi])]
  · simp [P2OriginalLowerSelectedCapConstructor.prefixCode,
      codeAt, incomingCode, physicalCode,
      P2LowerCapPlanIntegerRetention.marked, hi, hword,
      P2PhysicalIncomingPrefixCells.exponentCode]

/-- The codeAt constructor already pads every unused physical slot by
(none,false), so prefixing at its own rank is idempotent. -/
theorem lowerGainCodeAt_prefix_idem
    (S : CompactStart) (m r : ℕ) (word : List ℝ) :
    prefixCode r (codeAt S m r word) = codeAt S m r word := by
  funext i
  by_cases hi : i.val < r
  · simp [P2OriginalLowerSelectedCapConstructor.prefixCode, hi]
  · simp [P2OriginalLowerSelectedCapConstructor.prefixCode,
      codeAt, incomingCode, physicalCode,
      P2LowerCapPlanIntegerRetention.marked, hi,
      P2PhysicalIncomingPrefixCells.exponentCode]

/-- A checked rank-three cap only reads the first three incoming cells. -/
theorem lowerGainCap3_prefix_congr
    (S : CompactStart) {m : ℕ} (T : BranchTable m) (rho : ℝ)
    (c₁ c₂ : Code m)
    (h : prefixCode 3 c₁ = prefixCode 3 c₂) :
    P2OriginalLowerCompactStartCapConstructor.cap3 S T rho c₁ =
      P2OriginalLowerCompactStartCapConstructor.cap3 S T rho c₂ := by
  change P2OriginalLowerCompactStartCapConstructor.checkedCap
      S T 3 (baselineCap rho) c₁ =
    P2OriginalLowerCompactStartCapConstructor.checkedCap
      S T 3 (baselineCap rho) c₂
  have h' : prefixCode ((3 : Fin 6).val) c₁ =
      prefixCode ((3 : Fin 6).val) c₂ := by simpa using h
  unfold P2OriginalLowerCompactStartCapConstructor.checkedCap
    P2OriginalLowerCompactStartCapConstructor.checkedChoice
  simp only [h']

/-- A checked rank-four cap only reads the first four incoming cells;
its inherited third cap is consequently unchanged as well. -/
theorem lowerGainCap4_prefix_congr
    (S : CompactStart) {m : ℕ} (T : BranchTable m) (rho : ℝ)
    (c₁ c₂ : Code m)
    (h : prefixCode 4 c₁ = prefixCode 4 c₂) :
    P2OriginalLowerCompactStartCapConstructor.cap4 S T rho c₁ =
      P2OriginalLowerCompactStartCapConstructor.cap4 S T rho c₂ := by
  have h3 : prefixCode 3 c₁ = prefixCode 3 c₂ := by
    apply prefixCode_future_invariant
    intro i hi
    have h4 := congrFun h i
    have hi4 : i.val < 4 := by omega
    simpa only [P2OriginalLowerSelectedCapConstructor.prefixCode, if_pos hi4] using h4
  change P2OriginalLowerCompactStartCapConstructor.checkedCap
      S T 4 (P2OriginalLowerCompactStartCapConstructor.cap3 S T rho c₁) c₁ =
    P2OriginalLowerCompactStartCapConstructor.checkedCap
      S T 4 (P2OriginalLowerCompactStartCapConstructor.cap3 S T rho c₂) c₂
  rw [lowerGainCap3_prefix_congr S T rho c₁ c₂ h3]
  have h4' : prefixCode ((4 : Fin 6).val) c₁ =
      prefixCode ((4 : Fin 6).val) c₂ := by simpa using h
  unfold P2OriginalLowerCompactStartCapConstructor.checkedCap
    P2OriginalLowerCompactStartCapConstructor.checkedChoice
  rw [h4']

/-- A checked rank-five cap only reads its five physical incoming cells. -/
theorem lowerGainCap5_prefix_congr
    (S : CompactStart) {m : ℕ} (T : BranchTable m) (rho : ℝ)
    (c₁ c₂ : Code m)
    (h : prefixCode 5 c₁ = prefixCode 5 c₂) :
    P2OriginalLowerCompactStartCapConstructor.cap5 S T rho c₁ =
      P2OriginalLowerCompactStartCapConstructor.cap5 S T rho c₂ := by
  have h4 : prefixCode 4 c₁ = prefixCode 4 c₂ := by
    apply prefixCode_future_invariant
    intro i hi
    have h5 := congrFun h i
    have hi5 : i.val < 5 := by omega
    simpa only [P2OriginalLowerSelectedCapConstructor.prefixCode, if_pos hi5] using h5
  change P2OriginalLowerCompactStartCapConstructor.checkedCap
      S T 5 (P2OriginalLowerCompactStartCapConstructor.cap4 S T rho c₁) c₁ =
    P2OriginalLowerCompactStartCapConstructor.checkedCap
      S T 5 (P2OriginalLowerCompactStartCapConstructor.cap4 S T rho c₂) c₂
  rw [lowerGainCap4_prefix_congr S T rho c₁ c₂ h4]
  have h5' : prefixCode ((5 : Fin 6).val) c₁ =
      prefixCode ((5 : Fin 6).val) c₂ := by simpa using h
  unfold P2OriginalLowerCompactStartCapConstructor.checkedCap
    P2OriginalLowerCompactStartCapConstructor.checkedChoice
  rw [h5']


/-- The actual rank-three trace freezes exactly the checked third cap. -/
private theorem lowerGainTrace_cap_three
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p3 p2 p1 : ℕ) :
    (integerTrace (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
      [p3,p2,p1]).cap =
      cap3 S (originalLowerSourceTable S m e rho) rho
        (codeAt S m 3 (physicalWord N [p3,p2,p1])) := by
  let T := originalLowerSourceTable S m e rho
  let P := compactPlan S T rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed : ℝ := baselineCap rho
  rw [integerTrace_cons]
  let H := integerTrace P a b seed N [p2,p1]
  have hlen : H.word.length = 2 := by
    simp [H, integerTrace_word, physicalWord]
  have hcap : H.cap = seed := by
    simp [H, integerTrace, physicalWord, run, step, planChoice, root, CapChoice.freeze]
  rw [compact_step_three_cap S T rho (coordinate N p3) H hlen hcap]
  simp [H, integerTrace_word, physicalWord, coordinate, T]

/-- The actual rank-four trace uses the third cap inherited from the same
first three physical slots, then freezes the checked fourth cap. -/
private theorem lowerGainTrace_cap_four
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p4 p3 p2 p1 : ℕ) :
    (integerTrace (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
      [p4,p3,p2,p1]).cap =
      cap4 S (originalLowerSourceTable S m e rho) rho
        (codeAt S m 4 (physicalWord N [p4,p3,p2,p1])) := by
  let T := originalLowerSourceTable S m e rho
  let P := compactPlan S T rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed : ℝ := baselineCap rho
  rw [integerTrace_cons]
  let H := integerTrace P a b seed N [p3,p2,p1]
  have hlen : H.word.length = 3 := by
    simp [H, integerTrace_word, physicalWord]
  have hcapOld := lowerGainTrace_cap_three S m e rho N p3 p2 p1
  have hcapOld' : H.cap = cap3 S T rho (codeAt S m 3 H.word) := by
    simpa [H, integerTrace_word] using hcapOld
  have hprefix0 := lowerGainCodeAt_prefix_invariant S m 3 H.word
    (coordinate N p4) (by simp [H, integerTrace_word, physicalWord])
  have hprefix : prefixCode 3 (codeAt S m 4 (H.word ++ [coordinate N p4])) =
      prefixCode 3 (codeAt S m 3 H.word) :=
    hprefix0.trans (lowerGainCodeAt_prefix_idem S m 3 H.word).symm
  have hcap : H.cap =
      cap3 S T rho (codeAt S m 4 (H.word ++ [coordinate N p4])) := by
    exact hcapOld'.trans
      (lowerGainCap3_prefix_congr S T rho
        (codeAt S m 4 (H.word ++ [coordinate N p4]))
        (codeAt S m 3 H.word) hprefix).symm
  rw [compact_step_four_cap S T rho (coordinate N p4) H hlen hcap]
  simp [H, integerTrace_word, physicalWord, coordinate, T]

/-- The actual rank-five trace inherits the same fourth cap and freezes
the fifth cap from the full five-slot incoming code. -/
private theorem lowerGainTrace_cap_five
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p5 p4 p3 p2 p1 : ℕ) :
    (integerTrace (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
      [p5,p4,p3,p2,p1]).cap =
      cap5 S (originalLowerSourceTable S m e rho) rho
        (codeAt S m 5 (physicalWord N [p5,p4,p3,p2,p1])) := by
  let T := originalLowerSourceTable S m e rho
  let P := compactPlan S T rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed : ℝ := baselineCap rho
  rw [integerTrace_cons]
  let H := integerTrace P a b seed N [p4,p3,p2,p1]
  have hlen : H.word.length = 4 := by
    simp [H, integerTrace_word, physicalWord]
  have hcapOld := lowerGainTrace_cap_four S m e rho N p4 p3 p2 p1
  have hcapOld' : H.cap = cap4 S T rho (codeAt S m 4 H.word) := by
    simpa [H, integerTrace_word] using hcapOld
  have hprefix0 := lowerGainCodeAt_prefix_invariant S m 4 H.word
    (coordinate N p5) (by simp [H, integerTrace_word, physicalWord])
  have hprefix : prefixCode 4 (codeAt S m 5 (H.word ++ [coordinate N p5])) =
      prefixCode 4 (codeAt S m 4 H.word) :=
    hprefix0.trans (lowerGainCodeAt_prefix_idem S m 4 H.word).symm
  have hcap : H.cap =
      cap4 S T rho (codeAt S m 5 (H.word ++ [coordinate N p5])) := by
    exact hcapOld'.trans
      (lowerGainCap4_prefix_congr S T rho
        (codeAt S m 5 (H.word ++ [coordinate N p5]))
        (codeAt S m 4 H.word) hprefix).symm
  rw [compact_step_five_cap S T rho (coordinate N p5) H hlen hcap]
  simp [H, integerTrace_word, physicalWord, coordinate, T]



/-- The real prime tuple and the integer history have identical chronological
log coordinates; this is the bridge from actual tuples to the policy code. -/
theorem lowerGainCodeAt_actualTuple_eq_cell
    (S : CompactStart) (m r : ℕ) (N : ℕ) (hr : r ≤ 5)
    (p : Fin r → ℕ) (j : Fin r → Fin (m+1))
    (ht : actualPrimeTupleLog N p ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    codeAt S m r (physicalWord N (List.ofFn p).reverse) =
      lowerGainCellCode S m r j := by
  have hword : physicalWord N (List.ofFn p).reverse =
      List.ofFn (actualPrimeTupleLog N p) := by
    simp only [P2LowerCapPlanIntegerRetention.physicalWord, List.reverse_reverse,
      List.map_ofFn]
    rfl
  rw [hword]
  exact lowerGainCodeAt_eq_cell S m r hr j (actualPrimeTupleLog N p) ht

/-- Prefixing an actual tuple retains its original chronological coordinates. -/
def lowerGainTuplePrefix {r s : ℕ} (hrs : r ≤ s)
    (p : Fin s → ℕ) : Fin r → ℕ :=
  fun i => p ⟨i.val, i.isLt.trans_le hrs⟩

/-- The original stage-two baseline is the literal seed cap. -/
theorem lowerGainLevel_stage2_eq_seed
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p : Fin 3 → ℕ) :
    lowerGainLevel S m e rho 2 N (List.ofFn p).reverse =
      (N:ℝ)^baselineCap rho := by
  unfold lowerGainLevel
  rw [lowerGainStage_two_cap]

/-- F089's third cap is constant on each genuine three-prime mesh cell. -/
theorem lowerGainLevel_stage3_cell
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p : Fin 3 → ℕ) (j : Fin 3 → Fin (m+1))
    (ht : actualPrimeTupleLog N p ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    lowerGainLevel S m e rho 3 N (List.ofFn p).reverse =
      (N:ℝ)^(cap3 S (originalLowerSourceTable S m e rho) rho
        (lowerGainCellCode S m 3 j)) := by
  let P := compactPlan S (originalLowerSourceTable S m e rho) rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed : ℝ := baselineCap rho
  let hist := (List.ofFn p).reverse
  have htrace : integerTrace (lowerGainStagePlan P 3) a b seed N hist =
      integerTrace P a b seed N hist := by
    have hh := lowerGainStage_trace_agree P 3 5 a b seed N hist
      (by simp [hist]) (by simp [hist])
    simpa only [lowerGainStagePlan_five] using hh
  unfold lowerGainLevel
  rw [htrace]
  have hcap : (integerTrace P a b seed N hist).cap =
      cap3 S (originalLowerSourceTable S m e rho) rho
        (codeAt S m 3 (physicalWord N hist)) := by
    simpa [hist] using lowerGainTrace_cap_three S m e rho N (p 2) (p 1) (p 0)
  rw [hcap]
  have hcode0 := lowerGainCodeAt_actualTuple_eq_cell S m 3 N (by omega) p j ht
  have hcode : codeAt S m 3 (physicalWord N hist) =
      lowerGainCellCode S m 3 j := by simpa [hist] using hcode0
  rw [hcode]

/-- The fourth cap is constant on each genuine four-prime mesh cell. -/
theorem lowerGainLevel_stage4_cell
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p : Fin 4 → ℕ) (j : Fin 4 → Fin (m+1))
    (ht : actualPrimeTupleLog N p ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    lowerGainLevel S m e rho 4 N (List.ofFn p).reverse =
      (N:ℝ)^(cap4 S (originalLowerSourceTable S m e rho) rho
        (lowerGainCellCode S m 4 j)) := by
  let P := compactPlan S (originalLowerSourceTable S m e rho) rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed : ℝ := baselineCap rho
  let hist := (List.ofFn p).reverse
  have htrace : integerTrace (lowerGainStagePlan P 4) a b seed N hist =
      integerTrace P a b seed N hist := by
    have hh := lowerGainStage_trace_agree P 4 5 a b seed N hist
      (by simp [hist]) (by simp [hist])
    simpa only [lowerGainStagePlan_five] using hh
  unfold lowerGainLevel
  rw [htrace]
  have hcap : (integerTrace P a b seed N hist).cap =
      cap4 S (originalLowerSourceTable S m e rho) rho
        (codeAt S m 4 (physicalWord N hist)) := by
    simpa [hist] using lowerGainTrace_cap_four S m e rho N
      (p 3) (p 2) (p 1) (p 0)
  rw [hcap]
  have hcode0 := lowerGainCodeAt_actualTuple_eq_cell S m 4 N (by omega) p j ht
  have hcode : codeAt S m 4 (physicalWord N hist) =
      lowerGainCellCode S m 4 j := by simpa [hist] using hcode0
  rw [hcode]

/-- The fifth cap is constant on each genuine five-prime mesh cell. -/
theorem lowerGainLevel_stage5_cell
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p : Fin 5 → ℕ) (j : Fin 5 → Fin (m+1))
    (ht : actualPrimeTupleLog N p ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    lowerGainLevel S m e rho 5 N (List.ofFn p).reverse =
      (N:ℝ)^(cap5 S (originalLowerSourceTable S m e rho) rho
        (lowerGainCellCode S m 5 j)) := by
  let hist := (List.ofFn p).reverse
  unfold lowerGainLevel
  rw [lowerGainStagePlan_five]
  have hcap0 := lowerGainTrace_cap_five S m e rho N
    (p 4) (p 3) (p 2) (p 1) (p 0)
  have hcap : (integerTrace (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N hist).cap =
      cap5 S (originalLowerSourceTable S m e rho) rho
        (codeAt S m 5 (physicalWord N hist)) := by
    simpa [hist] using hcap0
  rw [hcap]
  have hcode0 := lowerGainCodeAt_actualTuple_eq_cell S m 5 N (by omega) p j ht
  have hcode : codeAt S m 5 (physicalWord N hist) =
      lowerGainCellCode S m 5 j := by simpa [hist] using hcode0
  rw [hcode]

/-- The fourth-rank cap is inherited unchanged by the fifth selected prime.
Its cell label is the actual four-coordinate ancestor, not a new choice. -/
theorem lowerGainLevel_stage4_inherited_cell
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p : Fin 5 → ℕ) (j : Fin 4 → Fin (m+1))
    (ht : actualPrimeTupleLog N (lowerGainTuplePrefix (r := 4) (s := 5) (by omega) p) ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    lowerGainLevel S m e rho 4 N (List.ofFn p).reverse =
      (N:ℝ)^(cap4 S (originalLowerSourceTable S m e rho) rho
        (lowerGainCellCode S m 4 j)) := by
  let P := compactPlan S (originalLowerSourceTable S m e rho) rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed : ℝ := baselineCap rho
  let hist := (List.ofFn p).reverse
  let pre := (List.ofFn (lowerGainTuplePrefix (r := 4) (s := 5) (by omega) p)).reverse
  have hsplit : hist = p 4 :: pre := by
    simp [hist, pre, lowerGainTuplePrefix]
  have hafter := lowerGainStage_cap_after P 4 a b seed N (p 4) pre
    (by simp [pre, lowerGainTuplePrefix])
  have htrace : integerTrace (lowerGainStagePlan P 4) a b seed N pre =
      integerTrace P a b seed N pre := by
    have hh := lowerGainStage_trace_agree P 4 5 a b seed N pre
      (by simp [pre, lowerGainTuplePrefix]) (by simp [pre, lowerGainTuplePrefix])
    simpa only [lowerGainStagePlan_five] using hh
  unfold lowerGainLevel
  change (N:ℝ)^(integerTrace (lowerGainStagePlan P 4) a b seed N hist).cap = _
  rw [hsplit, hafter, htrace]
  have hcap : (integerTrace P a b seed N pre).cap =
      cap4 S (originalLowerSourceTable S m e rho) rho
        (codeAt S m 4 (physicalWord N pre)) := by
    have hh := lowerGainTrace_cap_four S m e rho N
      (p 3) (p 2) (p 1) (p 0)
    simpa [pre, lowerGainTuplePrefix] using hh
  rw [hcap]
  have hcode0 := lowerGainCodeAt_actualTuple_eq_cell S m 4 N (by omega)
    (lowerGainTuplePrefix (r := 4) (s := 5) (by omega) p) j ht
  have hcode : codeAt S m 4 (physicalWord N pre) =
      lowerGainCellCode S m 4 j := by
    simpa [pre, lowerGainTuplePrefix] using hcode0
  rw [hcode]

/-- The third-rank cap is inherited unchanged by the fourth selected prime.
Its cell label is the actual three-coordinate ancestor. -/
theorem lowerGainLevel_stage3_inherited_cell
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p : Fin 4 → ℕ) (j : Fin 3 → Fin (m+1))
    (ht : actualPrimeTupleLog N (lowerGainTuplePrefix (r := 3) (s := 4) (by omega) p) ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    lowerGainLevel S m e rho 3 N (List.ofFn p).reverse =
      (N:ℝ)^(cap3 S (originalLowerSourceTable S m e rho) rho
        (lowerGainCellCode S m 3 j)) := by
  let P := compactPlan S (originalLowerSourceTable S m e rho) rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed : ℝ := baselineCap rho
  let hist := (List.ofFn p).reverse
  let pre := (List.ofFn (lowerGainTuplePrefix (r := 3) (s := 4) (by omega) p)).reverse
  have hsplit : hist = p 3 :: pre := by
    simp [hist, pre, lowerGainTuplePrefix]
  have hafter := lowerGainStage_cap_after P 3 a b seed N (p 3) pre
    (by simp [pre, lowerGainTuplePrefix])
  have htrace : integerTrace (lowerGainStagePlan P 3) a b seed N pre =
      integerTrace P a b seed N pre := by
    have hh := lowerGainStage_trace_agree P 3 5 a b seed N pre
      (by simp [pre, lowerGainTuplePrefix]) (by simp [pre, lowerGainTuplePrefix])
    simpa only [lowerGainStagePlan_five] using hh
  unfold lowerGainLevel
  change (N:ℝ)^(integerTrace (lowerGainStagePlan P 3) a b seed N hist).cap = _
  rw [hsplit, hafter, htrace]
  have hcap : (integerTrace P a b seed N pre).cap =
      cap3 S (originalLowerSourceTable S m e rho) rho
        (codeAt S m 3 (physicalWord N pre)) := by
    have hh := lowerGainTrace_cap_three S m e rho N
      (p 2) (p 1) (p 0)
    simpa [pre, lowerGainTuplePrefix] using hh
  rw [hcap]
  have hcode0 := lowerGainCodeAt_actualTuple_eq_cell S m 3 N (by omega)
    (lowerGainTuplePrefix (r := 3) (s := 4) (by omega) p) j ht
  have hcode : codeAt S m 3 (physicalWord N pre) =
      lowerGainCellCode S m 3 j := by
    simpa [pre, lowerGainTuplePrefix] using hcode0
  rw [hcode]


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
