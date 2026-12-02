import ImbalancedChen.P5OriginalLowerGainCellCaps

/-! F089: exact old lower-tree admission on the three ordinary gain
domains. Fourth admission uses C3, even when a new C4 is available;
the fifth rank is an odd bypass. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2LowerCapPlanIntegerRetention P2PhysicalIncomingPrefixCells
open P2OriginalLowerCompactStartCapConstructor
open P5OriginalStartsCommonBetaCount

/-- The original first square and second cube. Neither uses a later cap. -/
theorem lowerGainPolicy_two_iff
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (k N p1 p2 : ℕ) :
    lowerGainPolicy S m e rho k N [p2,p1] = true ↔
      2*coordinate N p1 < baselineCap rho ∧
      coordinate N p1+3*coordinate N p2 < baselineCap rho := by
  unfold lowerGainPolicy
  rw [retainEven_cons_iff, retainEven_cons_iff]
  simp [retainEven, integerTrace, physicalWord, run, step, root, planChoice,
    CapChoice.freeze, admission]

/-- The third cap read from the actual trace at the projected cell. -/
private theorem lowerGainTrace_three_cell
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (hN : 1 < (N:ℝ)) (p : Fin 3 → ℕ) (j : Fin 3 → Fin (m+1))
    (ht : actualPrimeTupleLog N p ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (k : ℕ) (hk : 3 ≤ k) :
    (integerTrace (lowerGainStagePlan
      (compactPlan S (originalLowerSourceTable S m e rho) rho) k)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
      (List.ofFn p).reverse).cap =
      cap3 S (originalLowerSourceTable S m e rho) rho
        (lowerGainCellCode S m 3 j) := by
  have h := lowerGainLevel_stage3_cell S m e rho N p j ht
  unfold lowerGainLevel at h
  have ht' := lowerGainStage_trace_agree
    (compactPlan S (originalLowerSourceTable S m e rho) rho) k 3
    (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
    (List.ofFn p).reverse (by simpa using hk) (by simp)
  rw [ht']
  apply le_antisymm
  · by_contra! hn
    have hh := Real.rpow_lt_rpow_of_exponent_lt hN hn
    rw [h] at hh
    exact (lt_irrefl _ hh)
  · by_contra! hn
    have hh := Real.rpow_lt_rpow_of_exponent_lt hN hn
    rw [h] at hh
    exact (lt_irrefl _ hh)

/-- Even rank four still uses the frozen third cap, not its own new cap. -/
theorem lowerGainPolicy_four_cell_iff
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (k N : ℕ) (hk : 3 ≤ k) (hN : 1 < (N:ℝ))
    (p : Fin 4 → ℕ) (j : Fin 3 → Fin (m+1))
    (ht : actualPrimeTupleLog N
        (lowerGainTuplePrefix (r:=3) (s:=4) (by omega) p) ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    lowerGainPolicy S m e rho k N (List.ofFn p).reverse = true ↔
      (2*coordinate N (p 0) < baselineCap rho ∧
       coordinate N (p 0)+3*coordinate N (p 1) < baselineCap rho) ∧
      coordinate N (p 0)+coordinate N (p 1)+coordinate N (p 2)+
        3*coordinate N (p 3) <
          cap3 S (originalLowerSourceTable S m e rho) rho
            (lowerGainCellCode S m 3 j) := by
  have hcap := lowerGainTrace_three_cell S m e rho N hN
    (lowerGainTuplePrefix (r:=3) (s:=4) (by omega) p) j ht k hk
  have hcap' :
    (integerTrace (lowerGainStagePlan
      (compactPlan S (originalLowerSourceTable S m e rho) rho) k)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
      [p 2,p 1,p 0]).cap =
      cap3 S (originalLowerSourceTable S m e rho) rho
        (lowerGainCellCode S m 3 j) := by
    simpa [lowerGainTuplePrefix,List.ofFn_succ] using hcap
  have hlist : (List.ofFn p).reverse = [p 3,p 2,p 1,p 0] := by
    simp [List.ofFn_succ]
  rw [hlist]
  unfold lowerGainPolicy
  rw [retainEven_cons_iff, even_rank_cube _ _ _ _ _ _ _ (by simp) (by simp),
    odd_rank_bypass _ _ _ _ _ _ _ (by simp) (by simp), hcap']
  change (lowerGainPolicy S m e rho k N [p 1,p 0] = true ∧ _) ↔ _
  rw [lowerGainPolicy_two_iff]
  simp [physicalWord, add_assoc]

/-- The rank-three gain frontier has exactly the first two old gates. -/
theorem lowerGainValid_three_iff
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (p : Fin 3 → ℕ) :
    FirstExitValidSelection (evenFirstExitPolicy (lowerGainPolicy S m e rho 2 N))
      [] true (List.ofFn p) ↔
      2*coordinate N (p 0) < baselineCap rho ∧
      coordinate N (p 0)+3*coordinate N (p 1) < baselineCap rho := by
  simp [List.ofFn_succ, FirstExitValidSelection, evenFirstExitPolicy, lowerGainPolicy_two_iff]

/-- Rank four is fully admitted by the stage-three parent. -/
theorem lowerGainValid_four_cell_iff
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (hN : 1 < (N:ℝ)) (p : Fin 4 → ℕ) (j : Fin 3 → Fin (m+1))
    (ht : actualPrimeTupleLog N
        (lowerGainTuplePrefix (r:=3) (s:=4) (by omega) p) ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    FirstExitValidSelection (evenFirstExitPolicy (lowerGainPolicy S m e rho 3 N))
      [] true (List.ofFn p) ↔
      (2*coordinate N (p 0) < baselineCap rho ∧
       coordinate N (p 0)+3*coordinate N (p 1) < baselineCap rho) ∧
      coordinate N (p 0)+coordinate N (p 1)+coordinate N (p 2)+
        3*coordinate N (p 3) <
          cap3 S (originalLowerSourceTable S m e rho) rho
            (lowerGainCellCode S m 3 j) := by
  have h4 := lowerGainPolicy_four_cell_iff S m e rho 3 N (by decide) hN p j ht
  have hlist : (List.ofFn p).reverse = [p 3,p 2,p 1,p 0] := by
    simp [List.ofFn_succ]
  rw [hlist] at h4
  simp only [List.ofFn_succ, List.ofFn_zero, FirstExitValidSelection,
    evenFirstExitPolicy, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.true_or, true_and, and_true, lowerGainPolicy_two_iff]
  tauto

/-- The fifth gain is on the same admitted fourth history, not an upper
first-exit candidate and not an extra fifth own-cube test. -/
theorem lowerGainValid_five_cell_iff
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (hN : 1 < (N:ℝ)) (p : Fin 5 → ℕ) (j : Fin 3 → Fin (m+1))
    (ht : actualPrimeTupleLog N
        (lowerGainTuplePrefix (r:=3) (s:=5) (by omega) p) ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    FirstExitValidSelection (evenFirstExitPolicy (lowerGainPolicy S m e rho 4 N))
      [] true (List.ofFn p) ↔
      (2*coordinate N (p 0) < baselineCap rho ∧
       coordinate N (p 0)+3*coordinate N (p 1) < baselineCap rho) ∧
      coordinate N (p 0)+coordinate N (p 1)+coordinate N (p 2)+
        3*coordinate N (p 3) <
          cap3 S (originalLowerSourceTable S m e rho) rho
            (lowerGainCellCode S m 3 j) := by
  let p4 := lowerGainTuplePrefix (r:=4) (s:=5) (by omega) p
  have ht' : actualPrimeTupleLog N
        (lowerGainTuplePrefix (r:=3) (s:=4) (by omega) p4) ∈
      logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j := ht
  have h4 := lowerGainPolicy_four_cell_iff S m e rho 4 N (by decide) hN p4 j ht'
  have hlist : (List.ofFn p4).reverse = [p 3,p 2,p 1,p 0] := by
    simp [p4, lowerGainTuplePrefix, List.ofFn_succ]
  rw [hlist] at h4
  simp only [p4,lowerGainTuplePrefix] at h4
  simp only [List.ofFn_succ, List.ofFn_zero, FirstExitValidSelection,
    evenFirstExitPolicy, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.true_or, true_and, and_true, lowerGainPolicy_two_iff]
  tauto

/-- On one actual mesh cell, the prime conditions, target deletion, strict
ordering and old-parent admission are transported without multiplicity.
The mesh cutoff is the actual start cutoff. -/
private theorem lowerGain_cell_filter
    (S : CompactStart) (m r N : ℕ) (hN : 1 < N)
    (hcap : (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ))
    (j : Fin r → Fin (m+1)) (parent : Bool → List ℕ → Bool)
    (G : (Fin r → ℝ) → Prop)
    (hvalid : ∀ p : Fin r → ℕ, actualPrimeTupleLog N p ∈
        logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j →
      (FirstExitValidSelection parent [] true (List.ofFn p) ↔
        G (actualPrimeTupleLog N p))) :
    (firstExitAdmittedTuples r parent
      (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^(startCutoff S.start:ℝ)))).filter
        (fun p => actualPrimeTupleLog N p ∈
          logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) =
    (actualPrimeBoxTuples N (fun _ : Fin r => (S.epsilon:ℝ))
      (fun _ => (startCutoff S.start:ℝ))).filter
        (fun p => actualPrimeTupleLog N p ∈
          logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
          StrictAnti (actualPrimeTupleLog N p) ∧ G (actualPrimeTupleLog N p)) := by
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  ext p
  simp only [Finset.mem_filter,
    mem_actualPrimeAdmittedTuples_iff_of_cutoff_le_cap _ _ _ _ _ _ hcap,
    mem_actualPrimeBoxTuples_log_iff hN]
  constructor
  · rintro ⟨⟨hs,hp,hv⟩,ht⟩
    refine ⟨⟨fun i => ⟨(hp i).1,(hp i).2.1⟩,
      logPrimeMeshCell_subset_box hab m j ht⟩,ht,?_,(hvalid p ht).mp hv⟩
    exact (actualPrimeTupleLog_strictAnti_iff hN p
      (fun i => (hp i).1.pos)).mpr hs
  · rintro ⟨⟨hp,hb⟩,ht,hs,hg⟩
    have hpbox := (mem_actualPrimeBoxTuples_iff.mp
      ((mem_actualPrimeBoxTuples_log_iff hN
        (fun _ : Fin r => (S.epsilon:ℝ)) (fun _ => (startCutoff S.start:ℝ)) p).mpr ⟨hp,hb⟩))
    refine ⟨⟨(actualPrimeTupleLog_strictAnti_iff hN p
      (fun i => (hp i).1.pos)).mp hs,?_,(hvalid p ht).mpr hg⟩,ht⟩
    intro i
    exact ⟨(hp i).1,(hp i).2, by positivity,(hpbox i).2.2.2⟩

/-- The literal compact rank-three gain region. The initial square is
redundant on the actual start interval, and only the old second cube remains. -/
theorem lowerGainAdmitted_three_cell_filter
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (hN : 1 < N) (hmargin : 2*(startCutoff S.start:ℝ) < baselineCap rho)
    (hcap : (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ))
    (j : Fin 3 → Fin (m+1)) :
    (firstExitAdmittedTuples 3
      (evenFirstExitPolicy (lowerGainPolicy S m e rho 2 N))
      (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^(startCutoff S.start:ℝ)))).filter
        (fun p => actualPrimeTupleLog N p ∈
          logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) =
    (actualPrimeBoxTuples N (fun _ : Fin 3 => (S.epsilon:ℝ))
      (fun _ => (startCutoff S.start:ℝ))).filter
        (fun p => actualPrimeTupleLog N p ∈
          logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
          StrictAnti (actualPrimeTupleLog N p) ∧
          actualPrimeTupleLog N p 0+3*actualPrimeTupleLog N p 1 < baselineCap rho) := by
  apply lowerGain_cell_filter S m 3 N hN hcap j _
    (fun t => t 0+3*t 1 < baselineCap rho)
  intro p ht
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  have h0 := (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht) 0).2
  have hs : 2*coordinate N (p 0) < baselineCap rho := by
    change coordinate N (p 0) < (startCutoff S.start:ℝ) at h0
    linarith
  rw [lowerGainValid_three_iff S m e rho N p]
  simp only [hs, true_and]
  rfl

/-- The original fourth parent domain retains the fourth cube at its
projected, already frozen third cap. -/
theorem lowerGainAdmitted_four_cell_filter
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (hN : 1 < N) (hmargin : 2*(startCutoff S.start:ℝ) < baselineCap rho)
    (hcap : (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ))
    (j : Fin 4 → Fin (m+1)) :
    let C3 := cap3 S (originalLowerSourceTable S m e rho) rho
      (lowerGainCellCode S m 3 (historicalPrefixProject (by omega : 3 ≤ 4) j))
    (firstExitAdmittedTuples 4
      (evenFirstExitPolicy (lowerGainPolicy S m e rho 3 N))
      (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^(startCutoff S.start:ℝ)))).filter
        (fun p => actualPrimeTupleLog N p ∈
          logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) =
    (actualPrimeBoxTuples N (fun _ : Fin 4 => (S.epsilon:ℝ))
      (fun _ => (startCutoff S.start:ℝ))).filter
        (fun p => actualPrimeTupleLog N p ∈
          logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
          StrictAnti (actualPrimeTupleLog N p) ∧
          actualPrimeTupleLog N p 0+3*actualPrimeTupleLog N p 1 < baselineCap rho ∧
          actualPrimeTupleLog N p 0+actualPrimeTupleLog N p 1+
            actualPrimeTupleLog N p 2+3*actualPrimeTupleLog N p 3 < C3) := by
  dsimp only
  let G : (Fin 4 → ℝ) → Prop := fun t =>
    t 0+3*t 1 < baselineCap rho ∧ t 0+t 1+t 2+3*t 3 <
      cap3 S (originalLowerSourceTable S m e rho) rho
        (lowerGainCellCode S m 3 (historicalPrefixProject (by decide : 3 ≤ 4) j))
  have hvalid : ∀ p : Fin 4 → ℕ, actualPrimeTupleLog N p ∈
        logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j →
      (FirstExitValidSelection (evenFirstExitPolicy (lowerGainPolicy S m e rho 3 N))
        [] true (List.ofFn p) ↔ G (actualPrimeTupleLog N p)) := by
    intro p ht
    have hp := mem_logPrimeMeshCell_historicalPrefixProject (by omega : 3 ≤ 4) ht
    have hN' : (1:ℝ) < N := by exact_mod_cast hN
    have hv := lowerGainValid_four_cell_iff S m e rho N hN' p
      (historicalPrefixProject (by omega : 3 ≤ 4) j) hp
    have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
      exact_mod_cast S.epsilon_lt_start
    have h0 := (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht) 0).2
    have hs : 2*coordinate N (p 0) < baselineCap rho := by
      change coordinate N (p 0) < (startCutoff S.start:ℝ) at h0
      linarith
    rw [hv]
    simp only [hs,true_and]
    rfl
  have hh := lowerGain_cell_filter S m 4 N hN hcap j
    (evenFirstExitPolicy (lowerGainPolicy S m e rho 3 N)) G hvalid
  ext p
  have hm := congrArg (fun A : Finset (Fin 4 → ℕ) => p ∈ A) hh
  simpa only [Finset.mem_filter,G] using Iff.of_eq hm


/-- The fifth ordinary gain uses the same fourth admission, with only
the additional strict ordering of its fifth prime. -/
theorem lowerGainAdmitted_five_cell_filter
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (hN : 1 < N) (hmargin : 2*(startCutoff S.start:ℝ) < baselineCap rho)
    (hcap : (N:ℝ)^(startCutoff S.start:ℝ) ≤ (commonCap N:ℝ))
    (j : Fin 5 → Fin (m+1)) :
    let C3 := cap3 S (originalLowerSourceTable S m e rho) rho
      (lowerGainCellCode S m 3 (historicalPrefixProject (by omega : 3 ≤ 5) j))
    (firstExitAdmittedTuples 5
      (evenFirstExitPolicy (lowerGainPolicy S m e rho 4 N))
      (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^(startCutoff S.start:ℝ)))).filter
        (fun p => actualPrimeTupleLog N p ∈
          logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) =
    (actualPrimeBoxTuples N (fun _ : Fin 5 => (S.epsilon:ℝ))
      (fun _ => (startCutoff S.start:ℝ))).filter
        (fun p => actualPrimeTupleLog N p ∈
          logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ∧
          StrictAnti (actualPrimeTupleLog N p) ∧
          actualPrimeTupleLog N p 0+3*actualPrimeTupleLog N p 1 < baselineCap rho ∧
          actualPrimeTupleLog N p 0+actualPrimeTupleLog N p 1+
            actualPrimeTupleLog N p 2+3*actualPrimeTupleLog N p 3 < C3) := by
  dsimp only
  let G : (Fin 5 → ℝ) → Prop := fun t =>
    t 0+3*t 1 < baselineCap rho ∧ t 0+t 1+t 2+3*t 3 <
      cap3 S (originalLowerSourceTable S m e rho) rho
        (lowerGainCellCode S m 3 (historicalPrefixProject (by decide : 3 ≤ 5) j))
  have hvalid : ∀ p : Fin 5 → ℕ, actualPrimeTupleLog N p ∈
        logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j →
      (FirstExitValidSelection (evenFirstExitPolicy (lowerGainPolicy S m e rho 4 N))
        [] true (List.ofFn p) ↔ G (actualPrimeTupleLog N p)) := by
    intro p ht
    have hp := mem_logPrimeMeshCell_historicalPrefixProject (by omega : 3 ≤ 5) ht
    have hN' : (1:ℝ) < N := by exact_mod_cast hN
    have hv := lowerGainValid_five_cell_iff S m e rho N hN' p
      (historicalPrefixProject (by omega : 3 ≤ 5) j) hp
    have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
      exact_mod_cast S.epsilon_lt_start
    have h0 := (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht) 0).2
    have hs : 2*coordinate N (p 0) < baselineCap rho := by
      change coordinate N (p 0) < (startCutoff S.start:ℝ) at h0
      linarith
    rw [hv]
    simp only [hs,true_and]
    rfl
  have hh := lowerGain_cell_filter S m 5 N hN hcap j
    (evenFirstExitPolicy (lowerGainPolicy S m e rho 4 N)) G hvalid
  ext p
  have hm := congrArg (fun A : Finset (Fin 5 → ℕ) => p ∈ A) hh
  simpa only [Finset.mem_filter,G] using Iff.of_eq hm


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

