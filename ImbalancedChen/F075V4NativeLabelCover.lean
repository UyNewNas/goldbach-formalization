import ImbalancedChen.F075V4LabelCover
import ImbalancedChen.P2OriginalLowerWNativeBinding

/-!
F075 coverW: transport finite-table coverage to the literal chronological
integer trace, including the original retained owner of an outward-rounded
coefficient. The compact half-open endpoint condition is explicit.
A failed whole-box historical gate is charged to the existing historical
wall, not asserted to have positive slack on every retained prime tuple.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (Code prefixCode)
open P2PhysicalIncomingPrefixCells
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactTraceBinding (codeAt compact_step_three_cap)
open P2OriginalLowerWNativeBinding
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2OriginalLowerRoundedCellOwnership
open P2LowerIntegerRetainedSupport (retainEven_of_newer)
open P2LowerFiniteCellRounding (label «universe»)
open P2LowerFiniteCellBetaCompiler

/-- Exact integer trace at the original third cap lookup, with no
hypothesis about the identity of its maximizing candidate. -/
theorem f075_actual_native_third_trace_cap (S : CompactStart) (m N : ℕ)
    (e : ℚ) (rho : ℝ) (p0 p1 p2 : ℕ) :
    (integerTrace (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho)
      N [p2,p1,p0]).cap =
      cap3 S (originalLowerSourceTable S m e rho) rho
        (codeAt S m 3 (physicalWord N [p2,p1,p0])) := by
  let table := originalLowerSourceTable S m e rho
  let P := compactPlan S table rho
  let a := (S.epsilon : ℝ)
  let b := (startCutoff S.start : ℝ)
  let seed := baselineCap rho
  let H := integerTrace P a b seed N [p1,p0]
  have hlen : H.word.length = 2 := by simp [H, physicalWord]
  have hseed : H.cap = seed := by
    simp [H, integerTrace, physicalWord, run, step, root, planChoice, CapChoice.freeze]
  change (integerTrace P a b seed N (p2 :: [p1,p0])).cap = _
  rw [integerTrace_cons, compact_step_three_cap S table rho (coordinate N p2) H hlen hseed]
  have hw : H.word ++ [coordinate N p2] = physicalWord N [p2,p1,p0] := by
    rw [physicalWord_cons]
    simp [H]
  rw [hw]

/-- Every genuine slot of a third prefix in the original half-open
compact interval has a real cell code, not the padded top singleton. -/
theorem f075_native_third_compact_slots (S : CompactStart) (m N : ℕ)
    (p0 p1 p2 : ℕ)
    (h0 : coordinate N p0 ∈ Set.Ico (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (h1 : coordinate N p1 ∈ Set.Ico (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (h2 : coordinate N p2 ∈ Set.Ico (S.epsilon : ℝ) (startCutoff S.start : ℝ)) :
    ∀ i : Fin 5, i.val < 3 → ((nativeThirdCode S m N p0 p1 p2) i).1 ≠ none := by
  intro i hi
  fin_cases i <;>
    simp_all [nativeThirdCode, codeAt, prefixCode, incomingCode,
      physicalCode, marked, physicalWord, exponentCode]

/-- Native W is either dominated by the actual frozen third cap or its
parent-improvement miss is paid by the literal point-gain bound, or
the retained prefix is in the original second-cube wall strip.
The conditional auxiliary W branch is explicit. -/
theorem f075_native_retained_W_cover_or_wall (S : CompactStart)
    (m N : ℕ) (e : ℚ) (rho : ℝ) (p0 p1 p2 : ℕ)
    (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m <
      (e : ℝ) / 10)
    (h0 : coordinate N p0 ∈ Set.Ico (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (h1 : coordinate N p1 ∈ Set.Ico (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (h2 : coordinate N p2 ∈ Set.Ico (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (hret : retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho)
      N [p2,p1,p0] = true) :
    let code := nativeThirdCode S m N p0 p1 p2
    let C := (integerTrace (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N [p2,p1,p0]).cap
    let width := logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m
    auxiliary S code e = physical S code e + e →
      (physical S code e : ℝ) ≤ C ∨
      VariableEnvelope.B (coordinate N p2) - baselineCap rho ≤
        2 * (e : ℝ) + 3 / 8 * width ∨
      (0 < baselineCap rho - (coordinate N p0 + 3 * coordinate N p1) ∧
        baselineCap rho - (coordinate N p0 + 3 * coordinate N p1) ≤ 4 * width) := by
  dsimp only
  intro hW
  let code := nativeThirdCode S m N p0 p1 p2
  by_cases hbetter : baselineCap rho < (physical S code e : ℝ)
  · by_cases hhist : historicalGate S 3 (baselineCap rho) code
    · left
      rw [f075_actual_native_third_trace_cap S m N e rho p0 p1 p2]
      exact f075_actual_third_cap_covers_native_W S e rho
        (codeAt S m 3 (physicalWord N [p2,p1,p0])) he hmesh hW hbetter hhist
        (f075_native_third_compact_slots S m N p0 p1 p2 h0 h1 h2)
    · right; right
      exact retained_native_third_historical_wall S (originalLowerSourceTable S m e rho)
        rho p0 p1 p2 ⟨h0.1,h0.2.le⟩ ⟨h1.1,h1.2.le⟩ hret hhist
  · right; left
    exact native_W_parent_miss_le_point_gain S p0 p1 p2 e (baselineCap rho)
      ⟨h2.1,h2.2.le⟩ (le_of_not_gt hbetter)

/-- On the original non-restored compact policy, every nonzero
small/rough product coefficient has its actual retained label owner.
If the owner has a third chronological prefix, that prefix is retained
by the identical cap plan. No arbitrary representative is introduced.
This is the entry point for the preceding cover-or-wall theorem. -/
theorem f075_active_compact_owner_third_retained (S : CompactStart)
    (m N cap : ℕ) (e : ℚ) (seedBuffer z0 z tau L : ℝ)
    (hN : 1 < (N : ℝ)) (hmargin : 2*z < baselineCap seedBuffer)
    (s d p0 p1 p2 : ℕ) (tail : List ℕ)
    (hs : s ∈ actualSmallRosserSupport N cap z0)
    (hd : d ∈ «universe» N cap z0 ((N : ℝ)^z)) :
    let P := compactPlan S (originalLowerSourceTable S m e seedBuffer) seedBuffer
    let a := (S.epsilon : ℝ)
    let b := (startCutoff S.start : ℝ)
    let seed := baselineCap seedBuffer
    let policy := retainEven P a b seed N
    let owner := retainedCellOwner policy N cap z0 ((N : ℝ)^z) tau (label N tau d)
    rho policy N cap z0 ((N : ℝ)^z) tau L (s*d) ≠ 0 →
    owner.primeFactorsList.reverse = p0 :: p1 :: p2 :: tail →
    owner ∈ «universe» N cap z0 ((N : ℝ)^z) ∧
    label N tau owner = label N tau d ∧
    retainEven P a b seed N owner.primeFactorsList = true ∧
    retainEven P a b seed N [p2,p1,p0] = true := by
  dsimp only
  intro hactive hshape
  let P := compactPlan S (originalLowerSourceTable S m e seedBuffer) seedBuffer
  let a := (S.epsilon : ℝ)
  let b := (startCutoff S.start : ℝ)
  let seed := baselineCap seedBuffer
  let policy := retainEven P a b seed N
  let owner := retainedCellOwner policy N cap z0 ((N : ℝ)^z) tau (label N tau d)
  have hw := label_mem_of_nonzero_rounded_product policy N cap z0
    ((N : ℝ)^z) tau L hs hd hactive
  obtain ⟨hu,hl,hr⟩ := retainedCellOwner_native_trace P a b seed z0 z tau cap hN hmargin hw
  have howner : owner.primeFactorsList = tail.reverse ++ [p2,p1,p0] := by
    have h := congrArg List.reverse hshape
    simpa [List.reverse_cons, List.append_assoc] using h
  have hpref : retainEven P a b seed N [p2,p1,p0] = true := by
    have h := hr
    change retainEven P a b seed N owner.primeFactorsList = true at h
    rw [howner] at h
    exact retainEven_of_newer P a b seed N tail.reverse [p2,p1,p0] h
  exact ⟨hu,hl,hr,hpref⟩


/-- The real nonzero rounded product is linked all the way to its
owner's third chronological prefix. The displayed three alternatives
apply to that owner, not an independently chosen prime tuple.
Restored-only owners and noncompact slots are outside this statement. -/
theorem f075_active_compact_owner_W_cover_or_wall (S : CompactStart)
    (m N cap : ℕ) (e : ℚ) (seedBuffer z0 z tau L : ℝ)
    (hN : 1 < (N : ℝ)) (hmargin : 2*z < baselineCap seedBuffer)
    (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m <
      (e : ℝ) / 10)
    (s d p0 p1 p2 : ℕ) (tail : List ℕ)
    (hs : s ∈ actualSmallRosserSupport N cap z0)
    (hd : d ∈ «universe» N cap z0 ((N : ℝ)^z))
    (h0 : coordinate N p0 ∈ Set.Ico (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (h1 : coordinate N p1 ∈ Set.Ico (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (h2 : coordinate N p2 ∈ Set.Ico (S.epsilon : ℝ) (startCutoff S.start : ℝ)) :
    let P := compactPlan S (originalLowerSourceTable S m e seedBuffer) seedBuffer
    let a := (S.epsilon : ℝ)
    let b := (startCutoff S.start : ℝ)
    let seed := baselineCap seedBuffer
    let policy := retainEven P a b seed N
    let owner := retainedCellOwner policy N cap z0 ((N : ℝ)^z) tau (label N tau d)
    let code := nativeThirdCode S m N p0 p1 p2
    let C := (integerTrace P a b seed N [p2,p1,p0]).cap
    let width := logPrimeMeshStep a b m
    rho policy N cap z0 ((N : ℝ)^z) tau L (s*d) ≠ 0 →
    owner.primeFactorsList.reverse = p0 :: p1 :: p2 :: tail →
    auxiliary S code e = physical S code e + e →
    owner ∈ «universe» N cap z0 ((N : ℝ)^z) ∧
    label N tau owner = label N tau d ∧
    retainEven P a b seed N owner.primeFactorsList = true ∧
    ((physical S code e : ℝ) ≤ C ∨
      VariableEnvelope.B (coordinate N p2) - seed ≤ 2 * (e : ℝ) + 3 / 8 * width ∨
      (0 < seed - (coordinate N p0 + 3 * coordinate N p1) ∧
        seed - (coordinate N p0 + 3 * coordinate N p1) ≤ 4 * width)) := by
  dsimp only
  intro hactive hshape hW
  obtain ⟨hu,hl,hr,hpref⟩ :=
    f075_active_compact_owner_third_retained S m N cap e seedBuffer z0 z tau L
      hN hmargin s d p0 p1 p2 tail hs hd hactive hshape
  exact ⟨hu,hl,hr,
    f075_native_retained_W_cover_or_wall S m N e seedBuffer p0 p1 p2
      he hmesh h0 h1 h2 hpref hW⟩


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_actual_native_third_trace_cap
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_native_third_compact_slots
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_native_retained_W_cover_or_wall
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_active_compact_owner_third_retained

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_active_compact_owner_W_cover_or_wall
