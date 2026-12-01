import ImbalancedChen.P2OriginalLowerWNativeBinding
import ImbalancedChen.P2OriginalLowerWInheritedSupport

/-!
The literal rank-three W scalar row is attached to an original retained
rounded-cell owner. Its first three coordinates occupy their native box.
When the next two actual lookup decisions inherit, the owner retains the
same physical W cap throughout its original descending prime word.
-/

namespace ImbalancedChen.P2OriginalLowerWOwnerCandidate

noncomputable section

open scoped Classical
open P2PhysicalIncomingPrefixCells (CapPlan CapChoice exponentCell exponentCode_membership incomingCode physicalCode)
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff boxOfCode inBox_of_exponentCodes
  compactPlan baselineCap historicalGate)
open P2OriginalLowerSelectedCapConstructor (BranchTable prefixCode)
open P2OriginalLowerWholeBoxBranchSelect (SelectedBranchData SourceForm bufferedCap)
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerCompactTraceBinding (codeAt)
open P2OriginalLowerWNativeBinding (nativeThirdCode native_third_W_cap_from_row)
open P2OriginalLowerWInheritedSupport (rankthree_final_cap_eq_cut retained_same_cap_W_dwell)
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2OriginalLowerRoundedCellOwnership (retainedLabels retainedCellOwner retainedCellOwner_native_trace
  third_owner_code_reads_prefix)
open P2LowerFiniteCellRounding (label «universe»)

/-- Complete the actual third prefix by the same top-endpoint padding as
the native incoming code. -/
def nativeThirdPoint (S : CompactStart) (N : ℕ) (p : Fin 3 → ℕ) (i : Fin 5) : ℝ :=
  if h : i.val < 3 then coordinate N (p ⟨i.val, h⟩) else (startCutoff S.start : ℝ)

/-- Every genuinely compact third prefix lies in its exact native box,
including the two padded coordinates of that same code. -/
theorem nativeThirdPoint_in_box (S : CompactStart) (mesh N : ℕ) (p : Fin 3 → ℕ)
    (hp : ∀ i, coordinate N (p i) ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ)) :
    inBox (boxOfCode S (nativeThirdCode S mesh N (p 0) (p 1) (p 2))) (nativeThirdPoint S N p) := by
  apply inBox_of_exponentCodes
  intro i
  fin_cases i
  · simpa [nativeThirdCode, nativeThirdPoint, codeAt, incomingCode, physicalCode, prefixCode,
      marked, physicalWord] using exponentCode_membership (m := mesh) (hp 0)
  · simpa [nativeThirdCode, nativeThirdPoint, codeAt, incomingCode, physicalCode, prefixCode,
      marked, physicalWord] using exponentCode_membership (m := mesh) (hp 1)
  · simpa [nativeThirdCode, nativeThirdPoint, codeAt, incomingCode, physicalCode, prefixCode,
      marked, physicalWord] using exponentCode_membership (m := mesh) (hp 2)
  · simp [nativeThirdCode, nativeThirdPoint, prefixCode, exponentCell]
  · simp [nativeThirdCode, nativeThirdPoint, prefixCode, exponentCell]

/-- The actual rank-three key of a whole retained owner is the key of its
first three original, descending prime occurrences. -/
theorem owner_actual_third_code (S : CompactStart) (mesh N owner : ℕ)
    (p : Fin 3 → ℕ) (tail : List ℕ)
    (hshape : owner.primeFactorsList.reverse = p 0 :: p 1 :: p 2 :: tail) :
    prefixCode 3 (codeAt S mesh 3 (physicalWord N owner.primeFactorsList)) =
      nativeThirdCode S mesh N (p 0) (p 1) (p 2) := by
  rw [third_owner_code_reads_prefix]
  simp [nativeThirdCode, physicalWord, hshape]

/-- Actual inherit decisions on the first two available continuations of
a third prefix preserve its cap for the entire native chronological run. -/
theorem rankthree_cap_of_native_inherit {depth mesh : ℕ} (P : CapPlan depth mesh)
    (a b : ℝ) (H : Trace) (h3 : H.word.length = 3) (xs : List ℝ)
    (hnext : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → i ≤ xs.length →
      planChoice P a b (H.word ++ xs.take i) = CapChoice.inherit 2) :
    (run P a b H xs).cap = H.cap := by
  rw [rankthree_final_cap_eq_cut P a b H h3 xs]
  cases xs with
  | nil => rfl
  | cons x xs =>
      have hfirst : planChoice P a b (H.word ++ [x]) = CapChoice.inherit 2 :=
        hnext 1 (by omega) (by omega) (by simp)
      have hc₄ : (step P a b H x).cap = H.cap := by
        simp only [step, hfirst, CapChoice.freeze]
      cases xs with
      | nil => exact hc₄
      | cons y ys =>
          have hsecond : planChoice P a b (H.word ++ [x, y]) = CapChoice.inherit 2 :=
            hnext 2 (by omega) (by omega) (by simp)
          have hword : (step P a b H x).word ++ [y] = H.word ++ [x, y] := by
            simp [step, List.append_assoc]
          change (planChoice P a b ((step P a b H x).word ++ [y])).freeze
            (step P a b H x).cap = H.cap
          rw [hword, hsecond, CapChoice.freeze, hc₄]

/-- A literal stored W row and the actual later inherit decisions supply
the native retained-owner premises of the verified same-cell W packet.
The original root support, branch table, rounded labels and chronological
history are all read from the existing compiler. -/
theorem retained_owner_W_native_candidate (S : CompactStart) {mesh N : ℕ}
    (table : BranchTable mesh) (seedBuffer z0 z tau : ℝ) (cap : ℕ)
    (hN : 1 < (N : ℝ)) (hmargin : 2 * z < baselineCap seedBuffer)
    (e : ℚ) (he : 0 < e) (heSmall : (e : ℝ) ≤ 1 / 64)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (row : SelectedBranchData) (hrow : row.form = SourceForm.wSlot 2)
    (p : Fin 3 → ℕ) (tail : List ℕ)
    (hpcompact : ∀ i, coordinate N (p i) ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (word : List ℤ) :
    let P := compactPlan S table seedBuffer
    let a := (S.epsilon : ℝ)
    let b := (startCutoff S.start : ℝ)
    let seed := baselineCap seedBuffer
    let policy := retainEven P a b seed N
    let owner := retainedCellOwner policy N cap z0 ((N : ℝ) ^ z) tau word
    let head := [p 2, p 1, p 0]
    let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
    word ∈ retainedLabels policy N cap z0 ((N : ℝ) ^ z) tau →
      owner.primeFactorsList.reverse = p 0 :: p 1 :: p 2 :: tail →
      auxiliary S code e = physical S code e + e →
      seed < (physical S code e : ℝ) → historicalGate S 3 seed code →
      table.row 3 code = some (bufferedCap S code (2 * e) row, row.argument) →
      (∀ i : ℕ, 1 ≤ i → i ≤ 2 → i ≤ tail.length →
        planChoice P a b (physicalWord N head ++ (tail.map (coordinate N)).take i) = CapChoice.inherit 2) →
      owner ∈ «universe» N cap z0 ((N : ℝ) ^ z) ∧ label N tau owner = word ∧
      policy owner.primeFactorsList = true ∧
      prefixCode 3 (codeAt S mesh 3 (physicalWord N owner.primeFactorsList)) = code ∧
      inBox (boxOfCode S code) (nativeThirdPoint S N p) ∧
      (integerTrace P a b seed N head).cap = (physical S code e : ℝ) ∧
      (integerTrace P a b seed N owner.primeFactorsList).cap = (physical S code e : ℝ) ∧
      actualDwellSupport ((N : ℝ) ^ (physical S code e : ℝ)) owner.primeFactorsList.reverse := by
  dsimp only
  intro hw hshape hW hparent hhist hstored hnext
  let P := compactPlan S table seedBuffer
  let a := (S.epsilon : ℝ)
  let b := (startCutoff S.start : ℝ)
  let seed := baselineCap seedBuffer
  let policy := retainEven P a b seed N
  let owner := retainedCellOwner policy N cap z0 ((N : ℝ) ^ z) tau word
  let head := [p 2, p 1, p 0]
  let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
  let H := integerTrace P a b seed N head
  let t := nativeThirdPoint S N p
  obtain ⟨hu, hlabel, hret⟩ := retainedCellOwner_native_trace P a b seed z0 z tau cap hN hmargin hw
  have hcode : prefixCode 3 (codeAt S mesh 3 (physicalWord N owner.primeFactorsList)) = code :=
    owner_actual_third_code S mesh N owner p tail hshape
  have ht : inBox (boxOfCode S code) t := nativeThirdPoint_in_box S mesh N p hpcompact
  have hcap : H.cap = (physical S code e : ℝ) :=
    native_third_W_cap_from_row S table seedBuffer (p 0) (p 1) (p 2) e he hmesh row hrow
      hW hparent hhist hstored
  have h3 : H.word.length = 3 := by simp [H, head, physicalWord]
  have hphysicalWord : physicalWord N owner.primeFactorsList =
      physicalWord N head ++ tail.map (coordinate N) := by
    calc
      _ = (p 0 :: p 1 :: p 2 :: tail).map (coordinate N) := congrArg (List.map (coordinate N)) hshape
      _ = _ := rfl
  have hwhole : integerTrace P a b seed N owner.primeFactorsList = run P a b H (tail.map (coordinate N)) := by
    unfold integerTrace
    rw [hphysicalWord, run_append]
    rfl
  have hstay : (integerTrace P a b seed N owner.primeFactorsList).cap = (physical S code e : ℝ) := by
    rw [hwhole, ← hcap]
    apply rankthree_cap_of_native_inherit P a b H h3
    intro i h1 h2 hi
    rw [List.length_map] at hi
    simpa only [H, integerTrace_word] using hnext i h1 h2 hi
  have hprime : ∀ r ∈ owner.primeFactorsList.reverse, r.Prime :=
    fun r hr => Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hr)
  have hp : ∀ i, (p i).Prime := by
    intro i
    apply hprime
    rw [hshape]
    fin_cases i <;> simp
  have htail : ∀ r ∈ tail, r.Prime := by
    intro r hr
    apply hprime
    rw [hshape]
    simp [hr]
  have hsort : tail.Pairwise (· ≥ ·) := by
    have hs : owner.primeFactorsList.reverse.Pairwise (· ≥ ·) := (Nat.primeFactorsList_sorted owner).reverse.pairwise
    rw [hshape] at hs
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).2
  have hrev : ([p 0, p 1, p 2] ++ tail).reverse = owner.primeFactorsList := by
    have hh : owner.primeFactorsList.reverse = [p 0, p 1, p 2] ++ tail := hshape
    rw [← hh, List.reverse_reverse]
  have hdwell : actualDwellSupport ((N : ℝ) ^ (physical S code e : ℝ)) owner.primeFactorsList.reverse := by
    rw [hshape]
    exact retained_same_cap_W_dwell S table seedBuffer hN code e he heSmall hmesh hW p hp t ht
      (by simp [t, nativeThirdPoint]) (by simp [t, nativeThirdPoint]) (by simp [t, nativeThirdPoint])
      tail htail hsort hcap (by simpa only [hrev] using hstay) (by simpa only [hrev] using hret)
  exact ⟨hu, hlabel, hret, hcode, ht, hcap, hstay, hdwell⟩

end

end ImbalancedChen.P2OriginalLowerWOwnerCandidate
