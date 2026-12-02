import ImbalancedChen.P5OriginalLowerGainCertificateRestriction

/-! F089: actual source-table tent endpoints on a positive compact mesh.
The W row has a separate branch formula and is intentionally excluded
from the tent enclosure. The selector comparison below keeps the actual
checked parent and requires membership in the literal candidate set. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerSelectedCapConstructor (Code BranchTable prefixCode)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2PhysicalIncomingPrefixCells (CapChoice)

def lowerSourceTentAt (k : ℕ) (x : Fin 5 → ℝ) : ℝ :=
  let s := ∑ i ∈ lowerSourceMask k,x i
  min ((1+s)/2) (min ((32-34*s)/39) (57/64-3*s/2))

private theorem lowerSourceBox_width (S : CompactStart) (m : ℕ)
    (code : Code m) (i : Fin 5) :
    ((boxOfCode S code).hi i:ℝ) - ((boxOfCode S code).lo i:ℝ) ≤
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m := by
  change (qCellHi S m (code i).1:ℝ) - (qCellLo S m (code i).1:ℝ) ≤ _
  rw [qCellHi_cast,qCellLo_cast]
  cases hc : (code i).1 with
  | none =>
      simp only [cellUpper,cellLower,sub_self]
      exact (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) m).le
  | some j =>
      simp only [cellUpper,cellLower]
      rw [logPrimeMeshPoint_succ]
      linarith

/-- For the literal non-W subproduct masks the loss between the
pointwise tent and the actual checked buffered endpoint is at most
2e plus 3/2 times the number of selected slots times the mesh width. -/
theorem lowerSourceCap_tent_enclosure
    (S : CompactStart) (m : ℕ) (code : Code m) (e : ℚ) (k : ℕ)
    (hk : k ≠ 32) (x : Fin 5 → ℝ) (hx : inBox (boxOfCode S code) x) :
    lowerSourceTentAt k x -
        (3/2:ℝ)*(lowerSourceMask k).card*
          logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m - 2*(e:ℝ) ≤
      (lowerSourceCap S code e k:ℝ) ∧
      (lowerSourceCap S code e k:ℝ) ≤ lowerSourceTentAt k x-2*(e:ℝ) := by
  let I := lowerSourceMask k
  let s : ℝ := ∑ i ∈ I,x i
  let L : ℝ := ∑ i ∈ I,((boxOfCode S code).lo i:ℝ)
  let H : ℝ := ∑ i ∈ I,((boxOfCode S code).hi i:ℝ)
  let d : ℝ := logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
  let D : ℝ := (I.card:ℝ)*d
  have hd : 0 ≤ d :=
    (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) m).le
  have hD : 0 ≤ D := mul_nonneg (by positivity) hd
  have hL : L ≤ s := Finset.sum_le_sum (fun i _ => (hx i).1)
  have hH : s ≤ H := Finset.sum_le_sum (fun i _ => (hx i).2)
  have hwidth : H-L ≤ D := by
    dsimp only [H,L,D]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ I,d := Finset.sum_le_sum (fun i _ => lowerSourceBox_width S m code i)
      _ = _ := by simp
  have hc : (lowerSourceCap S code e k:ℝ) =
      min ((1+L)/2) (min ((32-34*H)/39) (57/64-3*H/2)) - 2*(e:ℝ) := by
    unfold lowerSourceCap
    rw [if_neg hk]
    push_cast
    rfl
  let q := min ((1+s)/2) (min ((32-34*s)/39) (57/64-3*s/2))
  have hq1 : q ≤ (1+s)/2 := min_le_left _ _
  have hq2 : q ≤ (32-34*s)/39 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hq3 : q ≤ 57/64-3*s/2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlow : q-(3/2:ℝ)*D ≤ min ((1+L)/2)
      (min ((32-34*H)/39) (57/64-3*H/2)) := by
    apply le_min
    · linarith only [hq1,hL,hH,hwidth,hD]
    apply le_min
    · linarith only [hq2,hL,hH,hwidth,hD]
    · linarith only [hq3,hL,hH,hwidth,hD]
  have hup : min ((1+L)/2) (min ((32-34*H)/39) (57/64-3*H/2)) ≤ q := by
    apply le_min
    · have h := min_le_left ((1+L)/2) (min ((32-34*H)/39) (57/64-3*H/2))
      linarith only [h,hL]
    apply le_min
    · have h := (min_le_right ((1+L)/2)
        (min ((32-34*H)/39) (57/64-3*H/2))).trans (min_le_left _ _)
      linarith only [h,hH]
    · have h := (min_le_right ((1+L)/2)
        (min ((32-34*H)/39) (57/64-3*H/2))).trans (min_le_right _ _)
      linarith only [h,hH]
  rw [hc]
  change q-(3/2:ℝ)*(I.card:ℝ)*d-2*(e:ℝ) ≤ _ ∧ _ ≤ q-2*(e:ℝ)
  constructor
  · have hD' : (3/2:ℝ)*D = (3/2:ℝ)*(I.card:ℝ)*d := by dsimp [D]; ring
    rw [← hD']
    exact sub_le_sub_right hlow _
  · exact sub_le_sub_right hup _

/-- The checked choice really realizes the maximum of the original
admitted source candidates. This is used at the three literal ranks,
with their actual frozen parents rather than an independent scalar. -/
private theorem lowerSource_checkedCap_ge_candidate
    (S : CompactStart) {m : ℕ} (T : BranchTable m) (rank : Fin 6)
    (parent : ℝ) (code : Code m) (e : ℚ) (k : ℕ)
    (hrow : T.row rank (prefixCode rank.val code) =
      lowerSourceRow S rank (prefixCode rank.val code) e parent)
    (hk : k ∈ lowerSourceCandidates S rank (prefixCode rank.val code) e parent) :
    (lowerSourceCap S (prefixCode rank.val code) e k:ℝ) ≤
      checkedCap S T rank parent code := by
  let c := prefixCode rank.val code
  obtain ⟨j,hj⟩ := lowerSourceIndex_exists S rank c e parent ⟨k,hk⟩
  obtain ⟨hm,hbest⟩ := lowerSourceIndex_some S rank c e parent j hj
  have hg := (Finset.mem_filter.mp hm).2.2.1
  have he : checkedCap S T rank parent code =
      (lowerSourceCap S c e j:ℝ) := by
    unfold checkedCap checkedChoice
    rw [hrow]
    change (match lowerSourceRow S rank c e parent with
      | none => CapChoice.inherit 2
      | some (candidate,argument) =>
        if branchGates S rank parent candidate c then
          CapChoice.fresh candidate argument else CapChoice.inherit 2).freeze parent = _
    unfold lowerSourceRow
    rw [hj]
    simp only [Option.map_some,if_pos hg,CapChoice.freeze]
  rw [he]
  exact_mod_cast hbest k hk

theorem lowerSource_cap3_ge_candidate
    (S : CompactStart) {m : ℕ} (e : ℚ) (rho : ℝ) (code : Code m) (k : ℕ)
    (hk : k ∈ lowerSourceCandidates S 3 (prefixCode 3 code) e (baselineCap rho)) :
    (lowerSourceCap S (prefixCode 3 code) e k:ℝ) ≤
      cap3 S (originalLowerSourceTable S m e rho) rho code := by
  exact lowerSource_checkedCap_ge_candidate S _ 3 _ code e k
    (originalLowerSourceTable_third_row S e rho code) hk

theorem lowerSource_cap4_ge_candidate
    (S : CompactStart) {m : ℕ} (e : ℚ) (rho : ℝ) (code : Code m) (k : ℕ)
    (hk : k ∈ lowerSourceCandidates S 4 (prefixCode 4 code) e
      (cap3 S (originalLowerSourceTable S m e rho) rho code)) :
    (lowerSourceCap S (prefixCode 4 code) e k:ℝ) ≤
      cap4 S (originalLowerSourceTable S m e rho) rho code := by
  exact lowerSource_checkedCap_ge_candidate S _ 4 _ code e k
    (originalLowerSourceTable_fourth_row S e rho code) hk

theorem lowerSource_cap5_ge_candidate
    (S : CompactStart) {m : ℕ} (e : ℚ) (rho : ℝ) (code : Code m) (k : ℕ)
    (hk : k ∈ lowerSourceCandidates S 5 (prefixCode 5 code) e
      (cap4 S (originalLowerSourceTable S m e rho) rho code)) :
    (lowerSourceCap S (prefixCode 5 code) e k:ℝ) ≤
      cap5 S (originalLowerSourceTable S m e rho) rho code := by
  exact lowerSource_checkedCap_ge_candidate S _ 5 _ code e k
    (originalLowerSourceTable_fifth_row S e rho code) hk

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

