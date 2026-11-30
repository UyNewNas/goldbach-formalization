import ImbalancedChen.P2OriginalLowerWholeBoxBranchSelect
import ImbalancedChen.P2OriginalLowerCompactTraceBinding

/-!
Verified local tent-selector envelope; see the mainline C ledger.
F072: bound the literal rank-three compact selector by the original
restoration-box envelope. This verifies the existing tent selector,
without asserting a complete original selected bank. The existing
whole-box selector excludes W branches; its use here does not prove
the full original selected bank or its density.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open P2OriginalLowerAffineTieSelector P2OriginalLowerBufferedAffineBoxes
open P2OriginalLowerSelectedCapConstructor (Code prefixCode)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff)
open P2OriginalLowerWholeBoxBranchSelect (CandidateBank SelectedBranchData SourceForm)


/-- The middle lower tent plane is redundant, including at the peak. -/
theorem lowerTent_eq_two (b : ℝ) :
    min ((1+b)/2) (min ((32-34*b)/39) (57/64-3*b/2)) =
      min ((1+b)/2) (57/64-3*b/2) := by
  by_cases hb : b ≤ 25/128
  · have h1 : (1+b)/2 ≤ (32-34*b)/39 := by linarith
    have h2 : (1+b)/2 ≤ 57/64-3*b/2 := by linarith
    rw [min_eq_left (le_min h1 h2), min_eq_left h2]
  · have h1 : 57/64-3*b/2 ≤ (32-34*b)/39 := by linarith
    have h2 : 57/64-3*b/2 ≤ (1+b)/2 := by linarith
    rw [min_eq_right h1, min_eq_right h2]

/-- Source interval maximum, in closed form; the cap is the exact
tent peak, not an independently rounded upper estimate. -/
def tentUpper (lo hi : ℝ) : ℝ :=
  min (153/256) (min ((1+hi)/2) (57/64-3*lo/2))

theorem tent_le_upper (lo hi b : ℝ) (hlo : lo≤b) (hhi : b≤hi) :
    min ((1+b)/2) (57/64-3*b/2) ≤ tentUpper lo hi := by
  unfold tentUpper
  apply le_min
  · by_cases hb : b ≤ 25/128
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  · apply le_min
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

/-- All seven nonempty third-prefix masks, plus the harmless empty
mask whose value 1/2 is already dominated by the inherited root. -/
def thirdMasks : Finset (Finset (Fin 5)) :=
  (Finset.univ.filter (fun i : Fin 5 => i.val<3)).powerset

private theorem thirdMasks_nonempty : thirdMasks.Nonempty :=
  ⟨∅, by simp [thirdMasks]⟩

def thirdBoxUpper (lo hi : Fin 5 → ℝ) : ℝ :=
  max (249/448) (max (153/256-3*lo 2/8)
    (thirdMasks.sup' thirdMasks_nonempty (fun I =>
      tentUpper (∑ i ∈ I,lo i) (∑ i ∈ I,hi i))))

theorem third_tent_le_boxUpper (lo hi x : Fin 5 → ℝ) (I : Finset (Fin 5))
    (hI : ∀ i∈I, i.val<3)
    (hx : ∀ i : Fin 5, i.val<3 → lo i≤x i ∧ x i≤hi i) :
    min ((1+∑ i ∈ I,x i)/2) (57/64-3*(∑ i ∈ I,x i)/2) ≤
      thirdBoxUpper lo hi := by
  have hm : I∈thirdMasks := by
    unfold thirdMasks
    apply Finset.mem_powerset.mpr
    intro i hi
    simp [hI i hi]
  have hl : (∑ i ∈ I,lo i) ≤ ∑ i ∈ I,x i :=
    Finset.sum_le_sum (fun i hi => (hx i (hI i hi)).1)
  have hu : (∑ i ∈ I,x i) ≤ ∑ i ∈ I,hi i :=
    Finset.sum_le_sum (fun i hi => (hx i (hI i hi)).2)
  exact (tent_le_upper _ _ _ hl hu).trans
    ((Finset.le_sup' (fun J : Finset (Fin 5) =>
      tentUpper (∑ i ∈ J,lo i) (∑ i ∈ J,hi i)) hm).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

/-- Every W_j upper plane is dominated by the same source U3 whenever
the third-coordinate lower endpoint is below that selected coordinate.
This does not supply the separate W_j factorization license. -/
theorem third_W_le_boxUpper (lo hi : Fin 5 → ℝ) (t : ℝ)
    (ht : lo 2≤t) : 153/256-3*t/8 ≤ thirdBoxUpper lo hi :=
  (show 153/256-3*t/8 ≤ 153/256-3*lo 2/8 by linarith).trans
    ((le_max_left _ _).trans (le_max_right _ _))

private theorem affine_mask_sum (I : Finset (Fin 5)) (x : Fin 5 → ℝ) (q : ℚ) :
    (∑ i : Fin 5, ((if i ∈ I then q else 0 : ℚ) : ℝ) * x i) =
      (q:ℝ) * ∑ i ∈ I, x i := by
  classical
  calc
    _ = ∑ i : Fin 5, if i ∈ I then (q:ℝ)*x i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ I <;> simp [hi]
    _ = ∑ i ∈ I, (q:ℝ)*x i := by
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun i : Fin 5 => i ∈ I) = I := by ext i; simp
      rw [he]
    _ = _ := (Finset.mul_sum ..).symm

private theorem left_eval (I : Finset (Fin 5)) (x : Fin 5 → ℝ) :
    (SourceForm.affine (.tentLeft I)).eval x = (1+∑ i ∈ I,x i)/2 := by
  change ((1/2:ℚ):ℝ) + (∑ i : Fin 5, ((if i ∈ I then 1/2 else 0 : ℚ):ℝ) * x i) = _
  rw [affine_mask_sum]
  push_cast
  ring

private theorem right_eval (I : Finset (Fin 5)) (x : Fin 5 → ℝ) :
    (SourceForm.affine (.tentRight I)).eval x = 57/64-3*(∑ i ∈ I,x i)/2 := by
  change ((57/64:ℚ):ℝ) + (∑ i : Fin 5, ((if i ∈ I then -(3/2) else 0 : ℚ):ℝ) * x i) = _
  rw [affine_mask_sum]
  push_cast
  ring

private theorem selected_third_le (br : SelectedBranchData) (lo hi x : Fin 5 → ℝ)
    (hf : P2OriginalLowerWholeBoxBranchSelect.formRankEligible 3 br.form)
    (hs : ∀ other, br.form.otherTent = some other → br.cap.eval x ≤ other.eval x)
    (hx : ∀ i : Fin 5, i.val<3 → lo i≤x i ∧ x i≤hi i) :
    br.cap.eval x ≤ thirdBoxUpper lo hi := by
  cases he : br.form with
  | tentLeft I =>
      have hI : ∀ i∈I, i.val<3 := by
        have hh := hf
        rw [he] at hh
        exact hh.2
      have hside := hs (SourceForm.affine (.tentRight I))
        (by simp [SourceForm.otherTent,he])
      rw [SelectedBranchData.cap,he,left_eval,right_eval] at hside
      rw [SelectedBranchData.cap,he,left_eval]
      exact (le_min le_rfl hside).trans (third_tent_le_boxUpper lo hi x I hI hx)
  | tentRight I =>
      have hI : ∀ i∈I, i.val<3 := by
        have hh := hf
        rw [he] at hh
        exact hh.2
      have hside := hs (SourceForm.affine (.tentLeft I))
        (by simp [SourceForm.otherTent,he])
      rw [SelectedBranchData.cap,he,right_eval,left_eval] at hside
      rw [SelectedBranchData.cap,he,right_eval]
      exact (le_min hside le_rfl).trans (third_tent_le_boxUpper lo hi x I hI hx)
  | wSlot j =>
      simp [P2OriginalLowerWholeBoxBranchSelect.formRankEligible,he] at hf

/-- The actual checked cap produced by the existing selected whole-box
table is bounded by U3. Both inheritance and a rejected fresh choice
use the true buffered root; a fresh accepted row uses its selected
affine infimum minus the positive buffer and the original side check.
No arbitrary scalar BranchTable is assumed to satisfy this bound. -/
theorem boxed_cap3_le {m : ℕ} (S : CompactStart) (bank : CandidateBank m)
    (buffer : ℚ) (rho : ℝ) (hb : 0<buffer) (hrho : 0≤rho)
    (code : Code m) (lo hi x : Fin 5 → ℝ)
    (hbox : inBox (P2OriginalLowerCompactStartCapConstructor.boxOfCode S (prefixCode 3 code)) x)
    (hx : ∀ i : Fin 5, i.val<3 → lo i≤x i ∧ x i≤hi i) :
    P2OriginalLowerCompactStartCapConstructor.cap3 S
      (P2OriginalLowerCompactStartCapConstructor.boxedTable S
        (P2OriginalLowerWholeBoxBranchSelect.select S bank buffer) buffer) rho code ≤
      thirdBoxUpper lo hi := by
  let T := P2OriginalLowerCompactStartCapConstructor.boxedTable S
    (P2OriginalLowerWholeBoxBranchSelect.select S bank buffer) buffer
  have hp : prefixCode 3 (prefixCode 3 code) = prefixCode 3 code := by
    funext i
    by_cases hi : i.val<3 <;> simp [prefixCode,hi]
  have hseed : P2OriginalLowerCompactStartCapConstructor.baselineCap rho ≤
      thirdBoxUpper lo hi :=
    (show P2OriginalLowerCompactStartCapConstructor.baselineCap rho ≤ 249/448 by
      unfold P2OriginalLowerCompactStartCapConstructor.baselineCap; linarith).trans
      (le_max_left _ _)
  have hrow : T.row 3 (prefixCode 3 code) =
      (P2OriginalLowerWholeBoxBranchSelect.select S bank buffer 3 (prefixCode 3 code)).map
        (fun data => (wholeBoxInfimum data.1 data.2.1
          (P2OriginalLowerCompactStartCapConstructor.boxOfCode S (prefixCode 3 code)) - buffer,
          data.2.2)) := by
    simp [T,P2OriginalLowerCompactStartCapConstructor.boxedTable,hp]
  change P2OriginalLowerCompactStartCapConstructor.checkedCap S T 3
    (P2OriginalLowerCompactStartCapConstructor.baselineCap rho) code ≤ _
  unfold P2OriginalLowerCompactStartCapConstructor.checkedCap
    P2OriginalLowerCompactStartCapConstructor.checkedChoice
  simp only [show (3:Fin 6).val=3 from rfl]
  rw [hrow]
  cases hsel : P2OriginalLowerWholeBoxBranchSelect.select S bank buffer 3
    (prefixCode 3 code) with
  | none => simpa [hsel,CapChoice.freeze] using hseed
  | some data =>
      obtain ⟨br,_,hsupp,rfl⟩ :=
        P2OriginalLowerWholeBoxBranchSelect.select_some_source S bank buffer 3
          (prefixCode 3 code) data hsel
      have hsupp' : P2OriginalLowerWholeBoxBranchSelect.supportCheck S 3
          (prefixCode 3 code) buffer br := by
        simpa only [show (3:Fin 6).val=3 from rfl,hp] using hsupp
      have hside := P2OriginalLowerWholeBoxBranchSelect.sideCheck_sound br
        (P2OriginalLowerCompactStartCapConstructor.boxOfCode S (prefixCode 3 code))
        x hsupp'.2.1 hbox
      have hbr := selected_third_le br lo hi x hsupp'.1 hside hx
      have hcap := buffered_infimum_below_affine br.cap.constant br.cap.slope
        (P2OriginalLowerCompactStartCapConstructor.boxOfCode S (prefixCode 3 code))
        buffer hb x hbox
      have hcap' : ((wholeBoxInfimum br.cap.constant br.cap.slope
          (P2OriginalLowerCompactStartCapConstructor.boxOfCode S (prefixCode 3 code)) -
          buffer : ℚ) : ℝ) ≤ thirdBoxUpper lo hi :=
        hcap.le.trans hbr
      simp only [Option.map_some,SelectedBranchData.asBranchData]
      split_ifs
      · simpa only [CapChoice.freeze] using hcap'
      · simpa only [CapChoice.freeze] using hseed

/-- Actual rank-three trace of the existing boxed plan, with the genuine
log coordinates and the two fixed padded entries. This discharges the
old cap comparison needed by rawFullStart_restored_slab_eq once the
source restoration slab supplies its clipped A>U3 inequality.
The original candidate-bank instantiation remains separate. -/
theorem actual_boxed_third_trace_le {m : ℕ} (S : CompactStart) (bank : CandidateBank m)
    (buffer : ℚ) (rho : ℝ) (hb : 0<buffer) (hrho : 0≤rho)
    (N p1 p2 p3 : ℕ) (lo hi : Fin 5 → ℝ)
    (hcoords : ∀ p ∈ [p1,p2,p3],
      coordinate N p ∈ Set.Icc (S.epsilon:ℝ) (startCutoff S.start:ℝ))
    (hx : ∀ i : Fin 5, i.val<3 →
      lo i ≤ (![coordinate N p1,coordinate N p2,coordinate N p3,
        (startCutoff S.start:ℝ),(startCutoff S.start:ℝ)] : Fin 5 → ℝ) i ∧
      (![coordinate N p1,coordinate N p2,coordinate N p3,
        (startCutoff S.start:ℝ),(startCutoff S.start:ℝ)] : Fin 5 → ℝ) i ≤ hi i) :
    (integerTrace (P2OriginalLowerCompactStartCapConstructor.boxedPlan S
        (P2OriginalLowerWholeBoxBranchSelect.select S bank buffer) buffer rho)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ)
      (P2OriginalLowerCompactStartCapConstructor.baselineCap rho) N [p3,p2,p1]).cap ≤
      thirdBoxUpper lo hi := by
  let T := P2OriginalLowerCompactStartCapConstructor.boxedTable S
    (P2OriginalLowerWholeBoxBranchSelect.select S bank buffer) buffer
  let P := P2OriginalLowerCompactStartCapConstructor.compactPlan S T rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed := P2OriginalLowerCompactStartCapConstructor.baselineCap rho
  let H := integerTrace P a b seed N [p2,p1]
  let x : Fin 5 → ℝ := ![coordinate N p1,coordinate N p2,coordinate N p3,b,b]
  let code := P2OriginalLowerCompactTraceBinding.codeAt S m 3
    [coordinate N p1,coordinate N p2,coordinate N p3]
  have hlen : H.word.length=2 := by simp [H,physicalWord]
  have hcap : H.cap=seed := by
    simp [H,integerTrace,physicalWord,run,step,root,planChoice,CapChoice.freeze]
  have hw : H.word++[coordinate N p3] =
      [coordinate N p1,coordinate N p2,coordinate N p3] := by simp [H,physicalWord]
  have hab : a≤b := by
    have hh : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by
      exact_mod_cast S.epsilon_lt_start
    exact hh.le
  have hmem : ∀ i : Fin 5, x i∈Set.Icc a b := by
    intro i
    fin_cases i
    · exact hcoords p1 (by simp)
    · exact hcoords p2 (by simp)
    · exact hcoords p3 (by simp)
    · exact ⟨hab,le_rfl⟩
    · exact ⟨hab,le_rfl⟩
  have hcode : ∀ i : Fin 5, (prefixCode 3 code i).1=exponentCode a b m (x i) := by
    intro i
    fin_cases i <;>
      simp [code,P2OriginalLowerCompactTraceBinding.codeAt,incomingCode,
        physicalCode,marked,prefixCode,x,a,b,exponentCode]
  have hbox : inBox (P2OriginalLowerCompactStartCapConstructor.boxOfCode S
      (prefixCode 3 code)) x := by
    apply P2OriginalLowerCompactStartCapConstructor.inBox_of_exponentCodes
    intro i
    rw [hcode i]
    exact exponentCode_membership (hmem i)
  change (integerTrace P a b seed N (p3::[p2,p1])).cap ≤ _
  rw [integerTrace_cons]
  change (step P a b H (coordinate N p3)).cap ≤ _
  rw [P2OriginalLowerCompactTraceBinding.compact_step_three_cap S T rho
    (coordinate N p3) H hlen hcap,hw]
  exact boxed_cap3_le S bank buffer rho hb hrho code lo hi x hbox hx

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
