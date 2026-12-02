import ImbalancedChen.P5OriginalLowerGainRescueApproximation

/-! F089: stable literal tent candidates for all three ordinary ranks.
The proof transports the full and selected square gates simultaneously
on the original compact boxes, and pays the actual incoming history
before choosing the candidate. No numerical integral endpoint is assumed. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerSelectedCapConstructor (Code prefixCode strictSquareGates)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerWholeBoxBranchSelect (ownPrefixSlots ownSlot)
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)

private theorem lowerGainSquare_cap_mono {a b T : ℝ} (h : a ≤ b)
    (xs : List ℝ) (hx : strictSquareGates a T xs) :
    strictSquareGates b T xs := by
  induction xs generalizing T with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨hx.1.trans_le h,ih hx.2⟩

/-- A square row on n slots changes by at most (n+1) times the
mesh displacement, in addition to any displacement of its initial sum. -/
private theorem lowerGainSquare_transport {d : ℝ} (hd : 0 ≤ d)
    {xs ys : List ℝ} (h : List.Forall₂ (fun x y => y ≤ x+d) xs ys)
    (cap T U E : ℝ) (hT : U ≤ T+E)
    (hg : strictSquareGates (cap-E-((xs.length:ℝ)+1)*d) T xs) :
    strictSquareGates cap U ys := by
  induction h generalizing T U E with
  | nil => trivial
  | @cons x y xs ys hxy hrest ih =>
    have hlen : (0:ℝ) ≤ xs.length := by positivity
    have hdlen := mul_nonneg hlen hd
    have hfirst : U+2*y<cap := by
      have hx := hg.1
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hx
      nlinarith only [hx,hT,hxy,hdlen]
    refine ⟨hfirst,ih (T+x) (U+y) (E+d) (by linarith) ?_⟩
    have heq : cap-(E+d)-((xs.length:ℝ)+1)*d =
        cap-E-(((x::xs).length:ℝ)+1)*d := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    rw [heq]
    exact hg.2

private theorem lowerGainWord_sum_transport {d : ℝ}
    {xs ys : List ℝ} (h : List.Forall₂ (fun x y => y ≤ x+d) xs ys) :
    ys.sum ≤ xs.sum+(xs.length:ℝ)*d := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy hrest ih =>
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hxy,ih]

private def lowerGainSlotClose (d : ℝ) (x y : Slot) : Prop :=
  x.selected = y.selected ∧ y.exponent ≤ x.exponent+d

private theorem lowerGainSlots_selected_transport {d : ℝ}
    {xs ys : List Slot} (h : List.Forall₂ (lowerGainSlotClose d) xs ys) :
    List.Forall₂ (fun x y => y ≤ x+d) (selectedWord xs) (selectedWord ys) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons x y xs ys hxy _ ih =>
    have hm := hxy.1
    cases hx : x.selected <;> simp only [hx] at hm
    · simp only [selectedWord,hx,← hm,Bool.false_eq_true,if_false]
      exact ih
    · simp only [selectedWord,hx,← hm]
      exact List.Forall₂.cons hxy.2 ih

private theorem lowerGainSlots_remaining_transport {d : ℝ}
    {xs ys : List Slot} (h : List.Forall₂ (lowerGainSlotClose d) xs ys) :
    List.Forall₂ (fun x y => y ≤ x+d) (remainingWord xs) (remainingWord ys) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons x y xs ys hxy _ ih =>
    have hm := hxy.1
    cases hx : x.selected <;> simp only [hx] at hm
    · simp only [remainingWord,hx,← hm,Bool.false_eq_true,if_false]
      exact List.Forall₂.cons hxy.2 ih
    · simp only [remainingWord,hx,← hm]
      exact ih

private theorem lowerGainSlots_full_transport {d : ℝ}
    {xs ys : List Slot} (h : List.Forall₂ (lowerGainSlotClose d) xs ys) :
    List.Forall₂ (fun x y => y ≤ x+d) (xs.map Slot.exponent) (ys.map Slot.exponent) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih => exact List.Forall₂.cons hxy.2 ih

private theorem lowerGainSlots_partition_length (xs : List Slot) :
    (selectedWord xs).length+(remainingWord xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : x.selected <;>
      simp [selectedWord,remainingWord,hx,List.length_cons] <;> omega

private theorem lowerGainSlots_transport {d cap : ℝ} (hd : 0 ≤ d)
    {xs ys : List Slot} (h : List.Forall₂ (lowerGainSlotClose d) xs ys)
    (hlen : xs.length ≤ 5)
    (hf : strictSquareGates (cap-6*d) 0 (xs.map Slot.exponent))
    (hs : strictSquareGates (cap-6*d) (selectedWord xs).sum (remainingWord xs)) :
    strictSquareGates cap 0 (ys.map Slot.exponent) ∧
    strictSquareGates cap (selectedWord ys).sum (remainingWord ys) := by
  have hlen' : (xs.length:ℝ) ≤ 5 := by exact_mod_cast hlen
  have hfull := lowerGainSlots_full_transport h
  have hsel := lowerGainSlots_selected_transport h
  have hrem := lowerGainSlots_remaining_transport h
  have hsum := lowerGainWord_sum_transport hsel
  have hpart := lowerGainSlots_partition_length xs
  have hpart' : ((selectedWord xs).length:ℝ)+((remainingWord xs).length:ℝ) =
      (xs.length:ℝ) := by exact_mod_cast hpart
  constructor
  · apply lowerGainSquare_transport hd hfull cap 0 0 0 (by norm_num)
    apply lowerGainSquare_cap_mono _ _ hf
    simp only [List.length_map,sub_zero]
    have hmul := mul_nonneg (sub_nonneg.mpr hlen') hd
    nlinarith only [hmul]
  · apply lowerGainSquare_transport hd hrem cap (selectedWord xs).sum
      (selectedWord ys).sum ((selectedWord xs).length*d) hsum
    apply lowerGainSquare_cap_mono _ _ hs
    have hmul := mul_nonneg (sub_nonneg.mpr hlen') hd
    nlinarith only [hpart',hmul, congrArg (fun z : ℝ => z*d) hpart']

private theorem lowerGainUpper_le_point_add_mesh (S : CompactStart) {m : ℕ}
    (code : Code m) (x : Fin 5 → ℝ) (hx : inBox (boxOfCode S code) x)
    (i : Fin 5) :
    cellUpper S m (code i).1 ≤ x i +
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m := by
  have hl := (hx i).1
  change (qCellLo S m (code i).1:ℝ) ≤ x i at hl
  rw [qCellLo_cast] at hl
  have hab : (S.epsilon:ℝ) < (startCutoff S.start:ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  cases hc : (code i).1 with
  | none =>
    rw [hc] at hl
    simp only [cellLower] at hl
    simp only [cellUpper]
    linarith only [hl,(logPrimeMeshStep_pos hab m).le]
  | some j =>
    rw [hc] at hl
    simp only [cellLower] at hl
    simp only [cellUpper]
    rw [logPrimeMeshPoint_succ]
    linarith only [hl]

/-- Pointwise slot vector of exactly the original code, including its
inherited selected bits and the literal source mask. -/
def lowerSourcePointSlot {m : ℕ} (code : Code m) (x : Fin 5 → ℝ)
    (I : Finset (Fin 5)) (i : Fin 5) : Slot :=
  ⟨x i,(code i).2 || decide (i∈I)⟩

def lowerSourcePointSlots {m : ℕ} (rank : Fin 6) (code : Code m)
    (x : Fin 5 → ℝ) (I : Finset (Fin 5)) : List Slot :=
  match rank.val with
  | 3 => [lowerSourcePointSlot code x I 0,lowerSourcePointSlot code x I 1,
      lowerSourcePointSlot code x I 2]
  | 4 => [lowerSourcePointSlot code x I 0,lowerSourcePointSlot code x I 1,
      lowerSourcePointSlot code x I 2,lowerSourcePointSlot code x I 3]
  | 5 => [lowerSourcePointSlot code x I 0,lowerSourcePointSlot code x I 1,
      lowerSourcePointSlot code x I 2,lowerSourcePointSlot code x I 3,
      lowerSourcePointSlot code x I 4]
  | _ => []

private theorem lowerGainPointSlots_close (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (hr : rank=3 ∨ rank=4 ∨ rank=5)
    (code : Code m) (x : Fin 5 → ℝ) (hx : inBox (boxOfCode S code) x)
    (I : Finset (Fin 5)) :
    List.Forall₂ (lowerGainSlotClose
      (logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m))
      (lowerSourcePointSlots rank code x I) (ownPrefixSlots S rank code I) := by
  have h (i : Fin 5) :
      lowerGainSlotClose (logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m)
        (lowerSourcePointSlot code x I i) (ownSlot S code I i) :=
    ⟨rfl,lowerGainUpper_le_point_add_mesh S code x hx i⟩
  rcases hr with rfl|rfl|rfl
  · exact List.Forall₂.cons (h 0) (List.Forall₂.cons (h 1)
      (List.Forall₂.cons (h 2) List.Forall₂.nil))
  · exact List.Forall₂.cons (h 0) (List.Forall₂.cons (h 1)
      (List.Forall₂.cons (h 2) (List.Forall₂.cons (h 3) List.Forall₂.nil)))
  · exact List.Forall₂.cons (h 0) (List.Forall₂.cons (h 1)
      (List.Forall₂.cons (h 2) (List.Forall₂.cons (h 3)
        (List.Forall₂.cons (h 4) List.Forall₂.nil))))

private theorem lowerGainPointSlots_length {m : ℕ}
    (rank : Fin 6) (hr : rank=3 ∨ rank=4 ∨ rank=5)
    (code : Code m) (x : Fin 5 → ℝ) (I : Finset (Fin 5)) :
    (lowerSourcePointSlots rank code x I).length ≤ 5 := by
  rcases hr with rfl|rfl|rfl <;> simp [lowerSourcePointSlots]

private theorem lowerGain_own_empty (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (hr : rank=3 ∨ rank=4 ∨ rank=5) (code : Code m) :
    ownPrefixSlots S rank code ∅ = prefixSlots S rank code := by
  rcases hr with rfl|rfl|rfl <;> simp [ownPrefixSlots,ownSlot,prefixSlots,upperSlot]

/-- The original historical cubes survive the actual box enlargement.
The fourth test uses the actual incoming C3, not the ideal cap.
No new cube appears at rank five. -/
theorem lowerSource_history_of_point_margin (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (hr : rank=3 ∨ rank=4 ∨ rank=5) (parent : ℝ)
    (code : Code m) (x : Fin 5 → ℝ) (hx : inBox (boxOfCode S code) x)
    (h3 : rank=3 → x 0+3*x 1+
      4*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < parent)
    (h4 : rank=4 → x 0+x 1+x 2+3*x 3+
      6*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < parent) :
    historicalGate S rank parent code := by
  have h (i : Fin 5) := lowerGainUpper_le_point_add_mesh S code x hx i
  rcases hr with rfl|rfl|rfl
  · change cellUpper S m (code 0).1 + 3*cellUpper S m (code 1).1 < parent
    linarith only [h 0,h 1,h3 rfl]
  · change cellUpper S m (code 0).1+cellUpper S m (code 1).1+
      cellUpper S m (code 2).1+3*cellUpper S m (code 3).1 < parent
    linarith only [h 0,h 1,h 2,h 3,h4 rfl]
  · trivial

private theorem lowerSourceTentAt_le_top (k : ℕ) (x : Fin 5 → ℝ) :
    lowerSourceTentAt k x ≤ topCap := by
  unfold lowerSourceTentAt
  let s := ∑ i ∈ lowerSourceMask k,x i
  change min ((1+s)/2) (min ((32-34*s)/39) (57/64-3*s/2)) ≤ topCap
  by_cases h : s ≤ 25/128
  · exact (min_le_left _ _).trans (by unfold topCap; linarith)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by unfold topCap; linarith)

/-- Whole-box eligibility of a literal non-W tent branch, obtained
from the pointwise square margins. Loss = 2e + (3/2)|I|*meshStep
for the endpoint plus 6*meshStep for the support rows. -/
theorem lowerSource_tent_candidate_of_point_margin (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (hr : rank=3 ∨ rank=4 ∨ rank=5)
    (code : Code m) (e : ℚ) (he : 0 ≤ e) (parent : ℝ) (k : ℕ)
    (hk : k≠32) (hkr : k<33)
    (helig : lowerSourceEligible S rank code e k)
    (hcompact : ∀ i : Fin 5,i.val<rank.val → (code i).1≠none)
    (x : Fin 5 → ℝ) (hx : inBox (boxOfCode S code) x)
    (hhist : historicalGate S rank parent code)
    (hbetter : parent < (lowerSourceCap S code e k:ℝ))
    (hfull : let V := lowerSourceTentAt k x - 2*(e:ℝ) -
        ((3/2:ℝ)*(lowerSourceMask k).card+6)*
          logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
      strictSquareGates V 0 ((lowerSourcePointSlots rank code x ∅).map Slot.exponent))
    (hsel : let V := lowerSourceTentAt k x - 2*(e:ℝ) -
        ((3/2:ℝ)*(lowerSourceMask k).card+6)*
          logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
      let slots := lowerSourcePointSlots rank code x ∅
      strictSquareGates V (selectedWord slots).sum (remainingWord slots))
    (hown : let V := lowerSourceTentAt k x - 2*(e:ℝ) -
        ((3/2:ℝ)*(lowerSourceMask k).card+6)*
          logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
      let slots := lowerSourcePointSlots rank code x (lowerSourceMask k)
      strictSquareGates V (selectedWord slots).sum (remainingWord slots)) :
    k ∈ lowerSourceCandidates S rank code e parent := by
  let d := logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
  let c : ℝ := lowerSourceCap S code e k
  let V := lowerSourceTentAt k x - 2*(e:ℝ) -
    ((3/2:ℝ)*(lowerSourceMask k).card+6)*d
  have hd : 0≤d := (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) m).le
  have heR : (0:ℝ)≤e := by exact_mod_cast he
  have hh := lowerSourceCap_tent_enclosure S m code e k hk x hx
  have hv : V ≤ c-6*d := by
    dsimp only [V,c,d]
    linarith only [hh.1]
  have htop : c≤topCap := by
    linarith only [hh.2,lowerSourceTentAt_le_top k x,heR]
  have hg := lowerGainSlots_transport hd (lowerGainPointSlots_close S rank hr code x hx ∅)
    (lowerGainPointSlots_length rank hr code x ∅)
    (lowerGainSquare_cap_mono hv _ hfull) (lowerGainSquare_cap_mono hv _ hsel)
  have hm := lowerGainSlots_transport hd
    (lowerGainPointSlots_close S rank hr code x hx (lowerSourceMask k))
    (lowerGainPointSlots_length rank hr code x (lowerSourceMask k))
    (by
      have heq : (lowerSourcePointSlots rank code x (lowerSourceMask k)).map Slot.exponent =
          (lowerSourcePointSlots rank code x ∅).map Slot.exponent := by
        rcases hr with rfl|rfl|rfl <;> rfl
      rw [heq]
      exact lowerGainSquare_cap_mono hv _ hfull)
    (lowerGainSquare_cap_mono hv _ hown)
  rw [lowerGain_own_empty S rank hr code] at hg
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr hkr,helig,⟨hbetter,htop,hhist,hg⟩,
    by rw [if_neg hk]; exact ⟨hm.2,hcompact⟩⟩


/-- The actual compact cell, padded only at unused slots. -/
def lowerGainPoint {r : ℕ} (S : CompactStart) (t : Fin r → ℝ) (i : Fin 5) : ℝ :=
  if hi : i.val<r then t ⟨i.val,hi⟩ else (startCutoff S.start:ℝ)

theorem lowerGainCellCode_point_inBox (S : CompactStart) (m r : ℕ)
    (j : Fin r → Fin (m+1)) (t : Fin r → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j) :
    inBox (boxOfCode S (lowerGainCellCode S m r j)) (lowerGainPoint S t) := by
  apply inBox_of_exponentCodes
  intro i
  by_cases hi : i.val<r
  · rw [lowerGainCellCode_literal,dif_pos hi]
    change logPrimeMeshLo (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ⟨i.val,hi⟩ ≤
      lowerGainPoint S t i ∧ lowerGainPoint S t i <
      logPrimeMeshHi (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j ⟨i.val,hi⟩
    simpa only [lowerGainPoint,dif_pos hi] using (mem_logPrimeMeshCell.mp ht) ⟨i.val,hi⟩
  · rw [lowerGainCellCode_literal,dif_neg hi]
    change lowerGainPoint S t i = (startCutoff S.start:ℝ)
    simp only [lowerGainPoint,dif_neg hi]

theorem lowerGainCellCode_all_unmarked (S : CompactStart) (m r : ℕ)
    (j : Fin r → Fin (m+1)) (i : Fin 5) :
    (lowerGainCellCode S m r j i).2=false := by
  rw [lowerGainCellCode_literal]
  split <;> rfl

theorem lowerGainCellCode_prefix_compact (S : CompactStart) (m r : ℕ)
    (j : Fin r → Fin (m+1)) (i : Fin 5) (hi : i.val<r) :
    (lowerGainCellCode S m r j i).1≠none := by
  rw [lowerGainCellCode_literal,dif_pos hi]
  exact Option.some_ne_none _

theorem lowerGainCellCode_prefix_project (S : CompactStart) (m r s : ℕ)
    (hrs : r ≤ s) (j : Fin s → Fin (m+1)) :
    prefixCode r (lowerGainCellCode S m s j) =
      lowerGainCellCode S m r (historicalPrefixProject hrs j) := by
  funext i
  by_cases hi : i.val<r
  · have his : i.val<s := hi.trans_le hrs
    simp only [prefixCode,if_pos hi,lowerGainCellCode_literal,dif_pos hi,dif_pos his]
    rfl
  · simp only [prefixCode,if_neg hi,lowerGainCellCode_literal,dif_neg hi]

/-- The exact pointwise full and selected support tests at the margin
required by the existing physical finite table. Inherited marks are
those already present in the literal cell. -/
def lowerSourcePointSupport {m : ℕ} (rank : Fin 6) (code : Code m)
    (x : Fin 5 → ℝ) (I : Finset (Fin 5)) (V : ℝ) : Prop :=
  let all := lowerSourcePointSlots rank code x ∅
  let own := lowerSourcePointSlots rank code x I
  strictSquareGates V 0 (all.map Slot.exponent) ∧
  strictSquareGates V (selectedWord all).sum (remainingWord all) ∧
  strictSquareGates V (selectedWord own).sum (remainingWord own)

/-- Point support yields either an actual legal improving candidate or
a cap already paid by inheritance. The endpoint below is independent
of the competing winner. -/
theorem lowerSource_tent_candidate_or_inherit (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (hr : rank=3 ∨ rank=4 ∨ rank=5)
    (code : Code m) (e : ℚ) (he : 0≤e) (parent : ℝ) (k : ℕ)
    (hk : k≠32) (hkr : k<33)
    (helig : lowerSourceEligible S rank code e k)
    (hcompact : ∀ i : Fin 5,i.val<rank.val → (code i).1≠none)
    (x : Fin 5 → ℝ) (hx : inBox (boxOfCode S code) x)
    (hhist : historicalGate S rank parent code)
    (hg : lowerSourcePointSupport rank code x (lowerSourceMask k)
      (lowerSourceTentAt k x-2*(e:ℝ)-
        ((3/2:ℝ)*(lowerSourceMask k).card+6)*
          logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m)) :
    (lowerSourceCap S code e k:ℝ) ≤ parent ∨
      k ∈ lowerSourceCandidates S rank code e parent := by
  by_cases h : parent < (lowerSourceCap S code e k:ℝ)
  · exact Or.inr (lowerSource_tent_candidate_of_point_margin S rank hr code e he parent k
      hk hkr helig hcompact x hx hhist h hg.1 hg.2.1 hg.2.2)
  · exact Or.inl (le_of_not_gt h)

/-- Actual rank-3 cap dominates every stable literal tent endpoint,
with the same parent and history that its density integral uses. -/
theorem lowerGainThreeNew_ge_tent (S : CompactStart) (m : ℕ) (e : ℚ)
    (he : 0≤e) (rho : ℝ) (j : Fin 3 → Fin (m+1)) (t : Fin 3 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (k : ℕ) (hk : k≠32) (hkr : k<33)
    (helig : lowerSourceEligible S 3 (lowerGainCellCode S m 3 j) e k)
    (hmargin : t 0+3*t 1+4*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < baselineCap rho)
    (hg : lowerSourcePointSupport 3 (lowerGainCellCode S m 3 j)
      (lowerGainPoint S t) (lowerSourceMask k)
      (lowerSourceTentAt k (lowerGainPoint S t)-2*(e:ℝ)-
        ((3/2:ℝ)*(lowerSourceMask k).card+6)*
          logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m)) :
    lowerSourceTentAt k (lowerGainPoint S t) -
      (3/2:ℝ)*(lowerSourceMask k).card*
        logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m - 2*(e:ℝ) ≤
      lowerGainThreeNew S m e rho j := by
  let c := lowerGainCellCode S m 3 j
  let x := lowerGainPoint S t
  have hc : prefixCode 3 c = c := lowerGainCellCode_prefix_self S m 3 j
  have hx := lowerGainCellCode_point_inBox S m 3 j t ht
  have hh := lowerSource_history_of_point_margin S 3 (by decide) (baselineCap rho) c x hx
    (by intro h; exact hmargin)
    (by intro h; exact False.elim ((by decide : (3:Fin 6)≠4) h))
  have hb := lowerSource_tent_candidate_or_inherit S 3 (by decide) c e he
    (baselineCap rho) k hk hkr helig
    (by intro i hi; exact lowerGainCellCode_prefix_compact S m 3 j i hi)
    x hx hh hg
  have hl := (lowerSourceCap_tent_enclosure S m c e k hk x hx).1
  rcases hb with h|h
  · exact hl.trans (h.trans (lowerGainThreeOld_le_new S m e rho j))
  · apply hl.trans
    have h' := lowerSource_cap3_ge_candidate S e rho c k
    rw [hc] at h'
    exact h' h

/-- Actual rank-4 cap dominates every stable literal tent endpoint,
with the same parent and history that its density integral uses. -/
theorem lowerGainFourNew_ge_tent (S : CompactStart) (m : ℕ) (e : ℚ)
    (he : 0≤e) (rho : ℝ) (j : Fin 4 → Fin (m+1)) (t : Fin 4 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (k : ℕ) (hk : k≠32) (hkr : k<33)
    (helig : lowerSourceEligible S 4 (lowerGainCellCode S m 4 j) e k)
    (hmargin : t 0+t 1+t 2+3*t 3+6*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < lowerGainFourOld S m e rho j)
    (hg : lowerSourcePointSupport 4 (lowerGainCellCode S m 4 j)
      (lowerGainPoint S t) (lowerSourceMask k)
      (lowerSourceTentAt k (lowerGainPoint S t)-2*(e:ℝ)-
        ((3/2:ℝ)*(lowerSourceMask k).card+6)*
          logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m)) :
    lowerSourceTentAt k (lowerGainPoint S t) -
      (3/2:ℝ)*(lowerSourceMask k).card*
        logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m - 2*(e:ℝ) ≤
      lowerGainFourNew S m e rho j := by
  let c := lowerGainCellCode S m 4 j
  let x := lowerGainPoint S t
  have hc : prefixCode 4 c = c := lowerGainCellCode_prefix_self S m 4 j
  have hx := lowerGainCellCode_point_inBox S m 4 j t ht
  have hpref := lowerGainCellCode_prefix_project S m 3 4 (by decide) j
  have hid := lowerGainCellCode_prefix_self S m 3
    (historicalPrefixProject (by decide : 3≤4) j)
  have hpar : cap3 S (originalLowerSourceTable S m e rho) rho c = lowerGainFourOld S m e rho j := by
    exact lowerGainCap3_prefix_congr S _ rho c _
      (hpref.trans hid.symm)
  have hh := lowerSource_history_of_point_margin S 4 (by decide) (lowerGainFourOld S m e rho j) c x hx
    (by intro h; exact False.elim ((by decide : (4:Fin 6)≠3) h))
    (by intro h; exact hmargin)
  have hb := lowerSource_tent_candidate_or_inherit S 4 (by decide) c e he
    (lowerGainFourOld S m e rho j) k hk hkr helig
    (by intro i hi; exact lowerGainCellCode_prefix_compact S m 4 j i hi)
    x hx hh hg
  have hl := (lowerSourceCap_tent_enclosure S m c e k hk x hx).1
  rcases hb with h|h
  · exact hl.trans (h.trans (lowerGainFourOld_le_new S m e rho j))
  · apply hl.trans
    have h' := lowerSource_cap4_ge_candidate S e rho c k
    rw [hc,hpar] at h'
    exact h' h

/-- Actual rank-5 cap dominates every stable literal tent endpoint,
with the same parent and history that its density integral uses. -/
theorem lowerGainFiveNew_ge_tent (S : CompactStart) (m : ℕ) (e : ℚ)
    (he : 0≤e) (rho : ℝ) (j : Fin 5 → Fin (m+1)) (t : Fin 5 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (k : ℕ) (hk : k≠32) (hkr : k<33)
    (helig : lowerSourceEligible S 5 (lowerGainCellCode S m 5 j) e k)
    
    (hg : lowerSourcePointSupport 5 (lowerGainCellCode S m 5 j)
      (lowerGainPoint S t) (lowerSourceMask k)
      (lowerSourceTentAt k (lowerGainPoint S t)-2*(e:ℝ)-
        ((3/2:ℝ)*(lowerSourceMask k).card+6)*
          logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m)) :
    lowerSourceTentAt k (lowerGainPoint S t) -
      (3/2:ℝ)*(lowerSourceMask k).card*
        logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m - 2*(e:ℝ) ≤
      lowerGainFiveNew S m e rho j := by
  let c := lowerGainCellCode S m 5 j
  let x := lowerGainPoint S t
  have hc : prefixCode 5 c = c := lowerGainCellCode_prefix_self S m 5 j
  have hx := lowerGainCellCode_point_inBox S m 5 j t ht
  have hpref := lowerGainCellCode_prefix_project S m 4 5 (by decide) j
  have hid := lowerGainCellCode_prefix_self S m 4
    (historicalPrefixProject (by decide : 4≤5) j)
  have hpar : cap4 S (originalLowerSourceTable S m e rho) rho c = lowerGainFiveOld S m e rho j := by
    exact lowerGainCap4_prefix_congr S _ rho c _
      (hpref.trans hid.symm)
  have hh := lowerSource_history_of_point_margin S 5 (by decide) (lowerGainFiveOld S m e rho j) c x hx
    (by intro h; exact False.elim ((by decide : (5:Fin 6)≠3) h))
    (by intro h; exact False.elim ((by decide : (5:Fin 6)≠4) h))
  have hb := lowerSource_tent_candidate_or_inherit S 5 (by decide) c e he
    (lowerGainFiveOld S m e rho j) k hk hkr helig
    (by intro i hi; exact lowerGainCellCode_prefix_compact S m 5 j i hi)
    x hx hh hg
  have hl := (lowerSourceCap_tent_enclosure S m c e k hk x hx).1
  rcases hb with h|h
  · exact hl.trans (h.trans (lowerGainFiveOld_le_new S m e rho j))
  · apply hl.trans
    have h' := lowerSource_cap5_ge_candidate S e rho c k
    rw [hc,hpar] at h'
    exact h' h

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

