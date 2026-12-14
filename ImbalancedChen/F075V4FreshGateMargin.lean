import ImbalancedChen.P5OriginalLowerSourceTable
import ImbalancedChen.F075V4ScaleParameters

/-!
F075 cover/scale bridge: the actual finite W-inclusive source table has
a common positive reserve on its selected fresh gates. This is only the
strict-gate part of the cover margin. It does NOT certify all valid labels,
inherited continuations, restored exits, or q0/alpha0 closeness.
No new candidate table or physical coefficient is selected.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical
open P2OriginalLowerSelectedCapConstructor (Code prefixCode strictSquareGates)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerWholeBoxBranchSelect (ownPrefixSlots)
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)

private theorem f075_strictSquares_mono {a b T : ℝ} (hab : a ≤ b)
    (xs : List ℝ) (hx : strictSquareGates a T xs) :
    strictSquareGates b T xs := by
  induction xs generalizing T with
  | nil => trivial
  | cons x xs ih =>
    change T + 2 * x < a ∧ strictSquareGates a (T+x) xs at hx
    exact ⟨hx.1.trans_le hab, ih hx.2⟩

/-- Every finite list of actual strict square tests permits a positive
common inward cap reserve, including the empty continuation. -/
theorem f075_strictSquares_positive_margin (cap T : ℝ) (xs : List ℝ)
    (hg : strictSquareGates cap T xs) :
    ∃ d : ℝ, 0 < d ∧ strictSquareGates (cap-d) T xs := by
  induction xs generalizing T with
  | nil => exact ⟨1, zero_lt_one, trivial⟩
  | cons x xs ih =>
    change T+2*x < cap ∧ strictSquareGates cap (T+x) xs at hg
    obtain ⟨d, hd, hrest⟩ := ih (T+x) hg.2
    let r := min ((cap-(T+2*x))/2) d
    have hr : 0 < r := lt_min (by linarith only [hg.1]) hd
    have hr1 : r ≤ (cap-(T+2*x))/2 := min_le_left _ _
    have hr2 : r ≤ d := min_le_right _ _
    refine ⟨r, hr, ?_⟩
    change T+2*x < cap-r ∧ strictSquareGates (cap-r) (T+x) xs
    constructor
    · linarith only [hg.1, hr1]
    · exact f075_strictSquares_mono (by linarith only [hr2]) xs hrest

private theorem f075_history_mono (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (code : Code m) {a b : ℝ} (hab : a ≤ b)
    (hg : historicalGate S rank a code) :
    historicalGate S rank b code := by
  by_cases h3 : rank.val = 3
  · simp only [historicalGate, h3, if_true] at hg ⊢
    exact hg.trans_le hab
  · by_cases h4 : rank.val = 4
    · simp [historicalGate, h3, h4] at hg ⊢
      exact hg.trans_le hab
    · simp [historicalGate, h3, h4]

private theorem f075_history_positive_margin (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (code : Code m) (parent : ℝ)
    (hg : historicalGate S rank parent code) :
    ∃ d : ℝ, 0 < d ∧ historicalGate S rank (parent-d) code := by
  by_cases h3 : rank.val = 3
  · simp only [historicalGate, h3, if_true] at hg ⊢
    exact ⟨(parent - (cellUpper S m (code 0).1 +
      3 * cellUpper S m (code 1).1))/2, by linarith only [hg], by linarith only [hg]⟩
  · by_cases h4 : rank.val = 4
    · simp [historicalGate, h3, h4] at hg ⊢
      exact ⟨(parent - (cellUpper S m (code 0).1 + cellUpper S m (code 1).1 +
        cellUpper S m (code 2).1 + 3 * cellUpper S m (code 3).1))/2,
        by linarith only [hg], by linarith only [hg]⟩
    · exact ⟨1, zero_lt_one, by simp [historicalGate, h3, h4]⟩

/-- Literal incoming cap of the fixed source table. The unused ranks
carry the seed; source eligibility only admits ranks 3, 4 and 5. -/
def f075SourceIncomingCap (S : CompactStart) {m : ℕ} (e : ℚ)
    (rho : ℝ) (rank : Fin 6) (code : Code m) : ℝ :=
  if rank.val = 4 then cap3 S (originalLowerSourceTable S m e rho) rho code
  else if rank.val = 5 then cap4 S (originalLowerSourceTable S m e rho) rho code
  else baselineCap rho

/-- Strict gates with an explicit common reserve. The selected mask in
the fourth conjunct is the original code mask; the fifth uses the
candidate's own mask (including the separate W index 32). -/
def F075FreshGateMargin (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ) (k : ℕ) (d : ℝ) : Prop :=
  let c := (lowerSourceCap S code e k : ℝ)
  let slots := ownPrefixSlots S rank code (if k = 32 then ∅ else lowerSourceMask k)
  parent + d < c ∧ c ≤ topCap ∧
    historicalGate S rank (parent-d) code ∧
    strictSquareGates (c-d) 0 ((prefixSlots S rank code).map Slot.exponent) ∧
    strictSquareGates (c-d) (selectedWord (prefixSlots S rank code)).sum
      (remainingWord (prefixSlots S rank code)) ∧
    strictSquareGates (c-d) (selectedWord slots).sum (remainingWord slots) ∧
    (∀ i : Fin 5, i.val < rank.val → (code i).1 ≠ none)

theorem f075_freshGateMargin_mono (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ) (k : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hg : F075FreshGateMargin S rank code e parent k b) :
    F075FreshGateMargin S rank code e parent k a := by
  dsimp only [F075FreshGateMargin] at hg ⊢
  exact ⟨by linarith only [hg.1, hab], hg.2.1,
    f075_history_mono S rank code (by linarith only [hab]) hg.2.2.1,
    f075_strictSquares_mono (by linarith only [hab]) _ hg.2.2.2.1,
    f075_strictSquares_mono (by linarith only [hab]) _ hg.2.2.2.2.1,
    f075_strictSquares_mono (by linarith only [hab]) _ hg.2.2.2.2.2.1,
    hg.2.2.2.2.2.2⟩

/-- Each genuine eligible source candidate carries a positive reserve
on its checked strict gates, rather than a non-strict limit margin. -/
theorem f075_sourceCandidate_positive_margin (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (code : Code m) (e : ℚ) (parent : ℝ) (k : ℕ)
    (hk : k ∈ lowerSourceCandidates S rank code e parent) :
    ∃ d : ℝ, 0 < d ∧ F075FreshGateMargin S rank code e parent k d := by
  let c := (lowerSourceCap S code e k : ℝ)
  let slots := ownPrefixSlots S rank code (if k = 32 then ∅ else lowerSourceMask k)
  have hk' := (Finset.mem_filter.mp hk).2
  rcases hk' with ⟨_helig, hg, hown, hvalid⟩
  rcases hg with ⟨hbetter, hcap, hhist, hfull, hselected⟩
  obtain ⟨dh, hdh, hh⟩ := f075_history_positive_margin S rank code parent hhist
  obtain ⟨df, hdf, hf⟩ := f075_strictSquares_positive_margin c 0 _ hfull
  obtain ⟨ds, hds, hs⟩ := f075_strictSquares_positive_margin c _ _ hselected
  obtain ⟨dw, hdw, hw⟩ := f075_strictSquares_positive_margin c _ _ hown
  let d := min ((c-parent)/2) (min dh (min df (min ds dw)))
  have hd : 0 < d := lt_min (by linarith only [hbetter]) (lt_min hdh (lt_min hdf (lt_min hds hdw)))
  have hgap : d ≤ (c-parent)/2 := min_le_left _ _
  have hd' : d ≤ min dh (min df (min ds dw)) := min_le_right _ _
  have dh' : d ≤ dh := hd'.trans (min_le_left _ _)
  have df' : d ≤ df := hd'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ds' : d ≤ ds := hd'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have dw' : d ≤ dw := hd'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨d, hd, ?_⟩
  dsimp only [F075FreshGateMargin]
  exact ⟨by linarith only [hbetter, hgap], hcap,
    f075_history_mono S rank code (by linarith only [dh']) hh,
    f075_strictSquares_mono (by linarith only [df']) _ hf,
    f075_strictSquares_mono (by linarith only [ds']) _ hs,
    f075_strictSquares_mono (by linarith only [dw']) _ hw, hvalid⟩

/-- A finite family of positive downward-closed reserves has one common
positive reserve. Insert 1 so the empty family is covered as well. -/
private theorem f075_finite_margin {ι : Type*} [Fintype ι]
    (P : ι → ℝ → Prop)
    (hex : ∀ i, ∃ d : ℝ, 0 < d ∧ P i d)
    (hmono : ∀ i {a b : ℝ}, a ≤ b → P i b → P i a) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, P i d := by
  classical
  choose f hf hP using hex
  let B : Finset ℝ := insert 1 (Finset.univ.image f)
  have hB : B.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := B.min' hB
  have hdB : d ∈ B := Finset.min'_mem B hB
  have hd : 0 < d := by
    rcases Finset.mem_insert.mp hdB with heq | hm
    · rw [heq]
      exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      rw [← hi]
      exact hf i
  refine ⟨d, hd, fun i => hmono i ?_ (hP i)⟩
  exact Finset.min'_le B (f i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

/-- One reserve for ALL selected fresh rows of the actual frozen table.
The rank, padded physical code and 33 mask indices are finite. This is
not a uniform assertion over changing tables, rho, or mesh. -/
theorem exists_f075_actual_fresh_gate_margin (S : CompactStart) (m : ℕ)
    (e : ℚ) (rho : ℝ) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (rank : Fin 6) (code : Code m) (k : ℕ),
        lowerSourceIndex S rank (prefixCode rank.val code) e
          (f075SourceIncomingCap S e rho rank code) = some k →
        F075FreshGateMargin S rank (prefixCode rank.val code) e
          (f075SourceIncomingCap S e rho rank code) k d := by
  classical
  let P : (Fin 6 × Code m × Fin 33) → ℝ → Prop := fun j d =>
    lowerSourceIndex S j.1 (prefixCode j.1.val j.2.1) e
      (f075SourceIncomingCap S e rho j.1 j.2.1) = some j.2.2.val →
    F075FreshGateMargin S j.1 (prefixCode j.1.val j.2.1) e
      (f075SourceIncomingCap S e rho j.1 j.2.1) j.2.2.val d
  have hex (j : Fin 6 × Code m × Fin 33) : ∃ d : ℝ, 0 < d ∧ P j d := by
    by_cases hj : lowerSourceIndex S j.1 (prefixCode j.1.val j.2.1) e
      (f075SourceIncomingCap S e rho j.1 j.2.1) = some j.2.2.val
    · obtain ⟨d, hd, hmargin⟩ := f075_sourceCandidate_positive_margin S j.1
        (prefixCode j.1.val j.2.1) e (f075SourceIncomingCap S e rho j.1 j.2.1)
        j.2.2.val (lowerSourceIndex_some S _ _ e _ _ hj).1
      exact ⟨d, hd, fun _ => hmargin⟩
    · exact ⟨1, zero_lt_one, fun h => (hj h).elim⟩
  have hmono (j : Fin 6 × Code m × Fin 33) {a b : ℝ}
      (hab : a ≤ b) (hb : P j b) : P j a :=
    fun hj => f075_freshGateMargin_mono S _ _ e _ _ hab (hb hj)
  obtain ⟨d, hd, h⟩ := f075_finite_margin P hex hmono
  refine ⟨d, hd, ?_⟩
  intro rank code k hk
  have hmem := (lowerSourceIndex_some S rank (prefixCode rank.val code) e
    (f075SourceIncomingCap S e rho rank code) k hk).1
  have hlt : k < 33 := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  exact h (rank, code, ⟨k, hlt⟩) hk


set_option maxHeartbeats 1000000 in
/-- Both actual starting tables have one common strict fresh-gate
reserve. This parameter is deliberately NOT named the final cover m0:
the inherited, restored and complete valid-label cover obligations
remain separate. -/
theorem exists_f075_both_actual_fresh_gate_margin (Sa Sh : CompactStart)
    (m : ℕ) (e : ℚ) (rho : ℝ) :
    ∃ d : ℝ, 0 < d ∧
      ∀ S : CompactStart, (S = Sa ∨ S = Sh) →
        ∀ (rank : Fin 6) (code : Code m) (k : ℕ),
          lowerSourceIndex S rank (prefixCode rank.val code) e
            (f075SourceIncomingCap S e rho rank code) = some k →
          F075FreshGateMargin S rank (prefixCode rank.val code) e
            (f075SourceIncomingCap S e rho rank code) k d := by
  obtain ⟨da, hda, ha⟩ := exists_f075_actual_fresh_gate_margin Sa m e rho
  obtain ⟨dh, hdh, hh⟩ := exists_f075_actual_fresh_gate_margin Sh m e rho
  refine ⟨min da dh, lt_min hda hdh, ?_⟩
  intro S hS rank code k hk
  rcases hS with hS | hS
  · subst S
    exact f075_freshGateMargin_mono Sa rank (prefixCode rank.val code) e
      (f075SourceIncomingCap Sa e rho rank code) k
      (min_le_left da dh) (ha rank code k hk)
  · subst S
    exact f075_freshGateMargin_mono Sh rank (prefixCode rank.val code) e
      (f075SourceIncomingCap Sh e rho rank code) k
      (min_le_right da dh) (hh rank code k hk)


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_actual_fresh_gate_margin

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_both_actual_fresh_gate_margin
