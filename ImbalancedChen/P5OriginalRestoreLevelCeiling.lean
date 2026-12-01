import ImbalancedChen.P5OriginalRestoreLayerSum

/-! F075 source-bound restoration level ceiling.

The formulas below are the literal `qCap`, `sourceBank`, `slabPick`, and
`restoreFamilyLevel` objects used by `tendsto_sourceBank_restore`.
No finite numerical bank evaluation is needed for this ceiling.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor
open P5OriginalStartsCommonBetaCount

/-- The first and third literal endpoint branches give the original
uniform cap ceiling, including the exact source buffer. -/
theorem qCap_le_topCap_sub_buffer (box : RestoreBox) (m : ℕ) :
    qCap box m ≤ (153 / 256 : ℚ) - (13977600 : ℚ)⁻¹ := by
  let L : ℚ := ∑ i ∈ qMask m, qLo box i
  let H : ℚ := ∑ i ∈ qMask m, qHi box i
  have hLH : L ≤ H := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [qLo, qHi]
    linarith
  let M : ℚ := min ((1 + L) / 2)
    (min ((32 - 34 * H) / 39) (57 / 64 - 3 * H / 2))
  have hfirst : M ≤ (1 + L) / 2 := min_le_left _ _
  have hthird : M ≤ 57 / 64 - 3 * H / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  unfold qCap
  change M - (13977600 : ℚ)⁻¹ ≤ 153 / 256 - (13977600 : ℚ)⁻¹
  linarith only [hfirst, hthird, hLH]

/-- The actual winning-mask cap has the same ceiling after coercion to
the real exponent used by the physical restoration policy. -/
theorem restoreCap_le_topCap_sub_buffer (box : RestoreBox) :
    restoreCap box ≤ topCap - (13977600 : ℝ)⁻¹ := by
  unfold restoreCap topCap
  have h : (qCap box (winningCode box) : ℝ) ≤
      (((153 / 256 : ℚ) - (13977600 : ℚ)⁻¹ : ℚ) : ℝ) :=
    Rat.cast_le.mpr (qCap_le_topCap_sub_buffer box (winningCode box))
  push_cast at h
  exact h

/-- The literal source-bank level is exactly the selected box's power.
The uniqueness comes from the actual m800 regions, for every history. -/
theorem sourceBank_restoreFamilyLevel_eq_of_pick
    (N : ℕ) (pre : List ℕ) (box : RestoreBox) (hbox : box ∈ sourceBank)
    (hpick : slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) pre = true) :
    restoreFamilyLevel sourceBank
      (fun b => slabPick N (m800Region b (qA0 b : ℝ) (qA1 b : ℝ)))
      (fun b (_ : List ℕ) => (N : ℝ) ^ (qCap b (winningCode b) : ℝ)) pre =
        (N : ℝ) ^ (qCap box (winningCode box) : ℝ) := by
  classical
  unfold restoreFamilyLevel
  rw [Finset.sum_eq_single box]
  · simp only [hpick, if_true]
  · intro other _ hne
    have hpother :
        slabPick N (m800Region other (qA0 other : ℝ) (qA1 other : ℝ)) pre = false := by
      apply Bool.eq_false_iff.mpr
      intro ho
      have hd := Set.disjoint_left.mp
        (m800Region_disjoint hne.symm
          (qA0 box : ℝ) (qA1 box : ℝ) (qA0 other : ℝ) (qA1 other : ℝ))
      exact hd (decide_eq_true_eq.mp hpick) (decide_eq_true_eq.mp ho)
    simp only [hpother, Bool.false_eq_true, if_false]
  · exact fun hn => (hn hbox).elim

/-- The restoration level in `tendsto_sourceBank_restore` preserves the
source buffer uniformly in the history and the target integer. -/
theorem sourceBank_restoreFamilyLevel_le_topCap_sub_buffer
    (N : ℕ) (hN : 1 ≤ (N : ℝ)) (pre : List ℕ) :
    restoreFamilyLevel sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)) pre ≤
        (N : ℝ) ^ (topCap - (13977600 : ℝ)⁻¹) := by
  classical
  by_cases hs : ∃ box ∈ sourceBank,
      slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) pre = true
  · obtain ⟨box, hbox, hpick⟩ := hs
    rw [sourceBank_restoreFamilyLevel_eq_of_pick N pre box hbox hpick]
    exact Real.rpow_le_rpow_of_exponent_le hN (restoreCap_le_topCap_sub_buffer box)
  · have hz : restoreFamilyLevel sourceBank
        (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
        (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)) pre = 0 := by
      unfold restoreFamilyLevel
      apply Finset.sum_eq_zero
      intro box hbox
      exact if_neg (fun hpick => hs ⟨box, hbox, hpick⟩)
    rw [hz]
    positivity

/-- The exact source-bank restoration level supplies the common top-cap
bound required by the restored retained-path support argument. -/
theorem sourceBank_restoreFamilyLevel_le_topCap
    (N : ℕ) (hN : 1 ≤ (N : ℝ)) (pre : List ℕ) :
    restoreFamilyLevel sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)) pre ≤
        (N : ℝ) ^ topCap := by
  exact (sourceBank_restoreFamilyLevel_le_topCap_sub_buffer N hN pre).trans
    (Real.rpow_le_rpow_of_exponent_le hN (sub_le_self _ (by positivity)))

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
