import ImbalancedChen.P4AOriginalFull87OwnershipFiniteData
import ImbalancedChen.P4AOriginalH5H7SourceDispatch

/-!
Original Full87 source ownership.
Original full87 ownership.  Every premise called Source is the entire
original strict affine source, not PhysicalRows or an assumed owner.
This file does not identify an ideal-third cap with an actual sixth cap.
Uses the separately verified original finite-label supplier.
-/
namespace ImbalancedChen.P4AOriginalFull87Ownership
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope P4AOriginalFull87SourceDictionary

abbrev subsetSum := P4AOriginalRemainingEighthSources.subsetSum
abbrev history := P4AOriginalRemainingEighthSources.history

abbrev winner := P4AOriginalFull87OwnershipFiniteData.winner
abbrev leftMasks := P4AOriginalFull87OwnershipFiniteData.leftMasks

def plane (c : Cell) (m : ℕ) (t : Point) : ℝ :=
  if m ∈ leftMasks c then A (subsetSum m t) else C (subsetSum m t)

/-- This is the source chronology/branch kind, not a new permission. -/
abbrev kind := P4AOriginalFull87OwnershipFiniteData.kind

theorem winner_mem (c : Cell) : winner c ∈ Finset.Icc 1 63 := by
  cases c with
  | remaining c => cases c <;> norm_num [winner,P4AOriginalFull87OwnershipFiniteData.winner, P4AOriginalRemainingEighthSources.winner]
  | descending i => norm_num [winner,P4AOriginalFull87OwnershipFiniteData.winner]
  | ascendingPair i => norm_num [winner,P4AOriginalFull87OwnershipFiniteData.winner]
  | h3 i => norm_num [winner,P4AOriginalFull87OwnershipFiniteData.winner]

/-- The mask encodings coincide symbolically, for arbitrary real
coordinates. No case split over the 64 masks is needed. -/
theorem source_subset_dictionary (c : Cell) (m : Fin 64) (t : Point) :
    oldSubsetSum c m.val t = subsetSum m.val t := by
  cases c with
  | remaining c => rfl
  | descending i =>
      simp [oldSubsetSum, subsetSum, P4AOriginalRemainingEighthSources.subsetSum,
        OriginalDescendingFifteenCellOwnership.subsetSum,
        OriginalDescendingFifteenCellOwnership.maskSlots,
        Finset.sum_filter,Fin.sum_univ_succ,Nat.testBit_eq_decide_div_mod_eq,
        Fin.ofNat,Fin.succ]
  | ascendingPair i =>
      simp [oldSubsetSum, subsetSum, P4AOriginalRemainingEighthSources.subsetSum,
        OriginalAscendingThirteenCellOwnership.subsetSum,
        OriginalAscendingThirteenCellOwnership.maskSlots,
        Finset.sum_filter,Fin.sum_univ_succ,Nat.testBit_eq_decide_div_mod_eq,
        Fin.ofNat,Fin.succ]
  | h3 i => rfl

theorem source_old_planes {c : Cell} {t : Point} (h : Source c t)
    (m : ℕ) (hm : m ∈ Finset.Icc 1 63) (hw : m ≠ winner c) :
    plane c m t < comparison c t := by
  have hm64 : m < 64 := by have hh := (Finset.mem_Icc.mp hm).2; omega
  have he := source_subset_dictionary c ⟨m,hm64⟩ t
  cases c with
  | remaining c =>
      obtain ⟨k,hk⟩ := P4AOriginalRemainingEighthSources.branchMask_covers c m hm hw
      have hb := h (P4AOriginalRemainingEighthSources.branchRow c k)
      rw [P4AOriginalRemainingEighthSources.source_branch_row,hk] at hb
      exact sub_pos.mp hb
  | descending i =>
      have hs := (OriginalDescendingFifteenExportOwnershipJoin.strictExportedRows_iff_StrictRows i t).mp h
      have hb := hs.branches m hm hw
      change OriginalDescendingFifteenCellOwnership.subsetSum m t = subsetSum m t at he
      unfold OriginalDescendingFifteenCellOwnership.branchPlane at hb
      rw [he] at hb
      unfold plane
      change (if m ∈ OriginalDescendingFifteenCellOwnership.leftMasks i then A (subsetSum m t) else C (subsetSum m t)) < _
      by_cases hm' : m ∈ OriginalDescendingFifteenCellOwnership.leftMasks i
      · rw [if_pos hm'] at hb ⊢
        exact hb
      · rw [if_neg hm'] at hb ⊢
        exact hb
  | ascendingPair i =>
      have hs := (OriginalAscendingThirteenExportOwnershipJoin.strictExportedRows_iff_StrictRows i t).mp h
      have hb := hs.branches m hm hw
      change OriginalAscendingThirteenCellOwnership.subsetSum m t = subsetSum m t at he
      unfold OriginalAscendingThirteenCellOwnership.branchPlane at hb
      rw [he] at hb
      unfold plane
      change (if m ∈ OriginalAscendingThirteenCellOwnership.leftMasks i then A (subsetSum m t) else C (subsetSum m t)) < _
      by_cases hm' : m ∈ OriginalAscendingThirteenCellOwnership.leftMasks i
      · rw [if_pos hm'] at hb ⊢
        exact hb
      · rw [if_neg hm'] at hb ⊢
        exact hb
  | h3 i =>
      have hs := (P4AOriginalFirstFailureH3SourceSemantics.sourceAffineGuard_iff_StrictH3 i t).mp h
      simpa [plane,leftMasks,P4AOriginalFull87OwnershipFiniteData.leftMasks,comparison,
        P4AOriginalFirstFailureH3Literal.oldPlane,
        P4AOriginalFirstFailureH3Literal.oldSubsetSum,subsetSum,
        P4AOriginalRemainingEighthSources.subsetSum,
        A,C,P4AOriginalFirstFailureH3Literal.A,P4AOriginalFirstFailureH3Literal.D,
        div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
          hs.old_planes m hm hw

theorem source_nonwinner_tent {c : Cell} {t : Point} (h : Source c t)
    (m : ℕ) (hm : m ∈ Finset.Icc 1 63) (hw : m ≠ winner c) :
    v (subsetSum m t) < comparison c t := by
  have hp := source_old_planes h m hm hw
  rw [v_eq_min]
  unfold plane at hp
  split_ifs at hp
  · exact (min_le_left _ _).trans_lt hp
  · exact (min_le_right _ _).trans_lt hp

private local instance rowCount_neZero (c : P4AOriginalRemainingEighthSources.Cell) :
    NeZero (P4AOriginalRemainingEighthSources.rowCount c) where
  out := by cases c <;> norm_num [P4AOriginalRemainingEighthSources.rowCount]

open P4AOriginalFull87OwnershipFiniteData
  (nine_side_coeff nine_region_coeff fiftyA_side_coeff fiftyD_side_coeff
    h5_side_coeff h7_side_coeff h5_region_coeff h7_region_coeff)

private theorem eval_side9 (t : Point) :
    P4AOriginalRemainingEighthSources.evalRow ![25/64,-2,0,0,-2,0,0,0,0] t =
      2*(mu-t 0-t 3) := by
  norm_num [P4AOriginalRemainingEighthSources.evalRow,Fin.sum_univ_succ,Fin.succ,mu]
  <;> (try simp only [show (⟨2, by decide⟩ : Fin 8) = 2 by rfl,
    show (⟨3, by decide⟩ : Fin 8) = 3 by rfl,
    show (⟨4, by decide⟩ : Fin 8) = 4 by rfl,
    show (⟨5, by decide⟩ : Fin 8) = 5 by rfl]) <;> ring
private theorem eval_side50A (t : Point) :
    P4AOriginalRemainingEighthSources.evalRow ![25/64,0,-2,0,0,-2,-2,0,0] t =
      2*(mu-t 1-t 4-t 5) := by
  norm_num [P4AOriginalRemainingEighthSources.evalRow,Fin.sum_univ_succ,Fin.succ,mu]
  <;> (try simp only [show (⟨2, by decide⟩ : Fin 8) = 2 by rfl,
    show (⟨3, by decide⟩ : Fin 8) = 3 by rfl,
    show (⟨4, by decide⟩ : Fin 8) = 4 by rfl,
    show (⟨5, by decide⟩ : Fin 8) = 5 by rfl]) <;> ring
private theorem eval_side50D (t : Point) :
    P4AOriginalRemainingEighthSources.evalRow ![-25/64,0,2,0,0,2,2,0,0] t =
      2*(t 1+t 4+t 5-mu) := by
  norm_num [P4AOriginalRemainingEighthSources.evalRow,Fin.sum_univ_succ,Fin.succ,mu]
  <;> (try simp only [show (⟨2, by decide⟩ : Fin 8) = 2 by rfl,
    show (⟨3, by decide⟩ : Fin 8) = 3 by rfl,
    show (⟨4, by decide⟩ : Fin 8) = 4 by rfl,
    show (⟨5, by decide⟩ : Fin 8) = 5 by rfl]) <;> ring
private theorem eval_region23 (t : Point) :
    P4AOriginalRemainingEighthSources.evalRow ![-25/128,0,1,1,0,0,0,0,0] t =
      t 1+t 2-mu := by
  norm_num [P4AOriginalRemainingEighthSources.evalRow,Fin.sum_univ_succ,Fin.succ,mu]
  <;> (try simp only [show (⟨2, by decide⟩ : Fin 8) = 2 by rfl,
    show (⟨3, by decide⟩ : Fin 8) = 3 by rfl,
    show (⟨4, by decide⟩ : Fin 8) = 4 by rfl,
    show (⟨5, by decide⟩ : Fin 8) = 5 by rfl]) <;> ring

theorem remaining_winner_side {c : P4AOriginalRemainingEighthSources.Cell} {t : Point}
    (h : P4AOriginalRemainingEighthSources.Source c t) :
    match c with
    | .ascending _ | .seed => mu < t 1+t 2
    | .fiftyA => t 1+t 4+t 5 < mu
    | .fiftyD => mu < t 1+t 4+t 5
    | _ => t 0+t 3 < mu := by
  cases c with
  | ascending i =>
      have hh := P4AOriginalRemainingEighthSources.source_common_pos h 34
      change 0 < 2*(t 1+t 2-mu) at hh
      exact (by linarith : mu < t 1+t 2)
  | seed =>
      have hh := P4AOriginalRemainingEighthSources.source_common_pos h 34
      change 0 < 2*(t 1+t 2-mu) at hh
      exact (by linarith : mu < t 1+t 2)
  | nine i =>
      have hh := h ⟨15, by norm_num [P4AOriginalRemainingEighthSources.rowCount]⟩
      rw [nine_side_coeff i,eval_side9] at hh
      exact (by linarith : t 0+t 3 < mu)
  | fiftyA =>
      have hh := h ⟨15, by norm_num [P4AOriginalRemainingEighthSources.rowCount]⟩
      rw [fiftyA_side_coeff,eval_side50A] at hh
      exact (by linarith : t 1+t 4+t 5 < mu)
  | fiftyD =>
      have hh := h ⟨15, by norm_num [P4AOriginalRemainingEighthSources.rowCount]⟩
      rw [fiftyD_side_coeff,eval_side50D] at hh
      exact (by linarith : mu < t 1+t 4+t 5)
  | h5 i =>
      have hh := h ⟨15, by norm_num [P4AOriginalRemainingEighthSources.rowCount]⟩
      rw [h5_side_coeff i,eval_side9] at hh
      exact (by linarith : t 0+t 3 < mu)
  | h7 i =>
      have hh := h ⟨15, by norm_num [P4AOriginalRemainingEighthSources.rowCount]⟩
      rw [h7_side_coeff i,eval_side9] at hh
      exact (by linarith : t 0+t 3 < mu)

private theorem sum6 (t : Point) : subsetSum 6 t = t 1+t 2 := by
  norm_num [subsetSum,P4AOriginalRemainingEighthSources.subsetSum,
    Fin.sum_univ_succ,Fin.succ,Fin.ofNat] <;> rfl
private theorem sum9 (t : Point) : subsetSum 9 t = t 0+t 3 := by
  norm_num [subsetSum,P4AOriginalRemainingEighthSources.subsetSum,
    Fin.sum_univ_succ,Fin.succ,Fin.ofNat] <;> rfl
private theorem sum50 (t : Point) : subsetSum 50 t = t 1+t 4+t 5 := by
  norm_num [subsetSum,P4AOriginalRemainingEighthSources.subsetSum,
    Fin.sum_univ_succ,Fin.succ,Fin.ofNat]
  <;> (try simp only [show (⟨4, by decide⟩ : Fin 8) = 4 by rfl,
    show (⟨5, by decide⟩ : Fin 8) = 5 by rfl]) <;> ring

theorem source_winner_tent {c : Cell} {t : Point} (h : Source c t) :
    v (subsetSum (winner c) t) = comparison c t := by
  cases c with
  | remaining c =>
      have hw := remaining_winner_side h
      cases c <;> simp only [winner,P4AOriginalFull87OwnershipFiniteData.winner,P4AOriginalRemainingEighthSources.winner,
        comparison,P4AOriginalRemainingEighthSources.comparison,sum6,sum9,sum50]
      all_goals first | exact v_eq_C (le_of_lt hw) | exact v_eq_A (le_of_lt hw)
  | descending i =>
      have hs := (OriginalDescendingFifteenExportOwnershipJoin.strictExportedRows_iff_StrictRows i t).mp h
      simpa only [winner,P4AOriginalFull87OwnershipFiniteData.winner,sum6,comparison,P2OriginalDescendingEighthLogSemantics.oldRaw,
        P2OriginalDescendingEighthLogSemantics.d] using v_eq_C hs.oldWinner.le
  | ascendingPair i =>
      have hs := (OriginalAscendingThirteenExportOwnershipJoin.strictExportedRows_iff_StrictRows i t).mp h
      simpa only [winner,P4AOriginalFull87OwnershipFiniteData.winner,sum9,comparison,P2OriginalThirdMinorantLogDictionarySourceOnly.comparisonCap] using
        v_eq_A hs.oldWinner.le
  | h3 i =>
      have hs := (P4AOriginalFirstFailureH3SourceSemantics.sourceAffineGuard_iff_StrictH3 i t).mp h
      have hw := hs.winner9_ascending
      have hm : t 0+t 3 < mu := by
        dsimp [P4AOriginalFirstFailureH3Literal.R6,P4AOriginalFirstFailureH3Literal.A,
          P4AOriginalFirstFailureH3Literal.D,mu] at hw ⊢
        linarith
      change v (subsetSum 9 t) = P4AOriginalFirstFailureH3Literal.R6 t
      rw [sum9,v_eq_A hm.le]
      rfl

theorem source_comparison_le_cap {c : Cell} {t : Point} (h : Source c t) :
    comparison c t ≤ cap := by
  rw [← source_winner_tent h]
  exact v_le_cap _

theorem common_source_winner {c d : Cell} {t : Point}
    (hc : Source c t) (hd : Source d t) : winner c = winner d := by
  by_contra hne
  have hcd := source_nonwinner_tent hc (winner d) (winner_mem d) (Ne.symm hne)
  have hdc := source_nonwinner_tent hd (winner c) (winner_mem c) hne
  rw [source_winner_tent hd] at hcd
  rw [source_winner_tent hc] at hdc
  exact lt_asymm hcd hdc

def KindRows (k : Fin 9) (t : Point) : Prop :=
  match k.val with
  | 0 => t 0+t 7 < mu
  | 1 => mu < t 0+t 7
  | 2 => mu < t 1+t 2 ∧ ∀ j : Fin 4, history t j < C (t 1+t 2)
  | 3 => t 1+t 4+t 5 < mu
  | 4 => mu < t 1+t 4+t 5
  | 5 => t 1+t 2 < mu
  | 6 => mu < t 1+t 2 ∧ C (t 1+t 2) < history t 1
  | 7 => mu < t 1+t 2 ∧ history t 1 < C (t 1+t 2) ∧ C (t 1+t 2) < history t 2
  | _ => mu < t 1+t 2 ∧ history t 1 < C (t 1+t 2) ∧
      history t 2 < C (t 1+t 2) ∧ C (t 1+t 2) < history t 3

set_option maxHeartbeats 4000000 in
theorem source_kind_rows {c : Cell} {t : Point} (h : Source c t) : KindRows (kind c) t := by
  cases c with
  | remaining c =>
      cases c with
      | ascending i =>
          have hh := P4AOriginalRemainingEighthSources.source_common_pos h 17
          change 0 < C (P4AOriginalRemainingEighthSources.selectedSum (.ascending i) t) -
            P4AOriginalRemainingEighthSources.eta -
              (A (P4AOriginalRemainingEighthSources.selectedSum (.ascending i) t) -
                P4AOriginalRemainingEighthSources.eta) at hh
          have he : P4AOriginalRemainingEighthSources.selectedSum (.ascending i) t = t 0+t 7 := by
            unfold P4AOriginalRemainingEighthSources.selectedSum
            simp only [P4AOriginalRemainingEighthSources.selected,
              Finset.sum_insert (by decide : (0 : Fin 8) ∉ ({7} : Finset (Fin 8))),Finset.sum_singleton]
          rw [he] at hh
          change t 0+t 7 < mu
          unfold C A mu at *
          linarith
      | seed =>
          have hh := P4AOriginalRemainingEighthSources.source_common_pos h 17
          change 0 < C (P4AOriginalRemainingEighthSources.selectedSum .seed t) -
            P4AOriginalRemainingEighthSources.eta -
              (A (P4AOriginalRemainingEighthSources.selectedSum .seed t) -
                P4AOriginalRemainingEighthSources.eta) at hh
          have he : P4AOriginalRemainingEighthSources.selectedSum .seed t = t 0+t 7 := by
            unfold P4AOriginalRemainingEighthSources.selectedSum
            simp only [P4AOriginalRemainingEighthSources.selected,
              Finset.sum_insert (by decide : (0 : Fin 8) ∉ ({7} : Finset (Fin 8))),Finset.sum_singleton]
          rw [he] at hh
          change t 0+t 7 < mu
          unfold C A mu at *
          linarith
      | nine i =>
          have hh := P4AOriginalRemainingEighthSources.source_common_pos h 34
          have hh' := (P4AOriginalRemainingEighthSources.source_basic h).2.2.2.2.1
          change mu < t 1+t 2 ∧ ∀ j : Fin 4, history t j < C (t 1+t 2)
          refine ⟨?_,hh'⟩
          dsimp [P4AOriginalRemainingEighthSources.commonSlack,
            P4AOriginalRemainingEighthSources.sideSlack] at hh
          linarith
      | fiftyA => exact remaining_winner_side h
      | fiftyD => exact remaining_winner_side h
      | h5 i =>
          have hh := h ⟨17, by norm_num [P4AOriginalRemainingEighthSources.rowCount]⟩
          have hp := P4AOriginalH5H7SourceDispatch.source_h5_priority h
          change mu < t 1+t 2 ∧ history t 1 < C (t 1+t 2) ∧ C (t 1+t 2) < history t 2
          refine ⟨?_,?_,?_⟩
          · rw [h5_region_coeff i,eval_region23] at hh
            exact sub_pos.mp hh
          · simpa [history,P4AOriginalRemainingEighthSources.history,C,
              P4AOriginalFirstFailureH5H7Literal.H3,P4AOriginalFirstFailureH5H7Literal.D23,
              P4AOriginalFirstFailureH5H7Literal.D,
              div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hp.2.1
          · simpa [history,P4AOriginalRemainingEighthSources.history,C,
              P4AOriginalFirstFailureH5H7Literal.H5,P4AOriginalFirstFailureH5H7Literal.D23,
              P4AOriginalFirstFailureH5H7Literal.D,
              div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hp.2.2
      | h7 i =>
          have hh := h ⟨17, by norm_num [P4AOriginalRemainingEighthSources.rowCount]⟩
          have hp := P4AOriginalH5H7SourceDispatch.source_h7_priority h
          change mu < t 1+t 2 ∧ history t 1 < C (t 1+t 2) ∧
            history t 2 < C (t 1+t 2) ∧ C (t 1+t 2) < history t 3
          refine ⟨?_,?_,?_,?_⟩
          · rw [h7_region_coeff i,eval_region23] at hh
            exact sub_pos.mp hh
          · simpa [history,P4AOriginalRemainingEighthSources.history,C,
              P4AOriginalFirstFailureH5H7Literal.H3,P4AOriginalFirstFailureH5H7Literal.D23,
              P4AOriginalFirstFailureH5H7Literal.D,
              div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hp.2.1
          · simpa [history,P4AOriginalRemainingEighthSources.history,C,
              P4AOriginalFirstFailureH5H7Literal.H5,P4AOriginalFirstFailureH5H7Literal.D23,
              P4AOriginalFirstFailureH5H7Literal.D,
              div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hp.2.2.1
          · simpa [history,P4AOriginalRemainingEighthSources.history,C,
              P4AOriginalFirstFailureH5H7Literal.H7,P4AOriginalFirstFailureH5H7Literal.D23,
              P4AOriginalFirstFailureH5H7Literal.D,
              div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hp.2.2.2
  | descending i =>
      have hs := (OriginalDescendingFifteenExportOwnershipJoin.strictExportedRows_iff_StrictRows i t).mp h
      exact hs.descending
  | ascendingPair i =>
      have hs := (OriginalAscendingThirteenExportOwnershipJoin.strictExportedRows_iff_StrictRows i t).mp h
      exact hs.ascendingThird
  | h3 i =>
      have hs := (P4AOriginalFirstFailureH3SourceSemantics.sourceAffineGuard_iff_StrictH3 i t).mp h
      refine ⟨hs.d23_high,?_⟩
      simpa [history,P4AOriginalRemainingEighthSources.history,C,
        P4AOriginalFirstFailureH3Literal.H3,P4AOriginalFirstFailureH3Literal.D23,
        P4AOriginalFirstFailureH3Literal.D,
        div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs.first_H3_failure

abbrev kindWinner := P4AOriginalFull87OwnershipFiniteData.kindWinner

theorem kindWinner_eq (c : Cell) : kindWinner (kind c) = winner c :=
  P4AOriginalFull87OwnershipFiniteData.kindWinner_eq c

private theorem kind_pair_unique (i j : Fin 9) (t : Point)
    (hw : kindWinner i = kindWinner j) (hi : KindRows i t) (hj : KindRows j t) : i = j := by
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals try norm_num [kindWinner,P4AOriginalFull87OwnershipFiniteData.kindWinner] at hw
  all_goals norm_num [KindRows] at hi hj ⊢
  all_goals exfalso
  all_goals first
    | exact lt_asymm hi hj
    | exact lt_asymm hj hi
    | exact lt_asymm hi hj.1
    | exact lt_asymm hj hi.1
    | exact lt_asymm hi.2 hj.2.1
    | exact lt_asymm hj.2 hi.2.1
    | exact lt_asymm (hi.2 (1 : Fin 4)) hj.2
    | exact lt_asymm (hj.2 (1 : Fin 4)) hi.2
    | exact lt_asymm (hi.2 (2 : Fin 4)) hj.2.2
    | exact lt_asymm (hj.2 (2 : Fin 4)) hi.2.2
    | exact lt_asymm (hi.2 (3 : Fin 4)) hj.2.2.2
    | exact lt_asymm (hj.2 (3 : Fin 4)) hi.2.2.2
    | exact lt_asymm hi.2.2 hj.2.2.1
    | exact lt_asymm hj.2.2 hi.2.2.1

theorem common_source_kind {c d : Cell} {t : Point}
    (hc : Source c t) (hd : Source d t) : kind c = kind d := by
  apply kind_pair_unique _ _ t
  · rw [kindWinner_eq,kindWinner_eq,common_source_winner hc hd]
  · exact source_kind_rows hc
  · exact source_kind_rows hd

theorem same_kind_separator (c d : Cell) (hcd : c ≠ d) (hk : kind c = kind d) :
    ∃ m ∈ Finset.Icc 1 63, m ≠ winner c ∧ m ≠ winner d ∧
      ((m ∈ leftMasks c ∧ m ∉ leftMasks d) ∨
        (m ∈ leftMasks d ∧ m ∉ leftMasks c)) :=
  P4AOriginalFull87OwnershipFiniteData.same_kind_separator c d hcd hk

private theorem planes_incompatible (s R : ℝ) (hR : R ≤ cap)
    (ha : A s < R) (hc : C s < R) : False := by
  dsimp [A,C,cap] at *
  linarith

/-- Full original87 semantic ownership, derived from all original rows. -/
theorem source_owner_unique {c d : Cell} {t : Point}
    (hc : Source c t) (hd : Source d t) : c = d := by
  by_contra hne
  have hw := common_source_winner hc hd
  have hcmp : comparison c t = comparison d t := by
    rw [← source_winner_tent hc,← source_winner_tent hd,hw]
  obtain ⟨m,hm,hmc,hmd,hsep⟩ := same_kind_separator c d hne (common_source_kind hc hd)
  have hpc := source_old_planes hc m hm hmc
  have hpd := source_old_planes hd m hm hmd
  rw [← hcmp] at hpd
  rcases hsep with ⟨hmc',hmd'⟩ | ⟨hmd',hmc'⟩
  · rw [plane,if_pos hmc'] at hpc
    rw [plane,if_neg hmd'] at hpd
    exact planes_incompatible _ _ (source_comparison_le_cap hc) hpc hpd
  · rw [plane,if_neg hmc'] at hpc
    rw [plane,if_pos hmd'] at hpd
    exact planes_incompatible _ _ (source_comparison_le_cap hc) hpd hpc

theorem source_cells_pairwise_disjoint {c d : Cell} (hcd : c ≠ d) :
    Disjoint {t : Point | Source c t} {t : Point | Source d t} := by
  exact Set.disjoint_left.mpr (fun _ hc hd => hcd (source_owner_unique hc hd))

end
end ImbalancedChen.P4AOriginalFull87Ownership
