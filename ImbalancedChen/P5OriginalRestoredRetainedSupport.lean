import ImbalancedChen.P5OriginalStartsOwnCubeRestore
import ImbalancedChen.P2LowerCanonicalRetainedTrace

/-!
F075 retained-path supplier. The rank-four restoring admission itself supplies the full
ordinary lower Rosser predicate. Every later selected prime uses the
same ancestor level, including the odd bypass. No geometric admission
or modulus premise is added to the actual raw-support conclusion.
-/

namespace ImbalancedChen.P5OriginalStartsCommonBetaCount

noncomputable section
open scoped Classical List
open P2LowerFiniteCellRounding P2LowerCanonicalRetainedTrace

private theorem validSelection_append_singleton
    (policy : Bool → List ℕ → Bool) (q : ℕ) (chosen : List ℕ) :
    ∀ (pre : List ℕ) (positive : Bool), positive = evenListLength pre →
      (FirstExitValidSelection policy pre positive (chosen ++ [q]) ↔
        FirstExitValidSelection policy pre positive chosen ∧
          policy (evenListLength (q :: chosen.reverse ++ pre))
            (q :: chosen.reverse ++ pre) = true) := by
  induction chosen with
  | nil =>
      intro pre positive hsign
      simp [FirstExitValidSelection, hsign, evenListLength]
  | cons p ps ih =>
      intro pre positive hsign
      have hsign' : (!positive) = evenListLength (p :: pre) := by
        rw [hsign]
        rfl
      simp only [List.cons_append, FirstExitValidSelection,
        ih (p :: pre) (!positive) hsign', List.reverse_cons,
        List.append_assoc, List.nil_append, and_assoc]

private theorem validSelection_reverse_cons_iff
    (policy : Bool → List ℕ → Bool) (q : ℕ) (pre : List ℕ) :
    FirstExitValidSelection policy [] true (q :: pre).reverse ↔
      FirstExitValidSelection policy [] true pre.reverse ∧
        policy (evenListLength (q :: pre)) (q :: pre) = true := by
  simpa only [List.reverse_cons, List.reverse_reverse, List.append_nil] using
    validSelection_append_singleton policy q pre.reverse [] true rfl

private theorem evenListLength_eq_decide_even (pre : List ℕ) :
    evenListLength pre = decide (Even pre.length) := by
  induction pre with
  | nil => simp [evenListLength]
  | cons p pre ih =>
      simp only [evenListLength, ih, List.length_cons, Nat.even_add_one, decide_not]

/-- A retained history either follows the same old path without an active
fourth-ancestor flag, or satisfies the full lower predicate at exactly
the level frozen by that ancestor. The odd step is included. -/
theorem restored_valid_history_cases
    (old pick : List ℕ → Bool) (Q : List ℕ → ℝ) (pre : List ℕ) :
    (∀ p ∈ pre, p.Prime) → pre.Pairwise (· < ·) →
    FirstExitValidSelection (evenFirstExitPolicy (restoredStartRetain old pick Q))
      [] true pre.reverse →
    (FirstExitValidSelection (evenFirstExitPolicy old) [] true pre.reverse ∧
        (pre.length < 4 ∨ restoreFlag old pick (rosserAncestor 4 pre) ≠ true)) ∨
      (4 ≤ pre.length ∧ restoreFlag old pick (rosserAncestor 4 pre) = true ∧
        ordinaryRosserPrefixAdmissible true (Q (rosserAncestor 4 pre)) pre) := by
  induction pre with
  | nil =>
      intro _ _ _
      exact Or.inl ⟨trivial, Or.inl (by simp)⟩
  | cons q pre ih =>
      intro hprime hsort hvalid
      obtain ⟨hvalidPre, htest⟩ :=
        (validSelection_reverse_cons_iff
          (evenFirstExitPolicy (restoredStartRetain old pick Q)) q pre).mp hvalid
      have hprimePre : ∀ p ∈ pre, p.Prime :=
        fun p hp => hprime p (List.mem_cons_of_mem q hp)
      have hi := ih hprimePre (List.pairwise_cons.mp hsort).2 hvalidPre
      by_cases hlen : 4 ≤ (q :: pre).length
      · have htest' : restoreContinuation old pick Q
            (evenListLength (q :: pre)) (q :: pre) = true := by
          rw [restoredStart_policy_eq] at htest
          simpa only [firstExitDepthSplicePolicy,
            if_neg (show ¬ (q :: pre).length ≤ 3 by omega)] using htest
        by_cases hf : restoreFlag old pick (rosserAncestor 4 (q :: pre)) = true
        · right
          refine ⟨hlen, hf, ?_⟩
          have hpass : ordinaryParityRosserPolicy true
              (Q (rosserAncestor 4 (q :: pre)))
              (evenListLength (q :: pre)) (q :: pre) = true := by
            simpa only [restoreContinuation, hf, if_true,
              frozenParityRosserPolicy, ancestorFrozenPolicy] using htest'
          by_cases hprelen : 4 ≤ pre.length
          · have ha := rosserAncestor_cons 4 q pre hprelen
            have hpre : ordinaryRosserPrefixAdmissible true
                (Q (rosserAncestor 4 pre)) pre := by
              rcases hi with hold | hrest
              · rcases hold.2 with hshort | hnot
                · omega
                · exact False.elim (hnot (by simpa only [ha] using hf))
              · exact hrest.2.2
            have hne : pre ≠ [] := by
              intro he
              simp only [he, List.length_nil] at hprelen
              omega
            obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil pre hne
            have hprod : 0 < pre.prod := by
              apply Nat.pos_of_ne_zero
              apply List.prod_ne_zero
              intro hz
              exact (hprimePre 0 hz).ne_zero rfl
            have hqP : q < pre.prod :=
              ((List.pairwise_cons.mp hsort).1 p hp).trans_le
                (Nat.le_of_dvd hprod (List.dvd_prod hp))
            have hqR : (q : ℝ) < Q (rosserAncestor 4 pre) := by
              have hqP' : (q : ℝ) < (pre.prod : ℝ) := by exact_mod_cast hqP
              exact hqP'.trans hpre.1
            have hfull := ordinaryParityRosserPolicy_eq_full_on_valid_prefix true
              (Q (rosserAncestor 4 pre)) pre (evenListLength pre) q hpre rfl
              (hprime q (List.mem_cons_self)) (fun _ => hqR) hsort
            have hpass' : ordinaryParityRosserPolicy true
                (Q (rosserAncestor 4 pre)) (!(evenListLength pre)) (q :: pre) = true := by
              simpa only [ha, evenListLength] using hpass
            rw [hfull] at hpass'
            have hadm : ordinaryRosserPrefixAdmissible true
                (Q (rosserAncestor 4 pre)) (q :: pre) := of_decide_eq_true hpass'
            simpa only [ha] using hadm
          · have hfour : (q :: pre).length = 4 := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have hpositive : evenListLength (q :: pre) = true := by
              rw [evenListLength_eq_decide_even, hfour]
              decide
            simpa only [hpositive, ordinaryParityRosserPolicy, if_true,
              evenFirstExitPolicy, Bool.not_true, Bool.false_or,
              decide_eq_true_eq] using hpass
        · left
          have hold : FirstExitValidSelection (evenFirstExitPolicy old)
              [] true pre.reverse := by
            rcases hi with hold | hrest
            · exact hold.1
            · exact False.elim (hf (by
                simpa only [rosserAncestor_cons 4 q pre hrest.1] using hrest.2.1))
          refine ⟨(validSelection_reverse_cons_iff
            (evenFirstExitPolicy old) q pre).mpr ⟨hold, ?_⟩, Or.inr hf⟩
          simpa only [restoreContinuation, hf, Bool.false_eq_true, if_false] using htest'
      · left
        have hold : FirstExitValidSelection (evenFirstExitPolicy old)
            [] true pre.reverse := by
          rcases hi with hold | hrest
          · exact hold.1
          · have hh := hrest.1
            simp only [List.length_cons] at hlen
            omega
        refine ⟨(validSelection_reverse_cons_iff
          (evenFirstExitPolicy old) q pre).mpr ⟨hold, ?_⟩, Or.inl (by omega)⟩
        simpa only [evenFirstExitPolicy, restoredStartRetain, if_neg hlen] using htest

/-- The literal restored raw support has the claimed dichotomy on its
unique actual prime history. No replacement policy or chosen ordering
is supplied as an assumption. -/
theorem restored_raw_support_cases
    (old pick : List ℕ → Bool) (Q : List ℕ → ℝ)
    (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ rawSupport (restoredStartRetain old pick Q) N cap w z) :
    d ∈ rawSupport old N cap w z ∨
      (4 ≤ d.primeFactorsList.length ∧
        restoreFlag old pick (rosserAncestor 4 d.primeFactorsList) = true ∧
        ordinaryRosserPrefixAdmissible true
          (Q (rosserAncestor 4 d.primeFactorsList)) d.primeFactorsList) := by
  obtain ⟨chosen, hsub, hvalid, hprod⟩ :=
    (mem_firstExitRetainedModuli_iff_validSelection
      (evenFirstExitPolicy (restoredStartRetain old pick Q))
      (roughPrimeUniverse N cap w z) d).mp hd
  have hprime : ∀ p ∈ chosen.reverse, p.Prime :=
    fun p hp => mem_roughPrimeUniverse_prime (hsub.subset (List.mem_reverse.mp hp))
  have hsort : chosen.reverse.Pairwise (· < ·) := by
    simpa only [List.pairwise_reverse] using
      (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsub
  have hvalid' : FirstExitValidSelection
      (evenFirstExitPolicy (restoredStartRetain old pick Q))
      [] true chosen.reverse.reverse := by simpa only [List.reverse_reverse] using hvalid
  rcases restored_valid_history_cases old pick Q chosen.reverse hprime hsort hvalid'
    with hold | hrest
  · left
    apply (mem_firstExitRetainedModuli_iff_validSelection
      (evenFirstExitPolicy old) (roughPrimeUniverse N cap w z) d).mpr
    exact ⟨chosen, hsub, by simpa only [List.reverse_reverse] using hold.1, hprod⟩
  · right
    have hc := actual_chosen_eq_canonical N cap w z chosen hsub hprod
    simpa only [hc, List.reverse_reverse] using hrest

/-- The restored branch's actual modulus is strictly below its own
unchanged ancestor level; this includes odd terminal histories. -/
theorem restored_raw_modulus_cases
    (old pick : List ℕ → Bool) (Q : List ℕ → ℝ)
    (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ rawSupport (restoredStartRetain old pick Q) N cap w z) :
    d ∈ rawSupport old N cap w z ∨
      (d : ℝ) < Q (rosserAncestor 4 d.primeFactorsList) := by
  rcases restored_raw_support_cases old pick Q N cap w z hd with hold | hrest
  · exact Or.inl hold
  · right
    have hsquare := fixedEvenRoughSupport_squarefree
      (restoredStartRetain old pick Q) N cap w z hd
    have hprod : d.primeFactorsList.prod = d := Nat.prod_primeFactorsList hsquare.ne_zero
    simpa only [hprod] using hrest.2.2.1

end
end ImbalancedChen.P5OriginalStartsCommonBetaCount
