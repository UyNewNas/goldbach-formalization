import ImbalancedChen.P2OriginalPairRootRoughProducer
import ImbalancedChen.P2EnhancedLowerPhysicalNode

/-!
# Cap and accepted-word support of the actual finite run

An accepted run preserves the original modulus bound and certifies every
square in its appended word. The incoming marked root pays the first
square and the retained even cubes pay all subsequent odd squares.
-/

namespace ImbalancedChen.P2ActualPairPlanRawSupport

noncomputable section
open scoped Classical BigOperators
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open P2EnhancedLowerPhysicalNode (SquareGates)

/-- A local finite cap check; it supplies no retained-modulus bound. -/
def PlanCeiling {depth mesh : ℕ} (P : CapPlan depth mesh) (nu : ℝ) : Prop :=
  ∀ rank code incoming, incoming ≤ nu → (P.choose rank code).freeze incoming ≤ nu

theorem step_cap_le {depth mesh : ℕ} (P : CapPlan depth mesh) (nu : ℝ)
    (hP : PlanCeiling P nu) (a b : ℝ) (H : Trace) (x : ℝ)
    (hcap : H.cap ≤ nu) : (step P a b H x).cap ≤ nu := by
  change (planChoice P a b (H.word ++ [x])).freeze H.cap ≤ nu
  unfold planChoice
  split_ifs
  · unfold incomingChoice
    exact hP _ _ _ hcap
  · exact hcap

theorem run_cap_le {depth mesh : ℕ} (P : CapPlan depth mesh) (nu : ℝ)
    (hP : PlanCeiling P nu) (a b : ℝ) (H : Trace) (xs : List ℝ)
    (hcap : H.cap ≤ nu) : (run P a b H xs).cap ≤ nu := by
  induction xs generalizing H with
  | nil => exact hcap
  | cons x xs ih =>
      exact ih (step P a b H x) (step_cap_le P nu hP a b H x hcap)

/-- An accepted even cube pays its own square and, by decreasing order,
the next odd square. The marked root pays the first appended square. -/
theorem accepted_run_sum_le_and_squares {depth mesh : ℕ} (P : CapPlan depth mesh)
    (nu : ℝ) (hP : PlanCeiling P nu) (a b : ℝ) (xs : List ℝ) :
    ∀ (H : Trace) (ceiling : ℝ), 0 < H.word.length → H.cap ≤ nu →
      H.word.sum ≤ nu →
      (H.word.length % 2 = 0 → H.word.sum + 2 * ceiling ≤ nu) →
      (H.word.length % 2 = 0 → ∀ x ∈ xs, x ≤ ceiling) →
      xs.Pairwise (· ≥ ·) → (∀ x ∈ xs, 0 ≤ x) →
      (run P a b H xs).accepted = true →
      (run P a b H xs).word.sum ≤ nu ∧ SquareGates nu H.word.sum xs := by
  induction xs with
  | nil =>
      intro H _ _ _ hsum _ _ _ _ _
      exact ⟨hsum, trivial⟩
  | cons x xs ih =>
      intro H ceiling hlen hcap hsum hcarry hceil hsort hnonneg haccept
      have hacc : (step P a b H x).accepted = true :=
        P2LowerIntegerRetainedSupport.run_accepted_incoming P a b _ _ haccept
      have hadm := ((step_accepted_iff P a b H x).mp hacc).2
      have hx0 := hnonneg x (List.mem_cons_self (a := x) (l := xs))
      have hcube (he : (H.word.length + 1) % 2 = 0) :
          H.word.sum + 3 * x < H.cap := by
        have hn : H.word.length ≠ 0 := by omega
        simpa only [admission, if_neg hn, if_pos he] using hadm
      have hword : (step P a b H x).word.sum = H.word.sum + x := by
        simp only [step, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      have hsquare : H.word.sum + 2 * x ≤ nu := by
        by_cases he : (H.word.length + 1) % 2 = 0
        · linarith [hcube he]
        · have hprev : H.word.length % 2 = 0 := by omega
          have hc := hcarry hprev
          have hx := hceil hprev x (List.mem_cons_self (a := x) (l := xs))
          linarith
      have hnextsum : (step P a b H x).word.sum ≤ nu := by
        rw [hword]
        linarith only [hx0, hsquare]
      have hnextcarry : (step P a b H x).word.length % 2 = 0 →
          (step P a b H x).word.sum + 2 * x ≤ nu := by
        intro he
        have he' : (H.word.length + 1) % 2 = 0 := by
          simpa only [step, List.length_append, List.length_singleton] using he
        rw [hword]
        linarith [hcube he']
      have hnextceil : (step P a b H x).word.length % 2 = 0 →
          ∀ y ∈ xs, y ≤ x := by
        intro _ y hy
        exact (List.pairwise_cons.mp hsort).1 y hy
      have hnextlen : 0 < (step P a b H x).word.length := by
        simp only [step, List.length_append, List.length_singleton]
        omega
      obtain ⟨hfinal, hrest⟩ := ih (step P a b H x) x hnextlen
        (step_cap_le P nu hP a b H x hcap) hnextsum hnextcarry hnextceil
        (List.pairwise_cons.mp hsort).2
        (fun y hy => hnonneg y (List.mem_cons_of_mem x hy)) haccept
      rw [hword] at hrest
      exact ⟨hfinal, hsquare, hrest⟩

theorem accepted_run_sum_le {depth mesh : ℕ} (P : CapPlan depth mesh)
    (nu : ℝ) (hP : PlanCeiling P nu) (a b : ℝ) (xs : List ℝ)
    (H : Trace) (ceiling : ℝ) (hlen : 0 < H.word.length) (hcap : H.cap ≤ nu)
    (hsum : H.word.sum ≤ nu)
    (hcarry : H.word.length % 2 = 0 → H.word.sum + 2 * ceiling ≤ nu)
    (hceil : H.word.length % 2 = 0 → ∀ x ∈ xs, x ≤ ceiling)
    (hsort : xs.Pairwise (· ≥ ·)) (hzero : ∀ x ∈ xs, 0 ≤ x)
    (haccepted : (run P a b H xs).accepted = true) : (run P a b H xs).word.sum ≤ nu :=
  (accepted_run_sum_le_and_squares P nu hP a b xs H ceiling hlen hcap hsum hcarry hceil
    hsort hzero haccepted).1

end
end ImbalancedChen.P2ActualPairPlanRawSupport
