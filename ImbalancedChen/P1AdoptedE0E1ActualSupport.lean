import ImbalancedChen.P1AdoptedE0E1Geometry
import ImbalancedChen.CurrentChenPairedDeletion

/-! Arithmetic specialization of the unchanged adopted E0/E1 geometry. -/
namespace ImbalancedChen.Certificates.PairedV2.FullMask.P1E0E1

open Set
open scoped BigOperators

/-- Literal prime values are increasing; outer coordinates are (larger,smaller). -/
noncomputable def primePairCoordinates (N : ℝ) (p : ℕ × ℕ) : ℝ × ℝ :=
  (Real.log (p.2 : ℝ) / Real.log N, Real.log (p.1 : ℝ) / Real.log N)

def deletionMask (N : ℝ) (p : ℕ × ℕ) : Prop := primePairCoordinates N p ∈ pairRegion

def e0DeletionMask (N : ℝ) (p : ℕ × ℕ) : Prop := primePairCoordinates N p ∈ e0PairRegion

def e1DeletionMask (N : ℝ) (p : ℕ × ℕ) : Prop := primePairCoordinates N p ∈ e1PairRegion

theorem deletionMask_iff (N : ℝ) (p : ℕ × ℕ) :
    deletionMask N p ↔ e0DeletionMask N p ∨ e1DeletionMask N p := by
  change primePairCoordinates N p ∈ pairRegion ↔
    primePairCoordinates N p ∈ e0PairRegion ∪ e1PairRegion
  rw [pair_region_union]

theorem deletionMasks_disjoint (N : ℝ) (p : ℕ × ℕ) :
    ¬ (e0DeletionMask N p ∧ e1DeletionMask N p) := by
  intro h
  exact Set.disjoint_left.mp pair_regions_disjoint h.1 h.2

/-- Pointwise support: there is a unique actual adopted grid rectangle. -/
theorem deletionMask_unique_owner (N : ℝ) (p : ℕ × ℕ) :
    deletionMask N p ↔ ∃! r : Row, primePairCoordinates N p ∈ pairCell r := by
  exact pair_region_unique_owner _

theorem deletion_indicator_split (N : ℝ) (p : ℕ × ℕ) (f : (ℕ × ℕ) → ℝ) :
    {q | deletionMask N q}.indicator f p =
      {q | e0DeletionMask N q}.indicator f p +
        {q | e1DeletionMask N q}.indicator f p := by
  classical
  by_cases h0 : e0DeletionMask N p
  · have h1 : ¬ e1DeletionMask N p := fun h => deletionMasks_disjoint N p ⟨h0, h⟩
    have h : deletionMask N p := (deletionMask_iff N p).2 (Or.inl h0)
    simp [h, h0, h1]
  · by_cases h1 : e1DeletionMask N p
    · have h : deletionMask N p := (deletionMask_iff N p).2 (Or.inr h1)
      simp [h, h0, h1]
    · have h : ¬ deletionMask N p := fun h => Or.elim ((deletionMask_iff N p).1 h) h0 h1
      simp [h, h0, h1]

open scoped Classical in
set_option maxRecDepth 4096 in
/-- Exact pointwise row assembly on arithmetic supports. No almost-everywhere
boundary replacement, integral estimate, or geometric coverage assumption is used. -/
theorem deletion_indicator_eq_sum_rows (N : ℝ) (p : ℕ × ℕ) (f : (ℕ × ℕ) → ℝ) :
    {q | deletionMask N q}.indicator f p =
      ∑ r : Row, if primePairCoordinates N p ∈ pairCell r then f p else 0 := by
  classical
  by_cases h : deletionMask N p
  · obtain ⟨r, hr, huniq⟩ := (deletionMask_unique_owner N p).1 h
    rw [Set.indicator_of_mem (show p ∈ {q | deletionMask N q} from h)]
    symm
    calc
      (∑ s : Row, if primePairCoordinates N p ∈ pairCell s then f p else 0) =
          (if primePairCoordinates N p ∈ pairCell r then f p else 0) := by
        refine Finset.sum_eq_single_of_mem r (Finset.mem_univ r) ?_
        intro s _ hsr
        have hs : primePairCoordinates N p ∉ pairCell s := fun hs => hsr (huniq s hs)
        exact if_neg hs
      _ = f p := if_pos hr
  · rw [Set.indicator_of_notMem (show p ∉ {q | deletionMask N q} from h)]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hr : primePairCoordinates N p ∉ pairCell r := by
      intro hr
      exact h ⟨r, hr⟩
    exact if_neg hr

/-- Actual Y6 support uses this same literal outer-pair mask. -/
theorem selectedY6_support (n : ℕ) (A H D N : ℝ) (p : ℕ × ℕ) :
    p ∈ chenY6SelectedTuples n A H D (deletionMask N) ↔
      p ∈ chenY6Tuples n A H D ∧
        ∃! r : Row, primePairCoordinates N p ∈ pairCell r := by
  rw [mem_chenY6SelectedTuples, deletionMask_unique_owner]

/-- Actual Y11 support applies precisely the same mask to the last pair. -/
theorem selectedY11_support (n : ℕ) (A H D N : ℝ)
    (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    p ∈ chenY11SelectedTuples n A H D (deletionMask N) ↔
      p ∈ chenY11FullTuples n A H D ∧
        ∃! r : Row, primePairCoordinates N p.2 ∈ pairCell r := by
  rw [mem_chenY11SelectedTuples, deletionMask_unique_owner]

theorem selectedY6_union (n : ℕ) (A H D N : ℝ) :
    chenY6SelectedTuples n A H D (deletionMask N) =
      chenY6SelectedTuples n A H D (e0DeletionMask N) ∪
        chenY6SelectedTuples n A H D (e1DeletionMask N) := by
  classical
  ext p
  simp only [mem_chenY6SelectedTuples, Finset.mem_union, deletionMask_iff]
  constructor
  · rintro ⟨hp, h0 | h1⟩
    · exact Or.inl ⟨hp, h0⟩
    · exact Or.inr ⟨hp, h1⟩
  · rintro (⟨hp, h0⟩ | ⟨hp, h1⟩)
    · exact ⟨hp, Or.inl h0⟩
    · exact ⟨hp, Or.inr h1⟩

theorem selectedY11_union (n : ℕ) (A H D N : ℝ) :
    chenY11SelectedTuples n A H D (deletionMask N) =
      chenY11SelectedTuples n A H D (e0DeletionMask N) ∪
        chenY11SelectedTuples n A H D (e1DeletionMask N) := by
  classical
  ext p
  simp only [mem_chenY11SelectedTuples, Finset.mem_union, deletionMask_iff]
  constructor
  · rintro ⟨hp, h0 | h1⟩
    · exact Or.inl ⟨hp, h0⟩
    · exact Or.inr ⟨hp, h1⟩
  · rintro (⟨hp, h0⟩ | ⟨hp, h1⟩)
    · exact ⟨hp, Or.inl h0⟩
    · exact ⟨hp, Or.inr h1⟩

theorem selectedY6_disjoint (n : ℕ) (A H D N : ℝ) :
    Disjoint (chenY6SelectedTuples n A H D (e0DeletionMask N))
      (chenY6SelectedTuples n A H D (e1DeletionMask N)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p h0 h1
  exact deletionMasks_disjoint N p
    ⟨(mem_chenY6SelectedTuples.mp h0).2, (mem_chenY6SelectedTuples.mp h1).2⟩

theorem selectedY11_disjoint (n : ℕ) (A H D N : ℝ) :
    Disjoint (chenY11SelectedTuples n A H D (e0DeletionMask N))
      (chenY11SelectedTuples n A H D (e1DeletionMask N)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p h0 h1
  exact deletionMasks_disjoint N p.2
    ⟨(mem_chenY11SelectedTuples.mp h0).2, (mem_chenY11SelectedTuples.mp h1).2⟩

theorem selectedY6_count_split (n : ℕ) (A H D N : ℝ) :
    chenY6Selected n A H D (deletionMask N) =
      chenY6Selected n A H D (e0DeletionMask N) +
        chenY6Selected n A H D (e1DeletionMask N) := by
  classical
  unfold chenY6Selected
  rw [selectedY6_union, Finset.card_union_of_disjoint (selectedY6_disjoint n A H D N)]

theorem selectedY11_count_split (n : ℕ) (A H D N : ℝ) :
    chenY11Selected n A H D (deletionMask N) =
      chenY11Selected n A H D (e0DeletionMask N) +
        chenY11Selected n A H D (e1DeletionMask N) := by
  classical
  unfold chenY11Selected
  rw [selectedY11_union, Finset.card_union_of_disjoint (selectedY11_disjoint n A H D N)]

/-- The concrete adopted arithmetic mask instantiates the existing pointwise theorem. -/
theorem currentPairedWeight_le_four_indicator {n : ℕ} {N : ℝ}
    (hN : 1 ≤ N) (hn : Squarefree n) (hnN : (n : ℝ) ≤ N) :
    currentChenPairedWeight n N (deletionMask N) ≤ if ArithmeticFunction.cardFactors n ≤ 2 then 4 else 0 := by
  exact currentChenPairedWeight_le_four_indicator hN hn hnN (deletionMask N)

end ImbalancedChen.Certificates.PairedV2.FullMask.P1E0E1
