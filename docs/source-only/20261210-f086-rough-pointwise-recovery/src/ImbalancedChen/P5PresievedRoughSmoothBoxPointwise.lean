import ImbalancedChen.P5PresievedRoughGateMeshReserve
import ImbalancedChen.P5ZU1011CompactLogIntervalSmoothing

/-! Exact pointwise prefix of the historical rough smooth atoms. The original smoothness and full derivative-budget proofs remain in the untouched historical source. For isolated reuse, do not coimport the original complete module with this prefix. -/
namespace ImbalancedChen.P5Z.PresievedRoughSmoothBoxAtoms
noncomputable section
open Set Classical
open scoped BigOperators
open PresievedRoughGateMeshReserve
open U1011CompactLogIntervalSmoothing

def atom {r : ℕ} (inner : Bool) (δ a b : ℝ) (n : ℕ) (j : Grid r n) (v : Fin r → ℝ) : ℝ :=
  ∏ i : Fin r, weight inner δ (logPrimeMeshLo a b n j i) (logPrimeMeshHi a b n j i) (v i)

def literalAtom {r : ℕ} (a b : ℝ) (n : ℕ) (j : Grid r n) (v : Fin r → ℝ) : ℝ :=
  ∏ i : Fin r, literal (logPrimeMeshLo a b n j i) (logPrimeMeshHi a b n j i) (v i)

def cover {r : ℕ} (inner : Bool) (δ a b : ℝ) {n : ℕ} (J : Finset (Grid r n)) (v : Fin r → ℝ) : ℝ :=
  ∑ j ∈ J, atom inner δ a b n j v

def literalCover {r : ℕ} (a b : ℝ) {n : ℕ} (J : Finset (Grid r n)) (v : Fin r → ℝ) : ℝ :=
  ∑ j ∈ J, literalAtom a b n j v

def faceReserve {r : ℕ} (inner : Bool) (δ a b : ℝ) {n : ℕ}
    (J : Finset (Grid r n)) (v : Fin r → ℝ) : Prop :=
  ∃ j ∈ J, ∃ i : Fin r,
    if inner then innerReserve δ (logPrimeMeshLo a b n j i) (logPrimeMeshHi a b n j i) (v i)
    else outerReserve δ (logPrimeMeshLo a b n j i) (logPrimeMeshHi a b n j i) (v i)

theorem atom_bounds {r : ℕ} (inner : Bool) (δ a b : ℝ) (n : ℕ) (j : Grid r n) (v : Fin r → ℝ) :
    0 ≤ atom inner δ a b n j v ∧ atom inner δ a b n j v ≤ 1 := by
  refine ⟨Finset.prod_nonneg (fun i hi => (bounds inner δ _ _ _).1), ?_⟩
  exact (Finset.prod_le_prod (fun i hi => (bounds inner δ _ _ _).1)
    (fun i hi => (bounds inner δ _ _ _).2)).trans_eq (by simp)

theorem literalAtom_eq_indicator {r n : ℕ} (a b : ℝ) (j : Grid r n) (v : Fin r → ℝ) :
    literalAtom a b n j v = if v ∈ cell a b n j then 1 else 0 := by
  by_cases hv : v ∈ cell a b n j
  · have h := mem_logPrimeMeshCell.mp hv
    simp [literalAtom, literal, h, hv]
  · rw [if_neg hv]
    have hi : ∃ i : Fin r, ¬ (logPrimeMeshLo a b n j i ≤ v i ∧ v i < logPrimeMeshHi a b n j i) := by
      by_contra h
      push_neg at h
      exact hv (mem_logPrimeMeshCell.mpr h)
    obtain ⟨i, hi⟩ := hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [literal, hi]

theorem inner_le_literal {r n : ℕ} {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) (j : Grid r n) (v : Fin r → ℝ) :
    atom true δ a b n j v ≤ literalAtom a b n j v :=
  Finset.prod_le_prod (fun i hi => (bounds true δ _ _ _).1)
    (fun i hi => U1011CompactLogIntervalSmoothing.inner_le_literal hδ _ _ _)

theorem literal_le_outer {r n : ℕ} {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) (j : Grid r n) (v : Fin r → ℝ) :
    literalAtom a b n j v ≤ atom false δ a b n j v := by
  apply Finset.prod_le_prod
  · intro i hi
    unfold literal
    split_ifs <;> norm_num
  · intro i hi
    exact U1011CompactLogIntervalSmoothing.literal_le_outer hδ _ _ _

theorem cover_sandwich {r n : ℕ} {δ : ℝ} (hδ : 0 < δ) (a b : ℝ)
    (J : Finset (Grid r n)) (v : Fin r → ℝ) :
    cover true δ a b J v ≤ literalCover a b J v ∧ literalCover a b J v ≤ cover false δ a b J v :=
  ⟨Finset.sum_le_sum (fun j hj => inner_le_literal hδ a b j v),
    Finset.sum_le_sum (fun j hj => literal_le_outer hδ a b j v)⟩

theorem cover_error_face {r n : ℕ} {δ : ℝ} (hδ : 0 < δ) (inner : Bool) (a b : ℝ)
    (J : Finset (Grid r n)) (v : Fin r → ℝ)
    (he : cover inner δ a b J v - literalCover a b J v ≠ 0) : faceReserve inner δ a b J v := by
  by_contra hn
  apply he
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.prod_congr rfl
  intro i hi
  have hnot : ¬ (if inner then innerReserve δ (logPrimeMeshLo a b n j i) (logPrimeMeshHi a b n j i) (v i)
    else outerReserve δ (logPrimeMeshLo a b n j i) (logPrimeMeshHi a b n j i) (v i)) :=
      fun h => hn ⟨j, hj, i, h⟩
  cases inner with
  | false =>
    apply eq_of_sub_eq_zero
    by_contra h
    exact hnot (outer_error_support hδ h)
  | true =>
    apply Eq.symm
    apply eq_of_sub_eq_zero
    by_contra h
    exact hnot (inner_error_support hδ h)

/-- Exact native original-prime substitution: this is a separated weight
in the original slot primes at complete scale N, including rough rank0. -/
theorem native_atom_separated {r : ℕ} (inner : Bool) (δ a b : ℝ) (n N : ℕ)
    (j : Grid r n) (p : Fin r → ℕ) :
    atom inner δ a b n j (actualPrimeTupleLog N p) =
      ∏ i : Fin r, weight inner δ (logPrimeMeshLo a b n j i) (logPrimeMeshHi a b n j i)
        (Real.log (p i : ℝ) / Real.log (N : ℝ)) := rfl

end
end ImbalancedChen.P5Z.PresievedRoughSmoothBoxAtoms
