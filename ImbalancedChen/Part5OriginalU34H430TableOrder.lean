import ImbalancedChen.Part5UpperTableLookup
import ImbalancedChen.Part5AdoptedUpperTableData
import Mathlib.Tactic

/-!
# H248/H430 original upper-table order, kernel-checked

The 200 literal integers and the seam convention are exactly the imported
original arrays. This only proves pointwise table monotonicity. It does NOT
prove the numerical integral saving, selected-history table-feedback
soundness, U3/U4 prime counting, or the P5.6 h34 analytic supplier.

The table is clamped at s = 2 by upperRoot; the knot uses the minimum
of adjacent closed-cell values. No interpolation is introduced.
-/

namespace ImbalancedChen.Part5UpperTables

open Set Part5OriginalUpsilon5CausalDictionary

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- All 200 original H430 stored upper table numerators exceed H248. -/
theorem H248Numerators_lt_H430Numerators :
    ∀ i : Fin 200, H248Numerators i < H430Numerators i := by
  decide

private theorem floorValue_mono
    {A B : Fin 200 → ℤ} (h : ∀ i, A i ≤ B i) (i : Fin 200) :
    floorValue A i ≤ floorValue B i := by
  have hi : (A i : ℝ) ≤ (B i : ℝ) := by exact_mod_cast h i
  exact div_le_div_of_nonneg_right hi (by positivity)

private theorem floorKnotValue_mono
    {A B : Fin 200 → ℤ} (h : ∀ i, A i ≤ B i) (j : Fin 201) :
    floorKnotValue A j ≤ floorKnotValue B j := by
  by_cases h0 : j.val = 0
  · simpa [floorKnotValue, h0] using floorValue_mono h (0 : Fin 200)
  by_cases hlast : j.val = 200
  · simpa [floorKnotValue, h0, hlast] using floorValue_mono h (199 : Fin 200)
  · have hprev : j.val - 1 < 200 := by omega
    have hcurr : j.val < 200 := by omega
    have hleft := floorValue_mono h (⟨j.val - 1, hprev⟩ : Fin 200)
    have hright := floorValue_mono h (⟨j.val, hcurr⟩ : Fin 200)
    simpa [floorKnotValue, h0, hlast] using (min_le_min hleft hright)

private theorem floorAtomValue_mono
    {A B : Fin 200 → ℤ} (h : ∀ i, A i ≤ B i)
    (atom : FloorAtom) :
    floorAtomValue A atom ≤ floorAtomValue B atom := by
  cases atom with
  | inl i => exact floorValue_mono h i
  | inr j => exact floorKnotValue_mono h j

/-- The finite-atom table lookup respects a pointwise bound on numerators,
including singleton knot atoms and the zero extension outside [1,5]. -/
theorem upperFloor_mono_of_numerators_le
    {A B : Fin 200 → ℤ} (h : ∀ i, A i ≤ B i) (s : ℝ) :
    upperFloor A s ≤ upperFloor B s := by
  unfold upperFloor
  apply Finset.sum_le_sum
  intro atom _
  by_cases hs : s ∈ upperAtomSet atom
  · simpa only [indicator_of_mem hs] using floorAtomValue_mono h atom
  · simp only [indicator_of_not_mem hs]

/-- Exact monotonicity of the two original H tables on all real arguments. -/
theorem H248_le_H430 (s : ℝ) : H248 s ≤ H430 s := by
  exact upperFloor_mono_of_numerators_le
    (fun i => (H248Numerators_lt_H430Numerators i).le) s

/-- The same pointwise order after the original max-two root clamp. -/
theorem H248_upperRoot_le_H430_upperRoot (s : ℝ) :
    upperRoot H248Numerators s ≤ upperRoot H430Numerators s := by
  exact upperFloor_mono_of_numerators_le
    (fun i => (H248Numerators_lt_H430Numerators i).le) (max 2 s)

end ImbalancedChen.Part5UpperTables
