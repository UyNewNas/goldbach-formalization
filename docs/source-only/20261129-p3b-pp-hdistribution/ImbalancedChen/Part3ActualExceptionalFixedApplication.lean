import ImbalancedChen.Part3ActualExceptionalAverageApplication

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Finset
open scoped BigOperators NNReal
open ExceptionalWeightExtension
open private zero_extension_sum zero_extension_norm from ImbalancedChen.Part3ActualRegularSieveApplication

/-- Apply the registered fixed-level Pascadi A bound to the original finite
frequency support and exceptional level filter, on the identical signed rows. -/
theorem exceptionalFixed_of_full_classical
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CA : ℝ≥0) (δ : ℝ)
    (hAfull : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ L : ℝ, 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
      (∑ v : E z, (max 1 ((z.val : ℝ) / L)) ^ tau (lambda z v) *
        ‖∑ n ∈ classicalSieveInterval L, a n * RE z true v (s * (n : ℤ))‖ ^ 2) ≤
      (CA * ((z.val : ℝ) * L) ^ δ) * (1 + L / (z.val : ℝ)) *
        ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2) :
    ∀ (levels : Finset ℕ+) (z : ℕ+) (s : ℤ),
    s = 1 ∨ s = -1 → ∀ L : ℝ, 1 / 2 ≤ L →
    ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
      (∑ v ∈ (univ : Finset (ExceptionalOn E levels)).filter (fun v => v.1.val.val = z.val),
        (max 1 ((z.val : ℝ) / L)) ^ tau (lambda v.1.val v.2) *
          ‖∑ n ∈ J, b n * RE v.1.val true v.2 (s * (n : ℤ))‖ ^ 2) ≤
      (CA * ((z.val : ℝ) * L) ^ δ) * (1 + L / (z.val : ℝ)) * ∑ n ∈ J, ‖b n‖ ^ 2 := by
  classical
  intro levels z s hs L hL J b hJ
  have hL0 : 0 ≤ L := by linarith
  let f (q : ℕ+) : ℝ := ∑ v : E q,
    (max 1 ((z.val : ℝ) / L)) ^ tau (lambda q v) *
      ‖∑ n ∈ J, b n * RE q true v (s * (n : ℤ))‖ ^ 2
  have hf : 0 ≤ f z := by
    dsimp [f]
    exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (sq_nonneg _)
  have hfixed := hAfull z s hs L hL (fun n => if n ∈ J then b n else 0)
  rw [zero_extension_norm hL0 J b hJ] at hfixed
  have hfull : f z ≤
      (CA * ((z.val : ℝ) * L) ^ δ) * (1 + L / (z.val : ℝ)) * ∑ n ∈ J, ‖b n‖ ^ 2 := by
    convert hfixed using 1
    symm
    unfold f
    apply Finset.sum_congr rfl
    intro v _
    rw [zero_extension_sum hL0 J b hJ]
  have hsplit :
      (∑ v ∈ (univ : Finset (ExceptionalOn E levels)).filter (fun v => v.1.val.val = z.val),
        (max 1 ((z.val : ℝ) / L)) ^ tau (lambda v.1.val v.2) *
          ‖∑ n ∈ J, b n * RE v.1.val true v.2 (s * (n : ℤ))‖ ^ 2) =
      ∑ q ∈ levels.filter (fun q => q.val = z.val), f q := by
    rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
    rw [← Finset.sum_attach levels (fun q => if q.val = z.val then f q else 0)]
    rw [Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q.val.val = z.val
    · simp [hq, f]
    · simp [hq]
  rw [hsplit]
  have hsub : levels.filter (fun q => q.val = z.val) ⊆ {z} := by
    intro q hq
    exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_filter.mp hq).2)
  calc
    _ ≤ ∑ q ∈ ({z} : Finset ℕ+), f q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => by
        rw [Finset.mem_singleton.mp hq]
        exact hf)
    _ = f z := Finset.sum_singleton _ _
    _ ≤ _ := hfull

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
