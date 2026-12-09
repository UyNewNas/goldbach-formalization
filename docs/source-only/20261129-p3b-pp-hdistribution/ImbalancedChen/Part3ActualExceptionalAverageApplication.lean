import ImbalancedChen.Part3ActualRegularSieveApplication

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Finset
open scoped BigOperators NNReal
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly (phaseAt)
open private mem_classicalSieveInterval from ImbalancedChen.Part3ActualRegularSieveApplication

/-- Complete positive integral level interval in Pascadi J. -/
def classicalExceptionalLevels (Q : ℝ) : Finset ℕ+ :=
  (classicalSieveInterval Q).attach.map
    ⟨fun q : ↥(classicalSieveInterval Q) => ⟨q.val, lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp q.property).1⟩,
      fun _a _b h => Subtype.ext (congrArg PNat.val h)⟩

private theorem mem_classicalExceptionalLevels {Q : ℝ} (hQ : 0 ≤ Q) (z : ℕ+) :
    z ∈ classicalExceptionalLevels Q ↔ (z.val : ℝ) ∈ Set.Ioc Q (2*Q) := by
  rw [← mem_classicalSieveInterval hQ z.val]
  unfold classicalExceptionalLevels
  constructor
  · intro hz
    obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hz
    have he : q.val = z.val := congrArg PNat.val hq
    exact he ▸ q.property
  · intro hz
    apply Finset.mem_map.mpr
    exact ⟨⟨z.val, hz⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

/-- Restrict the published full-level Theorem J energy to the finite actual
level set used by the original F041 consumer. The classical estimate itself
remains explicit, on the same exceptional labels and infinity rows. -/
theorem exceptionalAverage_of_full_classical
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CJ : ℝ≥0) (δ : ℝ)
    (hJfull : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
        ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^δ)*N*(N+Q)) :
    ∀ (levels : Finset ℕ+) (J : Finset ℕ) (N Q ω : ℝ),
      1/2 ≤ N → 1/2 ≤ Q →
      (∀ m : ℕ, m ∈ J ↔ (m : ℝ) ∈ Set.Ioc N (2*N)) →
      levelEnergy J ω (threshold N Q)
        (fun v : ExceptionalOn E levels => tau (lambda v.1.val v.2))
        (fun v n => RE v.1.val false v.2 (n : ℤ)) (fun v => v.1.val.val) Q
          ≤ (CJ * (Q*N)^δ)*N*(N+Q) := by
  classical
  intro levels J N Q ω hN hQ hsupp
  have hN0 : 0 ≤ N := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hNpos : 0 < N := by linarith
  have heq : J = classicalSieveInterval N := by
    ext m
    rw [hsupp, mem_classicalSieveInterval hN0]
  subst J
  let f (z : ℕ+) : ℝ := ∑ v : E z,
    (threshold N Q) ^ tau (lambda z v) *
      ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2
  have hf (z : ℕ+) : 0 ≤ f z := by
    dsimp [f]
    exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.rpow_nonneg (threshold_pos hNpos).le _) (sq_nonneg _)
  have hsplit :
      levelEnergy (classicalSieveInterval N) ω (threshold N Q)
        (fun v : ExceptionalOn E levels => tau (lambda v.1.val v.2))
        (fun v n => RE v.1.val false v.2 (n : ℤ)) (fun v => v.1.val.val) Q
      = ∑ z ∈ levels.filter (fun z => (z.val : ℝ) ∈ Set.Ioc Q (2*Q)), f z := by
    unfold levelEnergy
    rw [Fintype.sum_sigma, Finset.sum_filter]
    rw [← Finset.sum_attach levels (fun z => if (z.val : ℝ) ∈ Set.Ioc Q (2*Q) then f z else 0)]
    rw [Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : (z.val.val : ℝ) ∈ Set.Ioc Q (2*Q)
    · simp [hz, f]
    · simp [hz]
  rw [hsplit]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hf z)).trans (hJfull N Q ω hN hQ)
  intro z hz
  exact (mem_classicalExceptionalLevels hQ0 z).mpr (Finset.mem_filter.mp hz).2

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
