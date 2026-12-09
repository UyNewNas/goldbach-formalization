import ImbalancedChen.Part3ActualExceptionalFixedApplication

/-! Original S01: localize the classical signed trace to its one level,
and reuse the actual canonical holomorphic trace identity. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Finset Complex
open scoped BigOperators ComplexConjugate
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open OriginalHolomorphicWeightSum20261112 (holSpectrum)
open ActualCuspDenominatorClasses20261110 (Parameters)

/-- The exceptional part of the original trace is exactly the local
exceptional sum when the actual finite level set contains z. No estimate
or absolute-value relaxation of this signed sum is used. -/
theorem exceptionalSum_level_eq
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (levels : Finset ℕ+) (z : ℕ+) (hz : z ∈ levels)
    (l : D4 → ℤ) (Y : ℝ) (m : ℤ) (n : ℕ) :
    exceptionalSum (fun v : ExceptionalOn E levels => v.1.val)
      (fun v => lambda v.1.val v.2) (fun one v => RE v.1.val one v.2)
      z l Y m n =
      ∑ v : E z, exceptionalMultiplier l Y m (lambda z v) *
        RE z true v m * conj (RE z false v (n : ℤ)) := by
  classical
  let f (q : ℕ+) : ℂ := ∑ v : E q,
    exceptionalMultiplier l Y m (lambda q v) *
        RE q true v m * conj (RE q false v (n : ℤ))
  change exceptionalSum _ _ _ z l Y m n = f z
  unfold exceptionalSum
  rw [Finset.sum_filter, Fintype.sum_sigma]
  calc
    _ = ∑ q : ↥levels, if q.val = z then f q.val else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : q.val = z
      · simp [hq, f]
        change f q.val = f z
        exact congrArg f hq
      · simp [hq]
    _ = ∑ q ∈ levels, if q = z then f q else 0 := by
      rw [← Finset.sum_attach levels (fun q => if q = z then f q else 0)]
      rw [Finset.attach_eq_univ]
    _ = f z := by simp [hz]

/-- The local classical signed trace, with the original positive holomorphic
spectrum and zero negative holomorphic term, supplies the precise equality
used by the already accepted convergence theorem. Its classical identity
remains an explicit hypothesis on the same Maass and exceptional rows. -/
theorem traceEq_of_local_classical
    {M E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (RM : ∀ z, Bool → M z → ℤ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (levels : Finset ℕ+) (z : ℕ+) (hz : z ∈ levels)
    (l : D4 → ℤ) {Y : ℝ} (hY : 0 < Y)
    {m : ℤ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n)
    (hLocal :
      letI : NeZero z.val := ⟨z.property.ne'⟩
      let G := regularAtom (z := z) (t z) (holomorphicWeight z.val) (RM z) (holomorphicRow z.val)
        (decide (m < 0)) l Y m n
      geometry z l Y m n =
        (∑' v : M z, ((1 / Real.cosh (Real.pi * t z v) : ℝ) : ℂ) * G (.inl v)) +
        (if 0 < m then holSpectrum z.val n m.natAbs (spectralTest l Y) else 0) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (∑ b : Parameters z, ∫ u, nativeContinuous b l Y m n u) +
        (∑ v : E z, exceptionalMultiplier l Y m (lambda z v) *
          RE z true v m * conj (RE z false v (n : ℤ)))) :
    letI : NeZero z.val := ⟨z.property.ne'⟩
    let G := regularAtom (z := z) (t z) (holomorphicWeight z.val) (RM z) (holomorphicRow z.val)
        (decide (m < 0)) l Y m n
    geometry z l Y m n =
        (∑' v : M z, ((1 / Real.cosh (Real.pi * t z v) : ℝ) : ℂ) * G (.inl v)) +
        (∑' v : HolomorphicIndex z.val,
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (∑ b : Parameters z, ∫ u, nativeContinuous b l Y m n u) +
        exceptionalSum (fun v : ExceptionalOn E levels => v.1.val)
          (fun v => lambda v.1.val v.2) (fun one v => RE v.1.val one v.2)
          z l Y m n := by
  let _ : NeZero z.val := ⟨z.property.ne'⟩
  dsimp only at hLocal ⊢
  rw [exceptionalSum_level_eq lambda RE levels z hz l Y m n]
  have hHol : (∑' v : HolomorphicIndex z.val,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        regularAtom (z := z) (t z) (holomorphicWeight z.val) (RM z)
          (holomorphicRow z.val) (decide (m < 0)) l Y m n (.inr (.inl v))) =
      (if 0 < m then holSpectrum z.val n m.natAbs (spectralTest l Y) else 0) :=
    (holomorphic_trace_sum z.val (t z) (RM z) l hY hm hn).2
  rw [hHol]
  exact hLocal

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
