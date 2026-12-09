import ImbalancedChen.Part3ActualExceptionalFixedApplication
import ImbalancedChen.Part3ActualRegularPacketAssembly

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Finset
open scoped BigOperators NNReal
open ExceptionalWeightExtension
open private dephase from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

/-- The registered single-level ABL comparison, with its original divisor
loss, supplies the original S04 finite-level field. The local comparison
is explicit on the very same exceptional coefficients and weights. -/
theorem exceptionalPacket_of_local_ABL
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (K : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hABL : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ W : ℝ, 0 ≤ W →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s A z n * RE z true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      ((K : ℝ) * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7 / 32 : ℝ) *
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s 1 z n * RE z true v (s * (n : ℤ))‖ ^ 2)) :
    ∃ CE : ℝ≥0, ∀ (levels : Finset ℕ+) (z : ℕ+) (s : ℤ),
    s = 1 ∨ s = -1 → ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ W : ℝ, 0 ≤ W →
    ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      let S := (univ : Finset (ExceptionalOn E levels)).filter (fun v => v.1.val.val = z.val)
      (∑ v ∈ S, W ^ tau (lambda v.1.val v.2) *
        ‖∑ n ∈ J, b n * dephase s A z n *
          RE v.1.val true v.2 (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      (CE * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
      (∑ v ∈ S, W ^ tau (lambda v.1.val v.2) *
        ‖∑ n ∈ J, b n * dephase s 1 z n *
          RE v.1.val true v.2 (s * (n : ℤ))‖ ^ 2) := by
  classical
  obtain ⟨D3, hD3, h3⟩ := divisor_pow_subpower 3 hδ
  obtain ⟨D2, hD2, h2⟩ := divisor_pow_subpower 2 hδ
  refine ⟨⟨(K : ℝ)*D3*D2, by positivity⟩, ?_⟩
  intro levels z s hs A hA hAz W hW J b hJ
  let f (d : ℕ) (q : ℕ+) : ℝ := ∑ v : E q, W ^ tau (lambda q v) *
    ‖∑ n ∈ J, b n * dephase s d z n * RE q true v (s * (d : ℤ) * (n : ℤ))‖ ^ 2
  have hsplit (d : ℕ) :
      (∑ v ∈ (univ : Finset (ExceptionalOn E levels)).filter (fun v => v.1.val.val = z.val),
        W ^ tau (lambda v.1.val v.2) *
          ‖∑ n ∈ J, b n * dephase s d z n *
            RE v.1.val true v.2 (s * (d : ℤ) * (n : ℤ))‖ ^ 2) =
      if z ∈ levels then f d z else 0 := by
    rw [Finset.sum_filter, Fintype.sum_sigma]
    calc
      _ = ∑ q : ↥levels, if q.val = z then f d q.val else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : q.val = z
        ·
          simp only [if_true, hq]
          change f d q.val = f d z
          exact congrArg (f d) hq
        · have hv : q.val.val ≠ z.val := fun e => hq (Subtype.ext e)
          simp [hv, hq]
      _ = ∑ q ∈ levels, if q = z then f d q else 0 := by
        rw [← Finset.sum_attach levels (fun q => if q = z then f d q else 0)]
        rw [Finset.attach_eq_univ]
      _ = _ := by simp
  have hscale : (K : ℝ) * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2 ≤
      ((K : ℝ)*D3*D2) * ((z.val : ℝ)*A)^δ := by
    calc
      _ ≤ ((K : ℝ)*(D3*(z.val : ℝ)^δ))*(D2*(A : ℝ)^δ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h3 z.val z.property) K.coe_nonneg)
          (h2 A hA) (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
  dsimp only
  rw [hsplit A]
  have hs1 := hsplit 1
  simp only [Nat.cast_one, mul_one] at hs1
  rw [hs1]
  by_cases hz : z ∈ levels
  · rw [if_pos hz, if_pos hz]
    have hlocal : f A z ≤ (((K : ℝ) * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) * (A : ℝ) ^ (7 / 32 : ℝ)) * f 1 z := by
      simpa only [f, Nat.cast_one, mul_one] using hABL z s hs A hA hAz W hW J b hJ
    have hf : 0 ≤ f 1 z := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.rpow_nonneg hW _) (sq_nonneg _)
    exact hlocal.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hf)
  · simp [hz]

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
