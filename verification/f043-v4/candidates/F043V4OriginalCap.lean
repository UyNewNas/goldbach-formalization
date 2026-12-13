import ImbalancedChen.Part3DistributionTargets
import Mathlib.Tactic

/-! F043.9.rev1: cap smoothing occurs on the ORIGINAL labelled prime
slot. The same physical signed rho and exact coprime mean are used on both
sides. The analytic count and mixed-moment estimates are separate inputs
to the finite error payment, not established by this module. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

def capKernel (N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ q ∈ Q, rho q *
    ((if Nat.ModEq q b N then (1 : ℝ) else 0) -
      (if Nat.Coprime b q then (1 : ℝ) else 0) / (Nat.totient q : ℝ))

def capSharp {k P : ℕ} (i : Fin k) (R : ℝ)
    (t : Fin k → Fin (P + 1)) : ℝ :=
  if ((t i).val : ℝ) ≤ R then 1 else 0

def capResidual {k P : ℕ} (i : Fin k) (R : ℝ) (χ : ℝ → ℝ)
    (W : (Fin k → Fin (P + 1)) → ℝ)
    (t : Fin k → Fin (P + 1)) : ℝ :=
  W t * (capSharp i R t - χ ((t i).val : ℝ))

def capBand (k P : ℕ) (i : Fin k) (R δ : ℝ) :
    Finset (Fin k → Fin (P + 1)) :=
  (labelledPrimeTuples k P).filter
    (fun t => R - δ ≤ ((t i).val : ℝ) ∧ ((t i).val : ℝ) ≤ R + δ)

theorem capResidual_eq_zero_outside {k P : ℕ} (i : Fin k) (R δ : ℝ)
    (χ : ℝ → ℝ) (W : (Fin k → Fin (P + 1)) → ℝ)
    (hδ : 0 ≤ δ) (hlo : ∀ x < R - δ, χ x = 1)
    (hhi : ∀ x > R + δ, χ x = 0)
    (t : Fin k → Fin (P + 1))
    (ht : ¬ (R - δ ≤ ((t i).val : ℝ) ∧ ((t i).val : ℝ) ≤ R + δ)) :
    capResidual i R χ W t = 0 := by
  by_cases h : ((t i).val : ℝ) < R - δ
  · have hr : ((t i).val : ℝ) ≤ R := by linarith
    simp [capResidual, capSharp, hr, hlo _ h]
  · have h' : R + δ < ((t i).val : ℝ) := by
      by_contra h'
      exact ht ⟨le_of_not_gt h, le_of_not_gt h'⟩
    have hr : ¬ ((t i).val : ℝ) ≤ R := by linarith
    simp [capResidual, capSharp, hr, hhi _ h']

theorem capResidual_abs_le {k P : ℕ} (i : Fin k) (R : ℝ)
    (χ : ℝ → ℝ) (W : (Fin k → Fin (P + 1)) → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (t : Fin k → Fin (P + 1)) :
    |capResidual i R χ W t| ≤ |W t| := by
  have h := hχ ((t i).val : ℝ)
  rw [capResidual, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  unfold capSharp
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [h.1, h.2]

theorem pp_eq_capKernel_sum (k P N : ℕ) (Q : Finset ℕ)
    (rho : ℕ → ℝ) (W : (Fin k → Fin (P + 1)) → ℝ) :
    primeProductSignedError k P N Q rho W =
      ∑ t ∈ labelledPrimeTuples k P, W t * capKernel N Q rho (labelledProduct t) := by
  unfold primeProductSignedError capKernel
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem pp_cap_difference (k P N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (i : Fin k) (R : ℝ) (χ : ℝ → ℝ)
    (W : (Fin k → Fin (P + 1)) → ℝ) :
    primeProductSignedError k P N Q rho (fun t => W t * capSharp i R t) -
      primeProductSignedError k P N Q rho (fun t => W t * χ ((t i).val : ℝ)) =
      primeProductSignedError k P N Q rho (capResidual i R χ W) := by
  simp_rw [pp_eq_capKernel_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold capResidual
  ring

theorem pp_cap_band_exact (k P N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (i : Fin k) (R δ : ℝ) (χ : ℝ → ℝ)
    (W : (Fin k → Fin (P + 1)) → ℝ)
    (hδ : 0 ≤ δ) (hlo : ∀ x < R - δ, χ x = 1)
    (hhi : ∀ x > R + δ, χ x = 0) :
    primeProductSignedError k P N Q rho (capResidual i R χ W) =
      ∑ t ∈ capBand k P i R δ,
        capResidual i R χ W t * capKernel N Q rho (labelledProduct t) := by
  rw [pp_eq_capKernel_sum]
  unfold capBand
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with h
  · rfl
  · rw [capResidual_eq_zero_outside i R δ χ W hδ hlo hhi t h, zero_mul]

/-- The exact complete product N is excluded from the nonzero-difference
bank, before applying divisor moments. No divisor at zero is taken. -/
theorem cap_band_split (k P N : ℕ) (i : Fin k) (R δ : ℝ)
    (F : (Fin k → Fin (P + 1)) → ℝ) :
    (∑ t ∈ capBand k P i R δ, F t) =
      (∑ t ∈ (capBand k P i R δ).filter (fun t => labelledProduct t ≠ N), F t) +
      ∑ t ∈ (capBand k P i R δ).filter (fun t => labelledProduct t = N), F t := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : labelledProduct t = N <;> simp [h]

/-- A finite Cauchy--Schwarz payment, in squared form. This takes a true
off-diagonal squared kernel bound as input, rather than a pointwise
divisor subpower estimate which would destroy a logarithmic band saving. -/
theorem cap_offdiag_sq_le {ι : Type*} (S : Finset ι)
    (w K : ι → ℝ) :
    (∑ t ∈ S, w t * K t)^2 ≤
      (∑ t ∈ S, w t ^ 2) * (∑ t ∈ S, K t ^ 2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq S w K

#print axioms capResidual_eq_zero_outside
#print axioms capResidual_abs_le
#print axioms pp_eq_capKernel_sum
#print axioms pp_cap_difference
#print axioms pp_cap_band_exact
#print axioms cap_band_split
#print axioms cap_offdiag_sq_le
end
end ImbalancedChen.Part3.F043V4
