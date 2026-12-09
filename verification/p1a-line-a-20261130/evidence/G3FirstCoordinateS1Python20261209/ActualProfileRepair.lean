import ImbalancedChen.ActualExtendedThirdOrderedIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace ImbalancedChen
noncomputable section
open MathlibNt.SieveTheory Set
open scoped Classical BigOperators
def primeTupleOwnCubeForm {k : ℕ} (t : Fin (k + 1) → ℝ) : ℝ :=
  (∑ i, t i) + 2 * t (Fin.last k)

/-- Continuous extension of the legal normalized lower residual profile. -/
def primeTupleMinusProfile {k : ℕ} (lambda : ℝ) (t : Fin (k + 1) → ℝ) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last k)) *
    suzukiContinuousLowerFactor (max 2 ((lambda - ∑ i, t i) / t (Fin.last k)))

def primeOwnCubeGatedProfile {k : ℕ} (lambda : ℝ) (t : Fin (k + 1) → ℝ) : ℝ :=
  if primeTupleOwnCubeForm t < lambda then primeTupleMinusProfile lambda t else 0

theorem actualExtendedThirdLowerFactor_nonneg (s : ℝ) : 0 ≤ actualExtendedThirdLowerFactor s := by
  by_cases hs : s ≤ 2
  · rw [actualExtendedThirdLowerFactor_of_le_two hs]
  · have h := monotone_actualExtendedThirdLowerFactor (le_of_not_ge hs)
    rwa [actualExtendedThirdLowerFactor_of_le_two le_rfl] at h
theorem p1PrimeTupleMinusProfile_eq_lowerFactor {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    primeTupleMinusProfile lambda t =
      4 * actualExtendedThirdLowerFactor
        ((lambda - ∑ i, t i) / t (Fin.last k)) / t (Fin.last k) := by
  unfold primeTupleMinusProfile actualExtendedThirdLowerFactor thirdTailLowerFactor
  rw [Real.exp_neg]
  field_simp [ne_of_gt ht, ne_of_gt (Real.exp_pos Real.eulerMascheroniConstant)]
  <;> ring

theorem p1PrimeTupleMinusProfile_nonneg {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    0 ≤ primeTupleMinusProfile lambda t := by
  rw [p1PrimeTupleMinusProfile_eq_lowerFactor lambda t ht]
  exact div_nonneg (mul_nonneg (by norm_num)
    (actualExtendedThirdLowerFactor_nonneg _)) ht.le

/-- Monotonicity follows from the actual canonical lower-factor supplier. -/
theorem p1PrimeTupleMinusProfile_mono {k : ℕ} (t : Fin (k + 1) → ℝ)
    (ht : 0 < t (Fin.last k)) {old new : ℝ} (hlevel : old ≤ new) :
    primeTupleMinusProfile old t ≤ primeTupleMinusProfile new t := by
  rw [p1PrimeTupleMinusProfile_eq_lowerFactor old t ht,
    p1PrimeTupleMinusProfile_eq_lowerFactor new t ht]
  apply div_le_div_of_nonneg_right _ ht.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  apply monotone_actualExtendedThirdLowerFactor
  exact div_le_div_of_nonneg_right (sub_le_sub_right hlevel _) ht.le

theorem p1PrimeOwnCubeGatedProfile_eq_profile {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    primeOwnCubeGatedProfile lambda t = primeTupleMinusProfile lambda t := by
  unfold primeOwnCubeGatedProfile
  split_ifs with hg
  · rfl
  · have hratio : (lambda - ∑ i, t i) / t (Fin.last k) ≤ 2 := by
      apply (div_le_iff₀ ht).mpr
      have hh : lambda ≤ primeTupleOwnCubeForm t := le_of_not_gt hg
      unfold primeTupleOwnCubeForm at hh
      linarith
    rw [p1PrimeTupleMinusProfile_eq_lowerFactor lambda t ht,
      actualExtendedThirdLowerFactor_of_le_two hratio, mul_zero, zero_div]

theorem p1PrimeOwnCubeGatedProfile_nonneg {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    0 ≤ primeOwnCubeGatedProfile lambda t := by
  rw [p1PrimeOwnCubeGatedProfile_eq_profile lambda t ht]
  exact p1PrimeTupleMinusProfile_nonneg lambda t ht

theorem p1PrimeOwnCubeGatedProfile_mono {k : ℕ} (t : Fin (k + 1) → ℝ)
    (ht : 0 < t (Fin.last k)) {old new : ℝ} (hlevel : old ≤ new) :
    primeOwnCubeGatedProfile old t ≤ primeOwnCubeGatedProfile new t := by
  rw [p1PrimeOwnCubeGatedProfile_eq_profile old t ht,
    p1PrimeOwnCubeGatedProfile_eq_profile new t ht]
  exact p1PrimeTupleMinusProfile_mono t ht hlevel


#print axioms thirdTailLowerFactor_two
#print axioms thirdTail_lowerFactor_monotone
#print axioms actualExtendedThirdLowerFactor_of_le_two
#print axioms monotone_actualExtendedThirdLowerFactor
#print axioms p1PrimeTupleMinusProfile_eq_lowerFactor
#print axioms p1PrimeTupleMinusProfile_nonneg
#print axioms p1PrimeTupleMinusProfile_mono
#print axioms p1PrimeOwnCubeGatedProfile_eq_profile
#print axioms p1PrimeOwnCubeGatedProfile_nonneg
#print axioms p1PrimeOwnCubeGatedProfile_mono
end
end ImbalancedChen
