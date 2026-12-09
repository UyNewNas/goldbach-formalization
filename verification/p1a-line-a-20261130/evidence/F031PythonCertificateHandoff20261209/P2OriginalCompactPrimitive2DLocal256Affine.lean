import Batteries.Tactic.OpenPrivate
import ImbalancedChen.P2OriginalCompactPrimitive2DLocal256
import ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate

/-!
Fixed Local256 affine adapter for the original F031 integral.

The finite numerical input is a direct enclosure of the actual integral
on [s,t]. No two numerical primitive prefixes are subtracted. The existing
affine identity is reused to identify that actual interval with an affine
change of variable. Positive and negative slopes use their sorted endpoints;
the zero-slope branch reuses the accepted original point interpreter.

The existing AffineCandidate module and its pinned object are unchanged.
-/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Affine

noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2D
open P2OriginalCompactPrimitive2DSoundness

open private floor_sound ceil_sound clamp_sound from
  ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate

/-- The direct local interval pair is divided outwards by a positive slope. -/
def sortedIntegral (s t a : ℚ) : ℤ × ℤ :=
  (max 0 ⌊((P2OriginalCompactPrimitive2DLocal256.interval s t).1 : ℚ) / a⌋,
   max 0 ⌈((P2OriginalCompactPrimitive2DLocal256.interval s t).2 : ℚ) / a⌉)

private theorem sortedIntegral_sound (s t a : ℚ) (hst : s ≤ t) (ha : 0 < a) :
    q80 (sortedIntegral s t a).1 ≤
        (primitive (t : ℝ) - primitive (s : ℝ)) / (a : ℝ) ∧
      (primitive (t : ℝ) - primitive (s : ℝ)) / (a : ℝ) ≤
        q80 (sortedIntegral s t a).2 := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hnonneg : 0 ≤ (∫ u in (s : ℝ)..(t : ℝ), fbar u) :=
    intervalIntegral.integral_nonneg hstR
      (fun u _ => actualExtendedThirdLowerFactor_nonneg u)
  have hid : primitive (t : ℝ) - primitive (s : ℝ) =
      ∫ u in (s : ℝ)..(t : ℝ), fbar u := by
    rw [primitive_add_cell (s : ℝ) (t : ℝ)]
    ring
  have hb := P2OriginalCompactPrimitive2DLocal256.interval_sound s t hst
  rw [← hid] at hb hnonneg
  have hlo :
      q80 ⌊((P2OriginalCompactPrimitive2DLocal256.interval s t).1 : ℚ) / a⌋ ≤
        (primitive (t : ℝ) - primitive (s : ℝ)) / (a : ℝ) := by
    calc
      _ ≤ ((((P2OriginalCompactPrimitive2DLocal256.interval s t).1 : ℚ) /
          a : ℚ) : ℝ) / (2 : ℝ)^80 := floor_sound _
      _ = q80 (P2OriginalCompactPrimitive2DLocal256.interval s t).1 /
          (a : ℝ) := by
        push_cast
        unfold q80
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hb.1 haR.le
  have hhi :
      (primitive (t : ℝ) - primitive (s : ℝ)) / (a : ℝ) ≤
        q80 ⌈((P2OriginalCompactPrimitive2DLocal256.interval s t).2 : ℚ) / a⌉ := by
    calc
      _ ≤ q80 (P2OriginalCompactPrimitive2DLocal256.interval s t).2 /
          (a : ℝ) := div_le_div_of_nonneg_right hb.2 haR.le
      _ = ((((P2OriginalCompactPrimitive2DLocal256.interval s t).2 : ℚ) /
          a : ℚ) : ℝ) / (2 : ℝ)^80 := by
        push_cast
        unfold q80
        ring
      _ ≤ _ := ceil_sound _
  simpa only [sortedIntegral] using
    clamp_sound _ _ _ (div_nonneg hnonneg haR.le) hlo hhi

/-- Fixed Local256 affine evaluation. The original zero-slope branch remains. -/
def integral (A C l h : ℚ) : ℤ × ℤ :=
  if l = h then (0, 0)
  else if A = 0 then
    P2OriginalCompactPrimitive2DAffineCandidate.integral A C l h
  else if A < 0 then sortedIntegral (A*h+C) (A*l+C) (-A)
  else sortedIntegral (A*l+C) (A*h+C) A

theorem integral_sound (A C l h : ℚ) (hlh : l ≤ h) :
    q80 (integral A C l h).1 ≤
      (∫ r in (l : ℝ)..(h : ℝ), fbar ((A : ℝ)*r+(C : ℝ))) ∧
    (∫ r in (l : ℝ)..(h : ℝ), fbar ((A : ℝ)*r+(C : ℝ))) ≤
      q80 (integral A C l h).2 := by
  by_cases he : l = h
  · subst h
    simp [integral, q80]
  · by_cases hz : A = 0
    · simp only [integral, if_neg he, if_pos hz]
      exact P2OriginalCompactPrimitive2DAffineCandidate.integral_sound A C l h hlh
    · have hAR : (A : ℝ) ≠ 0 := by exact_mod_cast hz
      have hid := compact_inner_affine_primitive fbar
        continuous_actualExtendedThirdLowerFactor
        (l : ℝ) (h : ℝ) (A : ℝ) (C : ℝ) hAR
      change (∫ r in (l : ℝ)..(h : ℝ), fbar ((A : ℝ)*r+(C : ℝ))) =
        (primitive ((A : ℝ)*(h : ℝ)+(C : ℝ)) -
          primitive ((A : ℝ)*(l : ℝ)+(C : ℝ))) / (A : ℝ) at hid
      by_cases hm : A < 0
      · have hst : A*h+C ≤ A*l+C := by
          simpa only [add_comm] using
            add_le_add_right (mul_le_mul_of_nonpos_left hlh hm.le) C
        have hb := sortedIntegral_sound (A*h+C) (A*l+C) (-A) hst (neg_pos.mpr hm)
        have hh :
            (primitive ((A*l+C : ℚ) : ℝ) - primitive ((A*h+C : ℚ) : ℝ)) /
              ((-A : ℚ) : ℝ) =
            (∫ r in (l : ℝ)..(h : ℝ), fbar ((A : ℝ)*r+(C : ℝ))) := by
          rw [hid]
          push_cast
          ring
        rw [hh] at hb
        simpa only [integral, if_neg he, if_neg hz, if_pos hm] using hb
      · have hp : 0 < A := lt_of_le_of_ne (le_of_not_gt hm) (Ne.symm hz)
        have hst : A*l+C ≤ A*h+C := by
          simpa only [add_comm] using
            add_le_add_right (mul_le_mul_of_nonneg_left hlh hp.le) C
        have hb := sortedIntegral_sound (A*l+C) (A*h+C) A hst hp
        have hh :
            (primitive ((A*h+C : ℚ) : ℝ) - primitive ((A*l+C : ℚ) : ℝ)) /
              (A : ℝ) =
            (∫ r in (l : ℝ)..(h : ℝ), fbar ((A : ℝ)*r+(C : ℝ))) := by
          rw [hid]
          push_cast
          rfl
        rw [hh] at hb
        simpa only [integral, if_neg he, if_neg hz, if_neg hm] using hb

theorem original_reciprocal_inner_query_bounds (A C l h : ℚ)
    (hl : 0 < l) (hlh : l ≤ h) :
    q80 (integral A C h⁻¹ l⁻¹).1 ≤
      (∫ z in (l : ℝ)..(h : ℝ), fbar ((A : ℝ)/z+(C : ℝ)) / z^2) ∧
    (∫ z in (l : ℝ)..(h : ℝ), fbar ((A : ℝ)/z+(C : ℝ)) / z^2) ≤
      q80 (integral A C h⁻¹ l⁻¹).2 := by
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  have hlhR : (l : ℝ) ≤ (h : ℝ) := by exact_mod_cast hlh
  have hrec : h⁻¹ ≤ l⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hl hlh
  rw [compact_inner_reciprocal_substitution fbar
    continuous_actualExtendedThirdLowerFactor hlR hlhR (A : ℝ) (C : ℝ)]
  simpa only [Rat.cast_inv] using integral_sound A C h⁻¹ l⁻¹ hrec

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Affine

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Affine.integral_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Affine.original_reciprocal_inner_query_bounds
