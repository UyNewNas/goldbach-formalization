import ImbalancedChen.P2OriginalCompactPrimitive2DQueryTail

namespace ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2D
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DQuery
open OriginalU2CoupledRecurrenceSourceOnly

private theorem floor_sound (r : ℚ) : q80 ⌊r⌋ ≤ (r:ℝ)/(2:ℝ)^80 := by
  unfold q80
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.floor_le r) (by positivity)

private theorem ceil_sound (r : ℚ) : (r:ℝ)/(2:ℝ)^80 ≤ q80 ⌈r⌉ := by
  unfold q80
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.le_ceil r) (by positivity)

private theorem clamp_sound (a b : ℤ) (x : ℝ) (hx : 0 ≤ x)
    (ha : q80 a ≤ x) (hb : x ≤ q80 b) :
    q80 (max 0 a) ≤ x ∧ x ≤ q80 (max 0 b) := by
  have hmono : Monotone q80 := by
    intro m n h
    unfold q80
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  constructor
  · rcases le_total a 0 with h | h
    · simpa [max_eq_left h, q80] using hx
    · simpa only [max_eq_right h] using ha
  · exact hb.trans (hmono (le_max_right 0 b))

/-- The nonzero-slope branch of the original Primitive.integral, sharing the same proof for a certified primitive query. -/
def sortedIntegralWith (queryFn : ℚ → ℤ × ℤ) (s t a : ℚ) : ℤ × ℤ :=
  if t ≤ 2 then (0,0)
  else
    (max 0 ⌊(((queryFn t).1 - (queryFn s).2 : ℤ):ℚ)/a⌋,
     max 0 ⌈(((queryFn t).2 - (queryFn s).1 : ℤ):ℚ)/a⌉)

private theorem sortedIntegralWith_sound (queryFn : ℚ → ℤ × ℤ)
    (hquery : ∀ q : ℚ, q80 (queryFn q).1 ≤ primitive (q:ℝ) ∧
      primitive (q:ℝ) ≤ q80 (queryFn q).2) (s t a : ℚ) (hst : s ≤ t) (ha : 0 < a) :
    q80 (sortedIntegralWith queryFn s t a).1 ≤ (primitive (t:ℝ)-primitive (s:ℝ))/(a:ℝ) ∧
      (primitive (t:ℝ)-primitive (s:ℝ))/(a:ℝ) ≤ q80 (sortedIntegralWith queryFn s t a).2 := by
  by_cases ht : t ≤ 2
  · have htR : (t:ℝ) ≤ 2 := by exact_mod_cast ht
    have hsR : (s:ℝ) ≤ 2 := by exact_mod_cast hst.trans ht
    simp [sortedIntegralWith, ht, primitive_zero_below_two htR,
      primitive_zero_below_two hsR, q80]
  · have haR : 0 < (a:ℝ) := by exact_mod_cast ha
    have hstR : (s:ℝ) ≤ (t:ℝ) := by exact_mod_cast hst
    have hnonneg : 0 ≤ (∫ x in (s:ℝ)..(t:ℝ), fbar x) :=
      intervalIntegral.integral_nonneg hstR (fun x _ => actualExtendedThirdLowerFactor_nonneg x)
    have hdnonneg : 0 ≤ primitive (t:ℝ) - primitive (s:ℝ) := by
      rw [primitive_add_cell (s:ℝ) (t:ℝ)]
      linarith only [hnonneg]
    have hs := hquery s
    have ht' := hquery t
    have hdlo := sub_le_sub ht'.1 hs.2
    have hdhi := sub_le_sub ht'.2 hs.1
    have hlo : q80 ⌊(((queryFn t).1 - (queryFn s).2 : ℤ):ℚ)/a⌋ ≤
        (primitive (t:ℝ)-primitive (s:ℝ))/(a:ℝ) := by
      calc
        _ ≤ (((((queryFn t).1 - (queryFn s).2 : ℤ):ℚ)/a : ℚ):ℝ)/(2:ℝ)^80 := floor_sound _
        _ = (q80 (queryFn t).1 - q80 (queryFn s).2)/(a:ℝ) := by
          push_cast
          unfold q80
          ring
        _ ≤ _ := div_le_div_of_nonneg_right hdlo haR.le
    have hhi : (primitive (t:ℝ)-primitive (s:ℝ))/(a:ℝ) ≤
        q80 ⌈(((queryFn t).2 - (queryFn s).1 : ℤ):ℚ)/a⌉ := by
      calc
        _ ≤ (q80 (queryFn t).2 - q80 (queryFn s).1)/(a:ℝ) :=
          div_le_div_of_nonneg_right hdhi haR.le
        _ = (((((queryFn t).2 - (queryFn s).1 : ℤ):ℚ)/a : ℚ):ℝ)/(2:ℝ)^80 := by
          push_cast
          unfold q80
          ring
        _ ≤ _ := ceil_sound _
    simpa only [sortedIntegralWith, if_neg ht] using
      clamp_sound _ _ _ (div_nonneg hdnonneg haR.le) hlo hhi

/-- Exact integer algorithm of Primitive.integral(A,C,l,h), with only the primitive query supplied. -/
def integralWith (queryFn : ℚ → ℤ × ℤ) (A C l h : ℚ) : ℤ × ℤ :=
  if l = h then (0,0)
  else if A = 0 then
    (⌊(h-l)*((fastPoint C).lo:ℚ)⌋, ⌈(h-l)*((fastPoint C).hi:ℚ)⌉)
  else if A < 0 then sortedIntegralWith queryFn (A*h+C) (A*l+C) (-A)
  else sortedIntegralWith queryFn (A*l+C) (A*h+C) A

theorem integralWith_sound (queryFn : ℚ → ℤ × ℤ)
    (hquery : ∀ q : ℚ, q80 (queryFn q).1 ≤ primitive (q:ℝ) ∧
      primitive (q:ℝ) ≤ q80 (queryFn q).2) (A C l h : ℚ) (hlh : l ≤ h) :
    q80 (integralWith queryFn A C l h).1 ≤
      (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) ∧
    (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) ≤
      q80 (integralWith queryFn A C l h).2 := by
  by_cases he : l = h
  · subst h
    simp [integralWith, q80]
  · by_cases hz : A = 0
    · have hw : 0 ≤ (h:ℝ)-(l:ℝ) := sub_nonneg.mpr (by exact_mod_cast hlh)
      have hpoint := fastPoint_sound C
      have hid : (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) =
          ((h:ℝ)-(l:ℝ))*fbar (C:ℝ) := by
        simp [hz, intervalIntegral.integral_const, smul_eq_mul]
      simp only [integralWith, if_neg he, if_pos hz, hid]
      constructor
      · calc
          _ ≤ ((((h-l)*((fastPoint C).lo:ℚ):ℚ):ℝ))/(2:ℝ)^80 := floor_sound _
          _ = ((h:ℝ)-(l:ℝ))*q80 (fastPoint C).lo := by push_cast; unfold q80; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpoint.1 hw
      · calc
          _ ≤ ((h:ℝ)-(l:ℝ))*q80 (fastPoint C).hi := mul_le_mul_of_nonneg_left hpoint.2 hw
          _ = ((((h-l)*((fastPoint C).hi:ℚ):ℚ):ℝ))/(2:ℝ)^80 := by push_cast; unfold q80; ring
          _ ≤ _ := ceil_sound _
    · have hAR : (A:ℝ) ≠ 0 := by exact_mod_cast hz
      have hid := compact_inner_affine_primitive fbar continuous_actualExtendedThirdLowerFactor
        (l:ℝ) (h:ℝ) (A:ℝ) (C:ℝ) hAR
      change (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) =
        (primitive ((A:ℝ)*(h:ℝ)+(C:ℝ))-
          primitive ((A:ℝ)*(l:ℝ)+(C:ℝ)))/(A:ℝ) at hid
      by_cases hm : A < 0
      · have hst : A*h+C ≤ A*l+C := by
          simpa only [add_comm] using add_le_add_right (mul_le_mul_of_nonpos_left hlh hm.le) C
        have hb := sortedIntegralWith_sound queryFn hquery (A*h+C) (A*l+C) (-A) hst (neg_pos.mpr hm)
        have hh : (primitive ((A*l+C:ℚ):ℝ)-primitive ((A*h+C:ℚ):ℝ))/((-A:ℚ):ℝ) =
            (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) := by
          rw [hid]
          push_cast
          ring
        rw [hh] at hb
        simpa only [integralWith, if_neg he, if_neg hz, if_pos hm] using hb
      · have hp : 0 < A := lt_of_le_of_ne (le_of_not_gt hm) (Ne.symm hz)
        have hst : A*l+C ≤ A*h+C := by
          simpa only [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left hlh hp.le) C
        have hb := sortedIntegralWith_sound queryFn hquery (A*l+C) (A*h+C) A hst hp
        have hh : (primitive ((A*h+C:ℚ):ℝ)-primitive ((A*l+C:ℚ):ℝ))/(A:ℝ) =
            (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) := by
          rw [hid]
          push_cast
          rfl
        rw [hh] at hb
        simpa only [integralWith, if_neg he, if_neg hz, if_neg hm] using hb

theorem original_reciprocal_inner_query_boundsWith (queryFn : ℚ → ℤ × ℤ)
    (hquery : ∀ q : ℚ, q80 (queryFn q).1 ≤ primitive (q:ℝ) ∧
      primitive (q:ℝ) ≤ q80 (queryFn q).2) (A C l h : ℚ)
    (hl : 0 < l) (hlh : l ≤ h) :
    q80 (integralWith queryFn A C h⁻¹ l⁻¹).1 ≤
      (∫ z in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)/z+(C:ℝ)) / z^2) ∧
    (∫ z in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)/z+(C:ℝ)) / z^2) ≤
      q80 (integralWith queryFn A C h⁻¹ l⁻¹).2 := by
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  have hlhR : (l:ℝ) ≤ (h:ℝ) := by exact_mod_cast hlh
  have hrec : h⁻¹ ≤ l⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hl hlh
  rw [compact_inner_reciprocal_substitution fbar
    continuous_actualExtendedThirdLowerFactor hlR hlhR (A:ℝ) (C:ℝ)]
  simpa only [Rat.cast_inv] using integralWith_sound queryFn hquery A C h⁻¹ l⁻¹ hrec


/-- Original fine-grid API, retained as the original query instance. -/
def sortedIntegral (s t a : ℚ) : ℤ × ℤ :=
  sortedIntegralWith query s t a

/-- Original fine-grid integer algorithm, with its public API unchanged. -/
def integral (A C l h : ℚ) : ℤ × ℤ :=
  integralWith query A C l h

theorem integral_sound (A C l h : ℚ) (hlh : l ≤ h) :
    q80 (integral A C l h).1 ≤
      (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) ∧
    (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) ≤
      q80 (integral A C l h).2 :=
  integralWith_sound query query_sound A C l h hlh

theorem original_reciprocal_inner_query_bounds (A C l h : ℚ)
    (hl : 0 < l) (hlh : l ≤ h) :
    q80 (integral A C h⁻¹ l⁻¹).1 ≤
      (∫ z in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)/z+(C:ℝ)) / z^2) ∧
    (∫ z in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)/z+(C:ℝ)) / z^2) ≤
      q80 (integral A C h⁻¹ l⁻¹).2 :=
  original_reciprocal_inner_query_boundsWith query query_sound A C l h hl hlh

end
end ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate.integral_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate.original_reciprocal_inner_query_bounds

