import ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate
import ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048

/-! The fixed cross2048 query instantiated in the original actual-fbar
affine and reciprocal inner integral consumer. The affine proof body is
shared with the unchanged fine-grid API. No outer leaf or numerical
endpoint certificate is asserted here. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Affine
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DSoundness

def integral (A C l h : ℚ) : ℤ × ℤ :=
  P2OriginalCompactPrimitive2DAffineCandidate.integralWith
    P2OriginalCompactPrimitive2DCoarse2048.query A C l h

theorem integral_sound (A C l h : ℚ) (hlh : l ≤ h) :
    q80 (integral A C l h).1 ≤
      (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) ∧
    (∫ r in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)*r+(C:ℝ))) ≤
      q80 (integral A C l h).2 :=
  P2OriginalCompactPrimitive2DAffineCandidate.integralWith_sound
    P2OriginalCompactPrimitive2DCoarse2048.query
    P2OriginalCompactPrimitive2DCoarse2048.query_sound A C l h hlh

theorem original_reciprocal_inner_query_bounds (A C l h : ℚ)
    (hl : 0 < l) (hlh : l ≤ h) :
    q80 (integral A C h⁻¹ l⁻¹).1 ≤
      (∫ z in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)/z+(C:ℝ)) / z^2) ∧
    (∫ z in (l:ℝ)..(h:ℝ), fbar ((A:ℝ)/z+(C:ℝ)) / z^2) ≤
      q80 (integral A C h⁻¹ l⁻¹).2 :=
  P2OriginalCompactPrimitive2DAffineCandidate.original_reciprocal_inner_query_boundsWith
    P2OriginalCompactPrimitive2DCoarse2048.query
    P2OriginalCompactPrimitive2DCoarse2048.query_sound A C l h hl hlh

end
end ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Affine

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Affine.integral_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCoarse2048Affine.original_reciprocal_inner_query_bounds

