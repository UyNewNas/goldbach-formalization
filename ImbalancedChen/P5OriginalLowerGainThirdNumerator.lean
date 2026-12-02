import ImbalancedChen.P5OriginalLowerGainThirdFiber
import ImbalancedChen.ActualThirdOriginalRationalQuery

/-! Directed Q112 endpoint evaluation for the constant-core fibres in the
original third lower gain. This uses the literal original numerator table. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open Set MeasureTheory OriginalU2CoupledRecurrenceSourceOnly
open P2OriginalLowerCompactStartCapConstructor (CompactStart)

def lowerGainThreeCornerFloorWith (loQuery hiQuery : ℚ → ℤ) (old new b l r : ℚ) : ℚ :=
  let lo (q : ℚ) := (loQuery q : ℚ) / (originalWeightP : ℚ)
  let hi (q : ℚ) := (hiQuery q : ℚ) / (originalWeightP : ℚ)
  (lo (old / l) - hi (old / r)) / old -
    (hi (new / l + b) - lo (new / r + b)) / new

def lowerGainThreeCornerFloor : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ :=
  lowerGainThreeCornerFloorWith originalQueryNumeratorLo originalQueryNumeratorHi

/-- All four endpoint directions follow from the existing sound Q112
numerator query. The two divisions use positive residual intercepts. -/
theorem lowerGainThreeCornerFloor_le
    {old new : ℝ} {oldCorner newCorner b l r : ℚ}
    (ho : 0 < old) (hn : 0 < newCorner) (hl : 0 < l) (hlr : l ≤ r)
    (hold : old ≤ oldCorner) (hnew : (newCorner : ℝ) ≤ new)
    (hos : 2 < old / (r : ℝ))
    (hol : oldCorner / l ∈ Icc (2 : ℚ) 12) (hor : oldCorner / r ∈ Icc (2 : ℚ) 12)
    (hnl : newCorner / l + b ∈ Icc (2 : ℚ) 12) (hnr : newCorner / r + b ∈ Ioc (2 : ℚ) 12) :
    (lowerGainThreeCornerFloor oldCorner newCorner b l r : ℝ) ≤
      ∫ z in (l : ℝ)..(r : ℝ), (upper (old / z - 1) - upper (new / z + b - 1)) / z ^ 2 := by
  have hcl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hcr : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
  have hcn : (0 : ℝ) < (newCorner : ℝ) := by exact_mod_cast hn
  have hns : (2 : ℝ) < (newCorner : ℝ) / (r : ℝ) + (b : ℝ) := by exact_mod_cast hnr.1
  have hOldLo := (original_compact_numerator_encloses hol.1 hol.2).1
  have hOldHi := (original_compact_numerator_encloses hor.1 hor.2).2
  have hNewHi := (original_compact_numerator_encloses hnl.1 hnl.2).2
  have hNewLo := (original_compact_numerator_encloses hnr.1.le hnr.2).1
  have he := sub_le_sub
    (div_le_div_of_nonneg_right (sub_le_sub hOldLo hOldHi) (ho.trans_le hold).le)
    (div_le_div_of_nonneg_right (sub_le_sub hNewHi hNewLo) hcn.le)
  have hb := lowerGainThree_affineFiber_lower_of_corners ho hcn hcl hcr hold hnew hos hns
  refine le_trans ?_ hb
  simpa only [lowerGainThreeCornerFloor, lowerGainThreeCornerFloorWith, nodeValue,
    Rat.cast_sub, Rat.cast_add, Rat.cast_div,
    Rat.cast_intCast] using he

/-- The Q112 floor bounds a slice of the manuscript integral, with the
normalization and the two remaining coordinate weights still present. -/
theorem lowerGainThreeCornerFloor_le_ideal (S : CompactStart)
    {x y new : ℝ} {oldCorner newCorner b l r : ℚ}
    (hn : 0 < newCorner) (hl : 0 < l) (hlr : l ≤ r) (hry : (r : ℝ) < y) (hyx : y < x)
    (hhist : x + 3 * y < (249 / 448 : ℝ)) (hold : (249 / 448 : ℝ) - x - y ≤ oldCorner)
    (hnew : (newCorner : ℝ) ≤ new)
    (hol : oldCorner / l ∈ Icc (2 : ℚ) 12) (hor : oldCorner / r ∈ Icc (2 : ℚ) 12)
    (hnl : newCorner / l + b ∈ Icc (2 : ℚ) 12) (hnr : newCorner / r + b ∈ Ioc (2 : ℚ) 12)
    (hcap : ∀ z ∈ Icc (l : ℝ) (r : ℝ),
      x + y + new + (b : ℝ) * z ≤ lowerGainIdealThird S ![x, y, z]) :
    (4 / (x * y)) * (lowerGainThreeCornerFloor oldCorner newCorner b l r : ℝ) ≤
      ∫ z in (l : ℝ)..(r : ℝ), lowerGainIdealThreeKernel S ![x, y, z] := by
  have hcl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hcr : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
  have hr := hcl.trans_le hcr
  have hy := hr.trans hry
  have hx := hy.trans hyx
  have ho : 0 < (249 / 448 : ℝ) - x - y := by linarith only [hhist, hy]
  have hos : 2 < ((249 / 448 : ℝ) - x - y) / (r : ℝ) :=
    (lt_div_iff₀ hr).mpr (by linarith only [hhist, hry])
  have hcn : (0 : ℝ) < (newCorner : ℝ) := by exact_mod_cast hn
  have hns : (2 : ℝ) < (newCorner : ℝ) / (r : ℝ) + (b : ℝ) := by exact_mod_cast hnr.1
  have hns' := hns.trans_le (add_le_add_left (div_le_div_of_nonneg_right hnew hr.le) (b : ℝ))
  exact (mul_le_mul_of_nonneg_left
    (lowerGainThreeCornerFloor_le ho hn hl hlr hold hnew hos hol hor hnl hnr)
    (by positivity)).trans
      (lowerGainThree_affineFiber_le_ideal S hcl hcr hry hyx hhist (hcn.trans_le hnew) hns' hcap)

end ImbalancedChen.P5OriginalRestoreThirdEnvelope
