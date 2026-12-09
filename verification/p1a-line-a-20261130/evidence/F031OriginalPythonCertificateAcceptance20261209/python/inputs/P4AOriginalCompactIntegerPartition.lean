import ImbalancedChen.P4AOriginalCompactPartitionGeometry

/-! F031 only: integer path bounds for the fixed original XY split tree.
The existing ClosedCutTree and closedLeaves carry all partition semantics.
The Boolean axis guard will be discharged on the concrete source tree. -/

namespace ImbalancedChen.P4AOriginalCompactIntegerPartition

noncomputable section
open Set
open OriginalThirdCompactPartitionSourceOnly
open P4AOriginalCompactPartitionGeometry
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DLeaf

structure Bounds where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
  deriving DecidableEq

def normalizeBounds (b : Bounds) : Bounds :=
  ⟨max b.x0 b.y0, b.x1, b.y0, min b.y1 b.x1⟩

def regionBounds (b : Bounds) : Set Point :=
  xyRegion (coord b.x0) (coord b.x1) (coord b.y0) (coord b.y1)

def leftBounds (b : Bounds) (j : Fin 3) (k : ℤ) : Bounds :=
  if j = 0 then normalizeBounds {b with x1 := min b.x1 k}
  else normalizeBounds {b with y1 := min b.y1 k}

def rightBounds (b : Bounds) (j : Fin 3) (k : ℤ) : Bounds :=
  if j = 0 then normalizeBounds {b with x0 := max b.x0 k}
  else normalizeBounds {b with y0 := max b.y0 k}

def xyCuts : ClosedCutTree → Bool
  | .leaf => true
  | .split j _ left right => decide (j = 0 ∨ j = 1) && (xyCuts left && xyCuts right)

def pathBounds : ClosedCutTree → Bounds → List Bounds
  | .leaf, b => [normalizeBounds b]
  | .split j k left right, b =>
      pathBounds left (leftBounds b j k) ++ pathBounds right (rightBounds b j k)

theorem region_normalize (b : Bounds) :
    regionBounds (normalizeBounds b) = regionBounds b := by
  change xyRegion (coord (max b.x0 b.y0)) (coord b.x1)
      (coord b.y0) (coord (min b.y1 b.x1)) =
    xyRegion (coord b.x0) (coord b.x1) (coord b.y0) (coord b.y1)
  rw [coord_max, coord_min]
  exact xyRegion_normalize _ _ _ _

theorem region_leftBounds (b : Bounds) (j : Fin 3) (k : ℤ)
    (hj : j = 0 ∨ j = 1) :
    regionBounds (leftBounds b j k) =
      regionBounds b ∩ {t : Point | t j ≤ coord k} := by
  rcases hj with rfl | rfl
  · rw [leftBounds, if_pos rfl, region_normalize]
    simpa only [regionBounds, coord_min] using
      xyRegion_x_left (coord b.x0) (coord b.x1) (coord b.y0) (coord b.y1) (coord k)
  · rw [leftBounds, if_neg (show (1 : Fin 3) ≠ 0 by decide), region_normalize]
    simpa only [regionBounds, coord_min] using
      xyRegion_y_left (coord b.x0) (coord b.x1) (coord b.y0) (coord b.y1) (coord k)

theorem region_rightBounds (b : Bounds) (j : Fin 3) (k : ℤ)
    (hj : j = 0 ∨ j = 1) :
    regionBounds (rightBounds b j k) =
      regionBounds b ∩ {t : Point | coord k ≤ t j} := by
  rcases hj with rfl | rfl
  · rw [rightBounds, if_pos rfl, region_normalize]
    simpa only [regionBounds, coord_max] using
      xyRegion_x_right (coord b.x0) (coord b.x1) (coord b.y0) (coord b.y1) (coord k)
  · rw [rightBounds, if_neg (show (1 : Fin 3) ≠ 0 by decide), region_normalize]
    simpa only [regionBounds, coord_max] using
      xyRegion_y_right (coord b.x0) (coord b.x1) (coord b.y0) (coord b.y1) (coord k)

/-- Original H=DEN/100 and RHO=19*DEN/96, both on the frozen integer mesh. -/
def rootBounds : Bounds :=
  ⟨8053063680, 159383552000, 8053063680, 159383552000⟩

theorem region_rootBounds : regionBounds rootBounds = compactRegion := by
  have hH : coord 8053063680 = (1 / 100 : ℝ) := by
    norm_num [coord, coordinateDenominator]
  have hRho : coord 159383552000 = (19 / 96 : ℝ) := by
    norm_num [coord, coordinateDenominator]
  simpa only [regionBounds, rootBounds, hH, hRho] using xyRegion_root

/-- No leaf is omitted: the actual closed-region list is exactly the integer
path list interpreted geometrically. Axis legality is finite source data. -/
theorem closedLeaves_eq_map_pathBounds (tree : ClosedCutTree) :
    ∀ b : Bounds, xyCuts tree = true →
      closedLeaves tree (regionBounds b) = (pathBounds tree b).map regionBounds := by
  induction tree with
  | leaf =>
      intro b _
      change [regionBounds b] = [regionBounds (normalizeBounds b)]
      rw [region_normalize]
  | split j k left right ihL ihR =>
      intro b hxy
      have hparts : decide (j = 0 ∨ j = 1) = true ∧
          xyCuts left = true ∧ xyCuts right = true := by
        simpa only [xyCuts, Bool.and_eq_true] using hxy
      have hj : j = 0 ∨ j = 1 := of_decide_eq_true hparts.1
      change
        closedLeaves left (regionBounds b ∩ {t : Point | t j ≤ coord k}) ++
          closedLeaves right (regionBounds b ∩ {t : Point | coord k ≤ t j}) =
        (pathBounds left (leftBounds b j k) ++
          pathBounds right (rightBounds b j k)).map regionBounds
      rw [List.map_append, ← region_leftBounds b j k hj,
        ← region_rightBounds b j k hj,
        ihL (leftBounds b j k) hparts.2.1, ihR (rightBounds b j k) hparts.2.2]

/-- Only the four XY fields are consumed by leafRegion. The z placeholders
do not assert a numerical chain, leafGuard, or boxCharge certificate. -/
def toRect (b : Bounds) : Rect :=
  ⟨(b.x0 : ℚ) / 805306368000, (b.x1 : ℚ) / 805306368000,
    (b.y0 : ℚ) / 805306368000, (b.y1 : ℚ) / 805306368000, 0, 0⟩

theorem regionBounds_eq_leafRegion_toRect (b : Bounds) :
    regionBounds b = leafRegion (toRect b) := by
  rw [← xyRegion_eq_leafRegion (toRect b)]
  simp only [regionBounds, toRect, coord_eq_rat]

end
end ImbalancedChen.P4AOriginalCompactIntegerPartition
