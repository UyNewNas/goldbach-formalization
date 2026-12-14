import ImbalancedChen.P5OriginalJointPresievedRejectedCell
import ImbalancedChen.AffinePrimeWallReserve

/-!
F086 V4: literal six-way WholeCell failure-to-strip transport.
SOURCE ONLY / UNCOMPILED / ZERO FORMAL CREDIT.
All strip widths are controlled by the actual half-open fine mesh step.
The adopted mask uses its actual finite paired rectangles, not a surrogate
smooth mask. Rough inner failures use the proper original affine rows.
No arithmetic signed AP saving is asserted here.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open Classical Set
open scoped BigOperators
open PresievedRoughGateMeshReserve
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open U11Integral
open ImbalancedChen.Certificates.PairedV2

def wallWidth (m : ℕ) : ℝ := logPrimeMeshStep 0 1 m

theorem wallWidth_nonneg (m : ℕ) : 0 ≤ wallWidth m :=
  (logPrimeMeshStep_pos (by norm_num : (0 : ℝ) < 1) m).le

theorem fine_coordinate_distance {r m : ℕ} {j : Grid r m}
    {v x : Fin r → ℝ} (hv : v ∈ cell 0 1 m j)
    (hx : x ∈ cell 0 1 m j) (i : Fin r) :
    |v i - x i| ≤ wallWidth m := by
  have h := mem_logPrimeMeshCell.mp hv i
  have h' := mem_logPrimeMeshCell.mp hx i
  have he := logPrimeMeshHi_eq_lo_add_step 0 1 m j i
  unfold wallWidth
  exact abs_le.mpr ⟨by linarith [h.1,h.2,h'.1,h'.2],
    by linarith [h.1,h.2,h'.1,h'.2]⟩

theorem fine_lower_distance {r m : ℕ} {j : Grid r m}
    {v : Fin r → ℝ} (hv : v ∈ cell 0 1 m j) (i : Fin r) :
    0 ≤ v i - logPrimeMeshLo 0 1 m j i ∧
    v i - logPrimeMeshLo 0 1 m j i ≤ wallWidth m := by
  have h := mem_logPrimeMeshCell.mp hv i
  have he := logPrimeMeshHi_eq_lo_add_step 0 1 m j i
  unfold wallWidth
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem fine_upper_distance {r m : ℕ} {j : Grid r m}
    {v : Fin r → ℝ} (hv : v ∈ cell 0 1 m j) (i : Fin r) :
    0 ≤ logPrimeMeshHi 0 1 m j i - v i ∧
    logPrimeMeshHi 0 1 m j i - v i ≤ wallWidth m := by
  have h := mem_logPrimeMeshCell.mp hv i
  have he := logPrimeMeshHi_eq_lo_add_step 0 1 m j i
  unfold wallWidth
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

/-- Four literal faces of an original adopted rectangle. The finite Row
type is the original certificate; no replacement grid is introduced. -/
def adoptedMaskWall (m : ℕ) (v : LogFour) : Prop :=
  ∃ s : FullMask.Row,
    |v 0 - (tLower (FullMask.indices s).1 : ℝ)| ≤ wallWidth m ∨
    |v 0 - (tUpper (FullMask.indices s).1 : ℝ)| ≤ wallWidth m ∨
    |v 1 - (uLower (FullMask.indices s).2 : ℝ)| ≤ wallWidth m ∨
    |v 1 - (uUpper (FullMask.indices s).2 : ℝ)| ≤ wallWidth m

/-- If a point outside the actual union and a point inside it share a
fine cell, one literal rectangle face is within one mesh step. -/
theorem adopted_mask_crossing_wall {m : ℕ} {a : Grid 4 m}
    {v x : LogFour} (hv : v ∈ cell 0 1 m a)
    (hx : x ∈ cell 0 1 m a)
    (hout : (v 0,v 1) ∉ FullMask.P1E0E1.pairRegion)
    (hin : (x 0,x 1) ∈ FullMask.P1E0E1.pairRegion) :
    adoptedMaskWall m v := by
  obtain ⟨s, hs⟩ := hin
  have hn : (v 0,v 1) ∉ FullMask.P1E0E1.pairCell s :=
    fun h => hout ⟨s,h⟩
  change (tLower (FullMask.indices s).1 : ℝ) ≤ x 0 ∧
    x 0 < (tUpper (FullMask.indices s).1 : ℝ) ∧
    (uLower (FullMask.indices s).2 : ℝ) ≤ x 1 ∧
    x 1 < (uUpper (FullMask.indices s).2 : ℝ) at hs
  have h0 := abs_le.mp (fine_coordinate_distance hv hx 0)
  have h1 := abs_le.mp (fine_coordinate_distance hv hx 1)
  refine ⟨s, ?_⟩
  by_cases hl : (tLower (FullMask.indices s).1 : ℝ) ≤ v 0
  · by_cases hu : v 0 < (tUpper (FullMask.indices s).1 : ℝ)
    · by_cases hl' : (uLower (FullMask.indices s).2 : ℝ) ≤ v 1
      · by_cases hu' : v 1 < (uUpper (FullMask.indices s).2 : ℝ)
        · exact (hn ⟨hl,hu,hl',hu'⟩).elim
        · exact Or.inr (Or.inr (Or.inr (abs_le.mpr ⟨by linarith [hs.2.2.2],by linarith [hs.2.2.2]⟩)))
      · exact Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith [hs.2.2.1],by linarith [hs.2.2.1]⟩)))
    · exact Or.inr (Or.inl (abs_le.mpr ⟨by linarith [hs.2.1],by linarith [hs.2.1]⟩))
  · exact Or.inl (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.1]⟩)

/-- Original marked prefix has only its three band faces, ordered
slot collisions, the low/high switch, and actual paired mask faces. -/
def prefixWall (m : ℕ) (v : LogFour) : Prop :=
  |v 3 - 417/5000| ≤ wallWidth m ∨
  |v 1 - 19/125| ≤ wallWidth m ∨
  |v 0 - 59/250| ≤ wallWidth m ∨
  (∃ i j : Fin 4, i < j ∧ |v i - v j| ≤ 2 * wallWidth m) ∨
  |v 0 - 19/125| ≤ wallWidth m ∨ adoptedMaskWall m v

theorem prefix_failure_wall {m : ℕ} {a : Grid 4 m} {v : LogFour}
    (hv : v ∈ cell 0 1 m a)
    (hgood : prefixGeometry FullMask.P1E0E1.pairRegion v)
    (hbad : ¬ ∀ x ∈ cell 0 1 m a,
      prefixGeometry FullMask.P1E0E1.pairRegion x) :
    prefixWall m v := by
  have hx' : ∃ x ∈ cell 0 1 m a,
      ¬ prefixGeometry FullMask.P1E0E1.pairRegion x := by
    by_contra h
    push_neg at h
    exact hbad h
  obtain ⟨x,hx,hxBad⟩ := hx'
  obtain ⟨hv3,hv1,hv0,hvOrder,hvMask⟩ := hgood
  have hdist (i : Fin 4) := abs_le.mp (fine_coordinate_distance hv hx i)
  unfold prefixWall
  by_cases hx3 : (417/5000 : ℝ) ≤ x 3
  · by_cases hx1 : x 1 < (19/125 : ℝ)
    · by_cases hx0 : x 0 < (59/250 : ℝ)
      · by_cases hxo : StrictAnti x
        · have hxmask : ¬ (x 0 < (19/125 : ℝ) ∨
              (x 0,x 1) ∉ FullMask.P1E0E1.pairRegion) :=
            fun h => hxBad ⟨hx3,hx1,hx0,hxo,h⟩
          have hxHi : (19/125 : ℝ) ≤ x 0 :=
            le_of_not_gt (fun h => hxmask (Or.inl h))
          have hxIn : (x 0,x 1) ∈ FullMask.P1E0E1.pairRegion := by
            by_contra h
            exact hxmask (Or.inr h)
          rcases hvMask with hlow | hout
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (abs_le.mpr ⟨by linarith [(hdist 0).1],by linarith [(hdist 0).2]⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (adopted_mask_crossing_wall hv hx hout hxIn)))))
        · have horder : ∃ i j : Fin 4, i < j ∧ x i ≤ x j := by
            by_contra h
            apply hxo
            intro i j hij
            exact lt_of_not_ge (fun hle => h ⟨i,j,hij,hle⟩)
          obtain ⟨i,j,hij,hijx⟩ := horder
          have hijv := hvOrder hij
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,hij,
            abs_le.mpr ⟨by linarith [wallWidth_nonneg m],
              by linarith [(hdist i).2,(hdist j).1]⟩⟩)))
      · exact Or.inr (Or.inr (Or.inl (abs_le.mpr
          ⟨by linarith [(hdist 0).1],by linarith [(hdist 0).2]⟩)))
    · exact Or.inr (Or.inl (abs_le.mpr
        ⟨by linarith [(hdist 1).1],by linarith [(hdist 1).2]⟩))
  · exact Or.inl (abs_le.mpr
      ⟨by linarith [(hdist 3).1],by linarith [(hdist 3).2]⟩)

/-- The actual fixed coarse owner has its own original endpoints. -/
def ownerWall (n m : ℕ) (c : CoarseGrid n) (v : LogFour) : Prop :=
  ∃ i : Fin 4,
    |v i - logPrimeMeshLo
      (U1011OriginalFifteenNativeGridCells.lower : ℝ)
      (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c i| ≤ wallWidth m ∨
    |v i - logPrimeMeshHi
      (U1011OriginalFifteenNativeGridCells.lower : ℝ)
      (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c i| ≤ wallWidth m

theorem owner_failure_wall {n m : ℕ} {c : CoarseGrid n} {a : Grid 4 m}
    {v : LogFour} (hv : v ∈ cell 0 1 m a)
    (howner : v ∈ U1011OriginalFifteenNativeGridCells.cell n c)
    (hbad : ¬ cell 0 1 m a ⊆ U1011OriginalFifteenNativeGridCells.cell n c) :
    ownerWall n m c v := by
  have hx' : ∃ x ∈ cell 0 1 m a,
      x ∉ U1011OriginalFifteenNativeGridCells.cell n c := by
    by_contra h
    push_neg at h
    exact hbad h
  obtain ⟨x,hx,hxBad⟩ := hx'
  change x ∉ logPrimeMeshCell
    (U1011OriginalFifteenNativeGridCells.lower : ℝ)
    (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c at hxBad
  change v ∈ logPrimeMeshCell
    (U1011OriginalFifteenNativeGridCells.lower : ℝ)
    (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c at howner
  have hfail : ∃ i : Fin 4, ¬ (logPrimeMeshLo
      (U1011OriginalFifteenNativeGridCells.lower : ℝ)
      (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c i ≤ x i ∧
      x i < logPrimeMeshHi
        (U1011OriginalFifteenNativeGridCells.lower : ℝ)
        (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c i) := by
    by_contra h
    apply hxBad
    apply mem_logPrimeMeshCell.mpr
    intro i
    by_contra hi
    exact h ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hfail
  have hh := mem_logPrimeMeshCell.mp howner i
  have hd := abs_le.mp (fine_coordinate_distance hv hx i)
  refine ⟨i,?_⟩
  by_cases hlow : logPrimeMeshLo
      (U1011OriginalFifteenNativeGridCells.lower : ℝ)
      (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c i ≤ x i
  · have hhigh : ¬ x i < logPrimeMeshHi
        (U1011OriginalFifteenNativeGridCells.lower : ℝ)
        (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c i :=
      fun h => hi ⟨hlow,h⟩
    exact Or.inr (abs_le.mpr ⟨by linarith [hh.2],by linarith [hh.2]⟩)
  · exact Or.inl (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.1]⟩)

/-- All six rejected fields become literal fixed-width strips once the
actual source point belongs to its owner and satisfies the original gates.
The two vectors are the actual marked and rough log vectors. -/
theorem rejected_wholeCell_wall_union {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {k : Key n m r} {v : LogFour} {u : Fin r → ℝ}
    (htag : U1011OriginalSixteenStaticCellWinner.chosenTag
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) ≠ 0)
    (hv : v ∈ cell 0 1 m k.2.1) (hu : u ∈ cell 0 1 m k.2.2)
    (hp : prefixGeometry FullMask.P1E0E1.pairRegion v)
    (ho : v ∈ U1011OriginalFifteenNativeGridCells.cell n k.1)
    (hr : u ∈ roughRegion r (cellEll n eta k.1))
    (hl : ∀ i, rho ≤ u i) (hh : ∀ i, u i < cellZeta n eta k.1)
    (hm : ∀ i, cellZeta n eta k.1 ≤ v i)
    (hreject : ¬ WholeCell eta rho FullMask.P1E0E1.pairRegion k.1 k.2.1 k.2.2) :
    prefixWall m v ∨ ownerWall n m k.1 v ∨
    wallReserve r 0 1 (cellEll n eta k.1) m u ∨
    (∃ i, |u i - rho| ≤ wallWidth m) ∨
    (∃ i, |u i - cellZeta n eta k.1| ≤ wallWidth m) ∨
    (∃ i, |v i - cellZeta n eta k.1| ≤ wallWidth m) := by
  rcases wholeCell_rejection_cases htag hreject with h | h | h | h | h | h
  · exact Or.inl (prefix_failure_wall hv hp h)
  · exact Or.inr (Or.inl (owner_failure_wall hv ho h))
  · have hout : k.2.2 ∈ outerCells r 0 1 (cellEll n eta k.1) m :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,hr⟩
    exact Or.inr (Or.inr (Or.inl (crossing_cell_wall (by norm_num) hout h hu)))
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hd := fine_lower_distance hu i
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,
      abs_le.mpr ⟨by linarith [hl i,wallWidth_nonneg m],by linarith [hd.2]⟩⟩)))
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hd := fine_upper_distance hu i
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,
      abs_le.mpr ⟨by linarith [hd.2],by linarith [hh i,wallWidth_nonneg m]⟩⟩))))
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hd := fine_lower_distance hv i
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,
      abs_le.mpr ⟨by linarith [hm i,wallWidth_nonneg m],by linarith [hd.2]⟩⟩))))

#print axioms adopted_mask_crossing_wall
#print axioms prefix_failure_wall
#print axioms owner_failure_wall
#print axioms rejected_wholeCell_wall_union

end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
