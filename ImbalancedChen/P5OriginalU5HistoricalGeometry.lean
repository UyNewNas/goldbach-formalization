import ImbalancedChen.P5OriginalU5HistoricalMoments
import ImbalancedChen.P5OriginalU5CellAffineQueries
import ImbalancedChen.P5OriginalU5HistoricalOrdinary
import ImbalancedChen.P5OriginalU5HistoricalCorrection

/-! Rational affine endpoint tests for the historical enhanced U5 cells.
The author's larger prime coordinate is the second Lean coordinate. -/

namespace ImbalancedChen.P5OriginalU5HistoricalGeometry

open Set MeasureTheory
open Certificates.P2HistoricQ80DefectLookup (I80 Plane Q affineRange ordinaryPlane₀ ordinaryPlane₁
  bankDefectLookup defectLookup)
open Part5OriginalUpsilon5CausalDictionary P5OriginalU5PairMesh
open P5OriginalU5CellAffineQueries P5OriginalU5HistoricalMoments
open P5OriginalU5HistoricalOrdinary P5OriginalU5HistoricalCorrection
open P5OriginalU5CellLowerBound (mass cell_integral_ge_of_affine_chord)
open scoped BigOperators

def boxRange (m : ℕ) (p : Index m) (plane : Plane) : ℚ × ℚ :=
  affineRange plane (endpointQ m p.2.val) (endpointQ m (p.2.val + 1))
    (endpointQ m p.1.val) (endpointQ m (p.1.val + 1))

noncomputable def planeAt (plane : Plane) (x : Fin 2 → ℝ) : ℝ :=
  (plane.c : ℝ) + (plane.b : ℝ) * x 1 + (plane.d : ℝ) * x 0

private theorem cast_coeff_corners (b l r : ℚ) (h : l ≤ r) :
    ((b * (if 0 ≤ b then l else r) : ℚ) : ℝ) = min ((b : ℝ) * l) ((b : ℝ) * r) ∧
    ((b * (if 0 ≤ b then r else l) : ℚ) : ℝ) = max ((b : ℝ) * l) ((b : ℝ) * r) := by
  have hreal : (l : ℝ) ≤ r := by exact_mod_cast h
  by_cases hb : 0 ≤ b
  · have hbR : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    have hmul := mul_le_mul_of_nonneg_left hreal hbR
    constructor
    · rw [if_pos hb, Rat.cast_mul, min_eq_left hmul]
    · rw [if_pos hb, Rat.cast_mul, max_eq_right hmul]
  · have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb)
    have hmul := mul_le_mul_of_nonpos_left hreal hbR
    constructor
    · rw [if_neg hb, Rat.cast_mul, min_eq_right hmul]
    · rw [if_neg hb, Rat.cast_mul, max_eq_left hmul]

private theorem cast_boxRange {m : ℕ} (hm : 0 < m) (p : Index m) (plane : Plane) :
    ((boxRange m p plane).1 : ℝ) = lowerEndpoint m p (plane.c : ℝ) plane.d plane.b ∧
    ((boxRange m p plane).2 : ℝ) = upperEndpoint m p (plane.c : ℝ) plane.d plane.b := by
  have hendpoint (i : Fin m) : endpointQ m i.val ≤ endpointQ m (i.val + 1) := by
    have hreal : (endpointQ m i.val : ℝ) ≤ (endpointQ m (i.val + 1) : ℝ) := by
      simpa only [cast_endpointQ] using (endpoint_bounds hm i).2.1.le
    exact_mod_cast hreal
  have ht := cast_coeff_corners plane.b _ _ (hendpoint p.2)
  have hu := cast_coeff_corners plane.d _ _ (hendpoint p.1)
  constructor
  · simp only [boxRange, affineRange, lowerEndpoint, Rat.cast_add, ht.1, hu.1, cast_endpointQ]
    ring
  · simp only [boxRange, affineRange, upperEndpoint, Rat.cast_add, ht.2, hu.2, cast_endpointQ]
    ring

theorem planeAt_mem_boxRange {m : ℕ} (hm : 0 < m) {p : Index m} {x : Fin 2 → ℝ}
    (hx : x ∈ cell m p) (plane : Plane) :
    planeAt plane x ∈ Icc ((boxRange m p plane).1 : ℝ) ((boxRange m p plane).2 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := cast_boxRange hm p plane
  have he : planeAt plane x = (plane.c : ℝ) + (plane.d : ℝ) * x 0 + (plane.b : ℝ) * x 1 := by
    unfold planeAt
    ring
  rw [he, hlo, hhi]
  exact affine_mem_cell_bounds hx _ _ _

theorem planeAt_le_of_difference_range {m : ℕ} (hm : 0 < m) {p : Index m} {x : Fin 2 → ℝ}
    (hx : x ∈ cell m p) {plane rival : Plane} (hc : (boxRange m p (plane.sub rival)).2 ≤ 0) :
    planeAt plane x ≤ planeAt rival x := by
  have hcR : ((boxRange m p (plane.sub rival)).2 : ℝ) ≤ 0 := by exact_mod_cast hc
  have hd := (planeAt_mem_boxRange hm hx (plane.sub rival)).2.trans hcR
  simp only [planeAt, Plane.sub, Rat.cast_sub] at hd ⊢
  nlinarith only [hd]

def enhancedPlane₀ : Plane := ⟨1 / 2, -1 / 2, -1 / 2⟩
def enhancedPlane₁ : Plane := ⟨57 / 64, -5 / 2, -5 / 2⟩
def capPlane : Plane := ⟨153 / 256 - (3 / 8) * (417 / 5000), -1, -1⟩

/-- The five literal planes, with their historical min/max arrangement,
evaluate to the actual enhanced residual throughout the original triangle. -/
theorem residual_eq_historical_planes {x : Fin 2 → ℝ} (hx : x ∈ triangle) :
    residual x = max (min (planeAt ordinaryPlane₀ x) (planeAt ordinaryPlane₁ x))
      (max (min (planeAt enhancedPlane₀ x) (planeAt enhancedPlane₁ x)) (planeAt capPlane x)) := by
  have hcube : x ∈ currentCube := (triangle_subset_closedTriangle hx).1
  have ht := (mem_triangle.mp hx).2.2
  have hord : planeAt ordinaryPlane₀ x ≤ planeAt ordinaryPlane₁ x := by
    norm_num [h] at ht
    norm_num [planeAt, ordinaryPlane₀, ordinaryPlane₁]
    linarith only [ht]
  have ha : planeAt ordinaryPlane₀ x = residualAffine 0 x := by
    norm_num [planeAt, ordinaryPlane₀, residualAffine, residualOffset, residualSlope]
    ring
  have hb : planeAt enhancedPlane₀ x = residualAffine 1 x := by
    norm_num [planeAt, enhancedPlane₀, residualAffine, residualOffset, residualSlope]
    ring
  have hc : planeAt enhancedPlane₁ x = residualAffine 2 x := by
    rw [residualAffine_eq_coeffs]
    change planeAt enhancedPlane₁ x = (57 / 64 : ℝ) + (-5 / 2) * x 0 + (-5 / 2) * x 1
    norm_num [planeAt, enhancedPlane₁]
    ring
  have hd : planeAt capPlane x = residualAffine 3 x := by
    rw [residualAffine_eq_coeffs]
    change planeAt capPlane x = VariableEnvelope.B a + (-1) * x 0 + (-1) * x 1
    norm_num [planeAt, capPlane, VariableEnvelope.B, VariableEnvelope.cap, a]
    ring
  rw [min_eq_left hord, ha, hb, hc, hd]
  exact residual_eq_affine_circuit hcube

def residualRangeQ (m : ℕ) (p : Index m) : ℚ × ℚ :=
  let r₀ := boxRange m p ordinaryPlane₀
  let r₁ := boxRange m p ordinaryPlane₁
  let r₂ := boxRange m p enhancedPlane₀
  let r₃ := boxRange m p enhancedPlane₁
  let r₄ := boxRange m p capPlane
  (max (min r₀.1 r₁.1) (max (min r₂.1 r₃.1) r₄.1),
    max (min r₀.2 r₁.2) (max (min r₂.2 r₃.2) r₄.2))

/-- The literal historical rational endpoints enclose every point of the
cell, including those in a strict diagonal cell. -/
theorem residual_mem_residualRangeQ {m : ℕ} (hm : 0 < m) {p : Index m} {x : Fin 2 → ℝ}
    (hx : x ∈ cell m p) :
    residual x ∈ Icc ((residualRangeQ m p).1 : ℝ) ((residualRangeQ m p).2 : ℝ) := by
  have h₀ := planeAt_mem_boxRange hm hx ordinaryPlane₀
  have h₁ := planeAt_mem_boxRange hm hx ordinaryPlane₁
  have h₂ := planeAt_mem_boxRange hm hx enhancedPlane₀
  have h₃ := planeAt_mem_boxRange hm hx enhancedPlane₁
  have h₄ := planeAt_mem_boxRange hm hx capPlane
  rw [residual_eq_historical_planes (cell_subset_triangle hm p hx)]
  simp only [residualRangeQ, Rat.cast_min, Rat.cast_max, mem_Icc]
  exact ⟨max_le_max (min_le_min h₀.1 h₁.1) (max_le_max (min_le_min h₂.1 h₃.1) h₄.1),
    max_le_max (min_le_min h₀.2 h₁.2) (max_le_max (min_le_min h₂.2 h₃.2) h₄.2)⟩

private abbrev aQ := Certificates.P2HistoricQ80DefectLookup.a

theorem argument_mem_historical_query {m : ℕ} (hm : 0 < m) {p : Index m} {x : Fin 2 → ℝ}
    (hx : x ∈ cell m p) :
    argument x ∈ Icc (((residualRangeQ m p).1 / aQ : ℚ) : ℝ)
      (((residualRangeQ m p).2 / aQ : ℚ) : ℝ) := by
  have hcast : (aQ : ℝ) = a := by norm_num [aQ, Certificates.P2HistoricQ80DefectLookup.a, a]
  have ha : 0 ≤ a := by norm_num [a]
  have hr := residual_mem_residualRangeQ hm hx
  rw [Rat.cast_div, Rat.cast_div, hcast]
  exact ⟨div_le_div_of_nonneg_right hr.1 ha, div_le_div_of_nonneg_right hr.2 ha⟩

def correctionQueryQ80 (m : ℕ) (p : Index m) : I80 :=
  I80.ofEnclosure ⟨(residualRangeQ m p).1 / aQ, (residualRangeQ m p).2 / aQ⟩

def correctionQ80 (m : ℕ) (p : Index m) : I80 :=
  (((I80.point 4).mul (bankDefectLookup (correctionQueryQ80 m p))).mul (massQ80 m p)).div
    (I80.point (residualRangeQ m p).2)

private noncomputable def correctionLower (m : ℕ) (p : Index m) : ℝ :=
  (4 * ((bankDefectLookup (correctionQueryQ80 m p)).decodeLo : ℝ) /
    ((residualRangeQ m p).2 : ℝ)) * mass m p

private theorem historicalLookup_le_adopted {m : ℕ} (hm : 0 < m) {p : Index m}
    {x : Fin 2 → ℝ} (hx : x ∈ cell m p) :
    ((bankDefectLookup (correctionQueryQ80 m p)).decodeLo : ℝ) ≤ adoptedH248Floor (argument x) :=
  bankDefectLookup_le_adoptedFloor_on_domain (correctionQueryQ80 m p)
    (argument_mem (cell_subset_triangle hm p hx))
    (I80.ofEnclosure_contains (argument_mem_historical_query hm hx))

private theorem correctionQ80_bound {m : ℕ} (hm : 0 < m) (p : Index m) (hp : p.1 ≤ p.2)
    (hden : 0 < (I80.point (residualRangeQ m p).2).lo) :
    ((correctionQ80 m p).decodeLo : ℝ) ≤ correctionLower m p := by
  have hv : (bankDefectLookup (correctionQueryQ80 m p)).Contains
      ((bankDefectLookup (correctionQueryQ80 m p)).decodeLo : ℝ) := by
    unfold bankDefectLookup defectLookup
    split <;> exact ⟨le_rfl, le_rfl⟩
  have hmom := (cellMomentsQ80_contains hm p hp).1
  have hcorr := I80.div_contains (I80.mul_contains
    (I80.mul_contains (I80.point_contains (4 : ℚ)) hv) hmom)
    (I80.point_contains (residualRangeQ m p).2) hden
  have hl := hcorr.1
  change ((correctionQ80 m p).decodeLo : ℝ) ≤ _ at hl
  calc
    _ ≤ (4 * ((bankDefectLookup (correctionQueryQ80 m p)).decodeLo : ℝ) * mass m p) /
          ((residualRangeQ m p).2 : ℝ) := by
      simpa only [Rat.cast_ofNat] using hl
    _ = _ := by unfold correctionLower; ring

private theorem flatOrdinary_add_correctionLower_le {m : ℕ} (hm : 0 < m) (p : Index m)
    (hp : p.1 ≤ p.2) (hquery : 2 ≤ (residualRangeQ m p).1 / aQ) :
    ((flatOrdinaryQ80 m p (residualRangeQ m p).1).decodeLo : ℝ) + correctionLower m p ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i :=
  flatOrdinaryQ80_add_correction_le hm p hp (residualRangeQ m p).1 hquery
    (fun _ hx => (argument_mem_historical_query hm hx).1)
    (bankDefectLookup_decodeLo_nonneg (correctionQueryQ80 m p)) (fun _ hx =>
      historicalLookup_le_adopted hm hx) (fun _ hx => (residual_mem_residualRangeQ hm hx).2)

/-- The source's flat ordinary candidate and directed closed-cell H248
correction add to a lower bound on the actual adopted cell integral. -/
theorem flatCellQ80_le {m : ℕ} (hm : 0 < m) (p : Index m) (hp : p.1 ≤ p.2)
    (hquery : 2 ≤ (residualRangeQ m p).1 / aQ)
    (hden : 0 < (I80.point (residualRangeQ m p).2).lo) :
    ((flatOrdinaryQ80 m p (residualRangeQ m p).1).decodeLo : ℝ) +
      ((correctionQ80 m p).decodeLo : ℝ) ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i :=
  (add_le_add_right (correctionQ80_bound hm p hp hden) _).trans
    (flatOrdinary_add_correctionLower_le hm p hp hquery)

private def tentBranches : List (Plane × Plane) :=
  [(ordinaryPlane₀, ordinaryPlane₁), (ordinaryPlane₁, ordinaryPlane₀),
    (enhancedPlane₀, enhancedPlane₁), (enhancedPlane₁, enhancedPlane₀)]

/-- A tent branch is retained only if it is minimal throughout the box.
The cap plane is always available. -/
def chordPlanes (m : ℕ) (p : Index m) : List Plane :=
  (tentBranches.filter (fun (plane, rival) => (boxRange m p (plane.sub rival)).2 ≤ 0)).map
    Prod.fst ++ [capPlane]

theorem chordPlane_le_residual {m : ℕ} (hm : 0 < m) {p : Index m} {x : Fin 2 → ℝ}
    (hx : x ∈ cell m p) {plane : Plane} (hplane : plane ∈ chordPlanes m p) :
    planeAt plane x ≤ residual x := by
  rw [residual_eq_historical_planes (cell_subset_triangle hm p hx)]
  rcases List.mem_append.mp hplane with h | h
  · obtain ⟨⟨candidate, rival⟩, hpair, rfl⟩ := List.mem_map.mp h
    have hc : (boxRange m p (candidate.sub rival)).2 ≤ 0 := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hpair).2
    have hle := planeAt_le_of_difference_range hm hx hc
    have hbranches := (List.mem_filter.mp hpair).1
    simp only [tentBranches, List.mem_cons, List.not_mem_nil, or_false] at hbranches
    rcases hbranches with h | h | h | h
    · cases h
      exact (le_min le_rfl hle).trans (le_max_left _ _)
    · cases h
      exact (le_min hle le_rfl).trans (le_max_left _ _)
    · cases h
      exact (le_min le_rfl hle).trans ((le_max_left _ _).trans (le_max_right _ _))
    · cases h
      exact (le_min hle le_rfl).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [List.mem_singleton.mp h]
    exact (le_max_right _ _).trans (le_max_right _ _)

private theorem boxRange_ordered {m : ℕ} (hm : 0 < m) (p : Index m) (plane : Plane) :
    (boxRange m p plane).1 ≤ (boxRange m p plane).2 := by
  have ⟨hl, hr⟩ := cast_boxRange hm p plane
  suffices ((boxRange m p plane).1 : ℝ) ≤ ((boxRange m p plane).2 : ℝ) by
    exact_mod_cast this
  rw [hl, hr, lowerEndpoint, upperEndpoint]
  exact add_le_add (add_le_add_right ((min_le_left _ _).trans (le_max_left _ _)) _)
    ((min_le_left _ _).trans (le_max_left _ _))

private theorem chordPlane_query {m : ℕ} (hm : 0 < m) {p : Index m} {x : Fin 2 → ℝ}
    (hx : x ∈ cell m p) {plane : Plane} (hp : plane ∈ chordPlanes m p) :
    let s := (plane.c : ℝ) / a + ((plane.d : ℝ) / a) * x 0 + ((plane.b : ℝ) / a) * x 1
    s ∈ Icc (((boxRange m p plane).1 / aQ : ℚ) : ℝ)
        (((boxRange m p plane).2 / aQ : ℚ) : ℝ) ∧ s ≤ argument x := by
  have hcast : (aQ : ℝ) = a := by norm_num [aQ, Certificates.P2HistoricQ80DefectLookup.a, a]
  have ha : 0 ≤ a := by norm_num [a]
  have he : (plane.c : ℝ) / a + ((plane.d : ℝ) / a) * x 0 + ((plane.b : ℝ) / a) * x 1 =
      planeAt plane x / a := by unfold planeAt; ring
  have hrange := planeAt_mem_boxRange hm hx plane
  simp only [he, Rat.cast_div, hcast]
  exact ⟨⟨div_le_div_of_nonneg_right hrange.1 ha, div_le_div_of_nonneg_right hrange.2 ha⟩,
    div_le_div_of_nonneg_right (chordPlane_le_residual hm hx hp) ha⟩

/-- The source skips endpoints below two and constant planes. Since the
endpoints are ordered, a nonconstant range has strictly positive width. -/
def eligibleChordPlanes (m : ℕ) (p : Index m) : List Plane :=
  (chordPlanes m p).filter fun plane =>
    let (lo, hi) := boxRange m p plane
    decide (2 * aQ ≤ lo ∧ hi ≠ lo)

private theorem chordOrdinary_add_correctionLower_le {m : ℕ} (hm : 0 < m) (p : Index m)
    (hp : p.1 ≤ p.2)
    {plane : Plane} (hplane : plane ∈ eligibleChordPlanes m p)
    (hchord : 0 < (I80.point ((boxRange m p plane).2 - (boxRange m p plane).1)).lo) :
    ((chordOrdinaryQ80 m p plane (boxRange m p plane).1 (boxRange m p plane).2).decodeLo : ℝ) +
      correctionLower m p ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i := by
  obtain ⟨hbranch, hguard⟩ := List.mem_filter.mp hplane
  have ⟨hlo, hne⟩ : 2 * aQ ≤ (boxRange m p plane).1 ∧
      (boxRange m p plane).2 ≠ (boxRange m p plane).1 := of_decide_eq_true hguard
  have haQ : 0 < aQ := by norm_num [aQ, Certificates.P2HistoricQ80DefectLookup.a]
  have hquery := (le_div_iff₀ haQ).mpr hlo
  have hspan := (boxRange_ordered hm p plane).lt_of_ne hne.symm
  exact chordOrdinaryQ80_add_correction_le hm p hp plane _ _ hquery hspan hchord
    (fun _ hx => chordPlane_query hm hx hbranch)
    (bankDefectLookup_decodeLo_nonneg (correctionQueryQ80 m p))
    (fun _ hx => historicalLookup_le_adopted hm hx) (fun _ hx => (residual_mem_residualRangeQ hm hx).2)

/-- A retained historical chord plus the directed H248 correction is a
lower bound on the actual adopted cell integral. -/
theorem chordCellQ80_le {m : ℕ} (hm : 0 < m) (p : Index m) (hp : p.1 ≤ p.2)
    {plane : Plane} (hplane : plane ∈ eligibleChordPlanes m p)
    (hchord : 0 < (I80.point ((boxRange m p plane).2 - (boxRange m p plane).1)).lo)
    (hden : 0 < (I80.point (residualRangeQ m p).2).lo) :
    ((chordOrdinaryQ80 m p plane (boxRange m p plane).1 (boxRange m p plane).2).decodeLo : ℝ) +
      ((correctionQ80 m p).decodeLo : ℝ) ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i :=
  (add_le_add_right (correctionQ80_bound hm p hp hden) _).trans
    (chordOrdinary_add_correctionLower_le hm p hp hplane hchord)

private noncomputable def decode (n : ℤ) : ℝ := (n : ℝ) / (Q : ℝ)

private theorem decode_eq_cast (n : ℤ) :
    ((I80.raw n).decodeLo : ℝ) = decode n := by simp [I80.decodeLo, I80.raw, decode]

private theorem decode_max (x y : ℤ) : decode (max x y) = max (decode x) (decode y) := by
  have hmono : Monotone decode := fun _ _ h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hmono h)]
  · rw [max_eq_left h, max_eq_left (hmono h)]

private theorem decode_zero : decode 0 = 0 := by simp [decode]

private theorem decode_add (x y : ℤ) : decode (x + y) = decode x + decode y := by
  simp only [decode, Int.cast_add, add_div]

private theorem correctionLower_nonneg {m : ℕ} (hm : 0 < m) (p : Index m)
    (hden : 0 < (I80.point (residualRangeQ m p).2).lo) : 0 ≤ correctionLower m p := by
  have hmass : 0 ≤ mass m p := by
    apply setIntegral_nonneg (measurableSet_cell m p)
    intro x hx
    apply Finset.prod_nonneg
    intro i _
    exact one_div_nonneg.mpr ((show 0 ≤ a by norm_num [a]).trans
      ((triangle_subset_closedTriangle (cell_subset_triangle hm p hx)).1 i (mem_univ _)).1)
  have hpos : 0 < decode (I80.point (residualRangeQ m p).2).lo :=
    div_pos (by exact_mod_cast hden) (by norm_num [Q])
  have htop := hpos.trans_le (show decode (I80.point (residualRangeQ m p).2).lo ≤
    ((residualRangeQ m p).2 : ℝ) by
    rw [← decode_eq_cast]
    exact (I80.point_contains (residualRangeQ m p).2).1)
  have hv := bankDefectLookup_decodeLo_nonneg (correctionQueryQ80 m p)
  unfold correctionLower
  positivity

private theorem correctionLower_le_integral {m : ℕ} (hm : 0 < m) (p : Index m) :
    correctionLower m p ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i := by
  have hs := (P2HistoricSieveStateInduction.sf_contains_normalized_lower (q := 2) le_rfl).1
  have hf₂ : 0 ≤ thirdTailLowerFactor (2 : ℝ) := by
    have hzero : (P2HistoricSieveTableSemantics.sf 16384 8 (2 : ℚ)).enclosure.lower = 0 := by
      decide +kernel
    simpa only [hzero, Rat.cast_zero, Rat.cast_ofNat] using hs
  have hf₃ : 0 ≤ thirdTailLowerFactor (3 : ℝ) :=
    hf₂.trans (sub_nonneg.mp (thirdTailLowerFactor_difference (show (2 : ℝ) ≤ 2 by rfl)
      (show (2 : ℝ) ≤ 3 by norm_num)).1)
  have hbound := cell_integral_ge_of_affine_chord (p := p) (c := 2) (b := 0) (d := 0)
    (lo := 2) (hi := 3) (fLo := 0) (fHi := 0) hm le_rfl (by norm_num) (by
      intro x hx
      simp only [zero_mul, add_zero]
      exact ⟨⟨le_rfl, by norm_num⟩, (argument_mem (cell_subset_triangle hm p hx)).1⟩)
    hf₂ hf₃ (bankDefectLookup_decodeLo_nonneg (correctionQueryQ80 m p))
    (fun _ hx => historicalLookup_le_adopted hm hx) (fun _ hx => (residual_mem_residualRangeQ hm hx).2)
  simpa only [correctionLower, zero_mul, zero_add, zero_div, mul_zero] using hbound

private def chordNumerator (m : ℕ) (p : Index m) (plane : Plane) : ℤ :=
  (chordOrdinaryQ80 m p plane (boxRange m p plane).1 (boxRange m p plane).2).lo

private def flatNumerator (m : ℕ) (p : Index m) : ℤ :=
  (flatOrdinaryQ80 m p (residualRangeQ m p).1).lo

/-- The historical five-plane selection, followed by the two independent
zero clamps. The result is the numerator before division by 2^80. -/
def cellNumerator (m : ℕ) (p : Index m) : ℤ :=
  max 0 (((eligibleChordPlanes m p).map (chordNumerator m p)).foldl max (flatNumerator m p)) +
    max 0 (correctionQ80 m p).lo

private theorem foldl_decode_add_le (l : List ℤ) {initial : ℤ} {c t : ℝ}
    (hi : decode initial + c ≤ t) (hl : ∀ n ∈ l, decode n + c ≤ t) :
    decode (l.foldl max initial) + c ≤ t := by
  induction l generalizing initial with
  | nil => exact hi
  | cons n l ih =>
    apply ih _ (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    rw [decode_max, ← max_add_add_right]
    exact max_le hi (hl n List.mem_cons_self)

/-- The whole row expression bounds the actual weighted cell integral.
The guards match the positive arguments of the source interval divisions. -/
theorem cellNumerator_le {m : ℕ} (hm : 0 < m) (p : Index m) (hp : p.1 ≤ p.2)
    (hquery : 2 ≤ (residualRangeQ m p).1 / aQ)
    (hden : 0 < (I80.point (residualRangeQ m p).2).lo)
    (hchord : ∀ plane ∈ eligibleChordPlanes m p,
      0 < (I80.point ((boxRange m p plane).2 - (boxRange m p plane).1)).lo) :
    (cellNumerator m p : ℝ) / (Q : ℝ) ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i := by
  change decode (cellNumerator m p) ≤ _
  have hdecode (n : I80) : (n.decodeLo : ℝ) = decode n.lo := decode_eq_cast n.lo
  have hc := correctionQ80_bound hm p hp hden
  rw [hdecode] at hc
  have hcorr := max_le (correctionLower_nonneg hm p hden) hc
  rw [cellNumerator, decode_add, decode_max, decode_max, decode_zero]
  refine (add_le_add_right hcorr _).trans ?_
  rw [← max_add_add_right, zero_add]
  apply max_le (correctionLower_le_integral hm p)
  apply foldl_decode_add_le
  · simpa only [flatNumerator, ← hdecode] using flatOrdinary_add_correctionLower_le hm p hp hquery
  · intro n hn
    obtain ⟨plane, hplane, rfl⟩ := List.mem_map.mp hn
    simpa only [chordNumerator, ← hdecode] using
      chordOrdinary_add_correctionLower_le hm p hp hplane (hchord plane hplane)

/-- These tests involve only rational geometry and directed endpoint
rounding, so they can be checked without evaluating the historical sieve. -/
def validCell (m : ℕ) (p : Index m) : Bool :=
  decide (2 ≤ (residualRangeQ m p).1 / aQ) &&
    decide (0 < (I80.point (residualRangeQ m p).2).lo) &&
    (eligibleChordPlanes m p).all fun plane =>
      decide (0 < (I80.point ((boxRange m p plane).2 - (boxRange m p plane).1)).lo)

theorem cellNumerator_le_of_valid {m : ℕ} (hm : 0 < m) (p : Index m) (hp : p.1 ≤ p.2)
    (hv : validCell m p = true) :
    (cellNumerator m p : ℝ) / (Q : ℝ) ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i := by
  simp only [validCell, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  exact cellNumerator_le hm p hp hv.1.1 hv.1.2 hv.2

def totalNumerator (m : ℕ) : ℤ := ∑ p ∈ orderedIndices m, cellNumerator m p

/-- Summing the original rows bounds the original integral over the
disjoint half-open mesh, including its diagonal cells. -/
theorem totalNumerator_le {m : ℕ} (hm : 0 < m) (hv : ∀ p ∈ orderedIndices m, validCell m p = true) :
    (totalNumerator m : ℝ) / (Q : ℝ) ≤ integral adoptedH248Floor := by
  rw [integral_eq_canonical, adopted_integral_eq_sum_cells hm, totalNumerator, Int.cast_sum,
    Finset.sum_div]
  exact Finset.sum_le_sum fun p hp =>
    cellNumerator_le_of_valid hm p (mem_orderedIndices.mp hp) (hv p hp)

private theorem chordPlane_slopes {m : ℕ} {p : Index m} {plane : Plane}
    (hp : plane ∈ chordPlanes m p) : plane.b ≤ -(1 / 2) ∧ plane.d ≤ -(1 / 2) := by
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨⟨branch, rival⟩, ht, rfl⟩ := List.mem_map.mp hp
    have ht := (List.mem_filter.mp ht).1
    simp only [tentBranches, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht | ht | ht <;> cases ht <;>
      norm_num [ordinaryPlane₀, ordinaryPlane₁, enhancedPlane₀, enhancedPlane₁]
  · rw [List.mem_singleton.mp hp]
    norm_num [capPlane]

private theorem endpointQ_width512 (i : Fin 512) :
    endpointQ 512 (i.val + 1) - endpointQ 512 i.val = 343 / 2560000 := by
  simp only [endpointQ, Nat.cast_add, Nat.cast_one]
  ring

private theorem point_lo_pos_of_one_le {r : ℚ} (hr : 1 ≤ r * Q) : 0 < (I80.point r).lo :=
  lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) (Int.le_floor.mpr hr)

/-- The original mesh satisfies all interval guards, including the
denominators of every chord admitted by the source tests. -/
theorem validCell_512 (p : Index 512) : validCell 512 p = true := by
  have hend (i : Fin 512) : endpointQ 512 (i.val + 1) ≤ 19 / 125 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [cast_endpointQ]
    simpa only [h, Rat.cast_div, Rat.cast_ofNat] using
      (endpoint_bounds (by decide : 0 < 512) i).2.2
  have hcap : 2 * aQ ≤ (boxRange 512 p capPlane).1 := by
    norm_num [aQ, Certificates.P2HistoricQ80DefectLookup.a, boxRange, affineRange, capPlane]
    linarith only [hend p.1, hend p.2]
  have hlow : 2 * aQ ≤ (residualRangeQ 512 p).1 :=
    hcap.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhigh : 2 * aQ ≤ (residualRangeQ 512 p).2 :=
    (hcap.trans (boxRange_ordered (by decide) p capPlane)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have haQ : 0 < aQ := by norm_num [aQ, Certificates.P2HistoricQ80DefectLookup.a]
  simp only [validCell, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨(le_div_iff₀ haQ).mpr hlow, point_lo_pos_of_one_le ?_⟩, ?_⟩
  · exact (show (1 : ℚ) ≤ (2 * aQ) * Q by
      norm_num [aQ, Certificates.P2HistoricQ80DefectLookup.a, Q]).trans
        (mul_le_mul_of_nonneg_right hhigh (by positivity))
  · intro plane hplane
    obtain ⟨hb, hd⟩ := chordPlane_slopes (List.mem_filter.mp hplane).1
    have hb' : ¬ 0 ≤ plane.b := by linarith only [hb]
    have hd' : ¬ 0 ≤ plane.d := by linarith only [hd]
    have hwidth : (boxRange 512 p plane).2 - (boxRange 512 p plane).1 =
        -(plane.b + plane.d) * (343 / 2560000) := by
      simp only [boxRange, affineRange, if_neg hb', if_neg hd']
      calc
        _ = -plane.b * (endpointQ 512 (p.2.val + 1) - endpointQ 512 p.2.val) +
            -plane.d * (endpointQ 512 (p.1.val + 1) - endpointQ 512 p.1.val) := by ring
        _ = _ := by rw [endpointQ_width512, endpointQ_width512]; ring
    apply point_lo_pos_of_one_le
    rw [hwidth]
    have hsum : 1 ≤ -(plane.b + plane.d) := by linarith only [hb, hd]
    calc
      1 ≤ (1 : ℚ) * (343 / 2560000) * Q := by norm_num [Q]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsum (by norm_num)) (by positivity)

theorem totalNumerator_512_le : (totalNumerator 512 : ℝ) / (Q : ℝ) ≤ integral adoptedH248Floor :=
  totalNumerator_le (by decide) (fun p _ => validCell_512 p)

end ImbalancedChen.P5OriginalU5HistoricalGeometry
