import ImbalancedChen.P2HistoricSieveStateInduction
import ImbalancedChen.P5OriginalU5HistoricalMoments

/-! Directed evaluation of the ordinary contribution on an original U5
mesh cell, using the historical sieve query at the lower residual bound. -/

namespace ImbalancedChen.P5OriginalU5HistoricalOrdinary

open Set MeasureTheory
open P2HistoricSieveStateInduction (sf_contains_normalized_lower)
open P2HistoricSieveTableSemantics (sf)
open Certificates.P2HistoricQ80DefectLookup (I80 Plane point_a_lo_pos ordinaryChordQ80
  ordinaryChordQ80_contains ordinaryChordValue)
open Part5OriginalUpsilon5CausalDictionary
open P5OriginalU5PairMesh P5OriginalU5CellLowerBound P5OriginalU5HistoricalMoments
open scoped BigOperators

private abbrev aQ := Certificates.P2HistoricQ80DefectLookup.a

private theorem cast_aQ : (aQ : ℝ) = a := by
  norm_num [aQ, Certificates.P2HistoricQ80DefectLookup.a, a]

def flatOrdinaryQ80 (m : ℕ) (p : Index m) (rl : ℚ) : I80 :=
  (((sf 16384 8 (rl / aQ)).mul (massQ80 m p)).mul (I80.point 4)).div (I80.point aQ)

private theorem constant_factor_cell_bound {m : ℕ} (hm : 0 < m) {p : Index m}
    {s v top : ℝ} (hs : 2 ≤ s) (hquery : ∀ x ∈ cell m p, s ≤ argument x)
    (hv : 0 ≤ v) (hfloor : ∀ x ∈ cell m p, v ≤ adoptedH248Floor (argument x))
    (hTop : ∀ x ∈ cell m p, residual x ≤ top) :
    (4 / a) * thirdTailLowerFactor s * mass m p + (4 * v / top) * mass m p ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i := by
  have hs' : s < s + 1 := by linarith
  have hnext : thirdTailLowerFactor s ≤ thirdTailLowerFactor (s + 1) :=
    div_le_div_of_nonneg_right (thirdTail_lowerFactor_monotone hs (hs.trans hs'.le) hs'.le)
      (by positivity)
  have hb := cell_integral_ge_of_affine_chord (p := p) (c := s) (b := 0) (d := 0)
    hm hs hs' (by
      intro x hx
      simp only [zero_mul, add_zero]
      exact ⟨⟨le_rfl, hs'.le⟩, hquery x hx⟩)
    le_rfl hnext hv hfloor hTop
  have hspan : s + 1 - s = 1 := by ring
  simp only [zero_mul, add_zero, hspan, div_one, sub_self, mul_zero] at hb
  convert hb using 1
  ring

/-- The original Q80 flat candidate gives the ordinary contribution of a
cell, with the H248 contribution still available from the same cell. -/
theorem flatOrdinaryQ80_add_correction_le {m : ℕ} (hm : 0 < m) (p : Index m)
    (hp : p.1 ≤ p.2) (rl : ℚ) (hlo : 2 ≤ rl / aQ)
    (hquery : ∀ x ∈ cell m p, ((rl / aQ : ℚ) : ℝ) ≤ argument x)
    {v top : ℝ} (hv : 0 ≤ v) (hfloor : ∀ x ∈ cell m p, v ≤ adoptedH248Floor (argument x))
    (hTop : ∀ x ∈ cell m p, residual x ≤ top) :
    ((flatOrdinaryQ80 m p rl).decodeLo : ℝ) + (4 * v / top) * mass m p ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i := by
  have hsf := sf_contains_normalized_lower hlo
  have hmass := (cellMomentsQ80_contains hm p hp).1
  have hint := I80.div_contains (I80.mul_contains (I80.mul_contains hsf hmass)
    (I80.point_contains (4 : ℚ))) (I80.point_contains aQ) point_a_lo_pos
  have hreal : (2 : ℝ) ≤ ((rl / aQ : ℚ) : ℝ) := by exact_mod_cast hlo
  have hbound := constant_factor_cell_bound hm hreal hquery hv hfloor hTop
  have hlower : ((flatOrdinaryQ80 m p rl).decodeLo : ℝ) ≤
      (4 / a) * thirdTailLowerFactor ((rl / aQ : ℚ) : ℝ) * mass m p := by
    have hlow := hint.1
    change ((flatOrdinaryQ80 m p rl).decodeLo : ℝ) ≤ _ at hlow
    convert hlow using 1
    rw [cast_aQ]
    norm_num
    ring
  exact (add_le_add_left hlower _).trans hbound

def chordOrdinaryQ80 (m : ℕ) (p : Index m) (plane : Plane) (lo hi : ℚ) : I80 :=
  ordinaryChordQ80 (sf 16384 8) (massQ80 m p) (secondMomentQ80 m p)
    (firstMomentQ80 m p) plane lo hi

/-- The original directed chord expression uses the two raw sieve lower
endpoints and the unscaled residual moments in the historical order. -/
theorem chordOrdinaryQ80_add_correction_le {m : ℕ} (hm : 0 < m) (p : Index m)
    (hp : p.1 ≤ p.2) (plane : Plane) (lo hi : ℚ) (hlo : 2 ≤ lo / aQ) (hle : lo < hi)
    (hden : 0 < (I80.point (hi - lo)).lo)
    (hquery : ∀ x ∈ cell m p,
      (plane.c : ℝ) / a + ((plane.d : ℝ) / a) * x 0 + ((plane.b : ℝ) / a) * x 1 ∈
          Icc ((lo / aQ : ℚ) : ℝ) ((hi / aQ : ℚ) : ℝ) ∧
        (plane.c : ℝ) / a + ((plane.d : ℝ) / a) * x 0 + ((plane.b : ℝ) / a) * x 1 ≤ argument x)
    {v top : ℝ} (hv : 0 ≤ v) (hfloor : ∀ x ∈ cell m p, v ≤ adoptedH248Floor (argument x))
    (hTop : ∀ x ∈ cell m p, residual x ≤ top) :
    ((chordOrdinaryQ80 m p plane lo hi).decodeLo : ℝ) + (4 * v / top) * mass m p ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i := by
  have ha : 0 < a := by norm_num [a]
  have haQ : 0 < aQ := by norm_num [aQ, Certificates.P2HistoricQ80DefectLookup.a]
  have hhi : 2 ≤ hi / aQ := hlo.trans (div_le_div_of_nonneg_right hle.le haQ.le)
  have hrealLo : (2 : ℝ) ≤ ((lo / aQ : ℚ) : ℝ) := by exact_mod_cast hlo
  have hscaled : ((lo / aQ : ℚ) : ℝ) < ((hi / aQ : ℚ) : ℝ) := by
    exact_mod_cast div_lt_div_of_pos_right hle haQ
  have hflo := (sf_contains_normalized_lower hlo).1
  have hfhi := (sf_contains_normalized_lower hhi).1
  obtain ⟨hM, hU, hT⟩ := cellMomentsQ80_contains hm p hp
  have hint := ordinaryChordQ80_contains (sf 16384 8) plane lo hi hM hT hU hden
  have hbound := cell_integral_ge_of_affine_chord hm hrealLo hscaled hquery hflo hfhi hv hfloor hTop
  have hspan : (hi : ℝ) / a - (lo : ℝ) / a ≠ 0 := by
    simpa only [Rat.cast_div, cast_aQ] using sub_ne_zero.mpr hscaled.ne'
  have hd : (hi : ℝ) - (lo : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hle.ne' : (hi : ℝ) ≠ lo)
  calc
    _ ≤ ordinaryChordValue (sf 16384 8) (mass m p) (secondMoment m p) (firstMoment m p)
        plane lo hi + (4 * v / top) * mass m p := add_le_add_left hint.1 _
    _ ≤ _ := by
      convert hbound using 1
      simp only [ordinaryChordValue, Rat.cast_div, Rat.cast_sub, cast_aQ, I80.enclosure]
      field_simp [ha.ne', hspan, hd]
      ring

end ImbalancedChen.P5OriginalU5HistoricalOrdinary
