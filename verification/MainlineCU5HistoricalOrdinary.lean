import ImbalancedChen.P5OriginalU5HistoricalOrdinary

open Set MeasureTheory
open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open ImbalancedChen.P5OriginalU5PairMesh ImbalancedChen.P5OriginalU5CellLowerBound
open ImbalancedChen.P5OriginalU5HistoricalOrdinary
open ImbalancedChen.Certificates.P2HistoricQ80DefectLookup (I80 Plane)
open scoped BigOperators

private abbrev aq := ImbalancedChen.Certificates.P2HistoricQ80DefectLookup.a

example (p : Index 512) (hp : p.1 ≤ p.2) (rl : ℚ) (hlo : 2 ≤ rl / aq)
    (hq : ∀ x ∈ cell 512 p, ((rl / aq : ℚ) : ℝ) ≤ argument x)
    {v top : ℝ} (hv : 0 ≤ v) (hf : ∀ x ∈ cell 512 p, v ≤ adoptedH248Floor (argument x))
    (ht : ∀ x ∈ cell 512 p, residual x ≤ top) :
    ((flatOrdinaryQ80 512 p rl).decodeLo : ℝ) + (4 * v / top) * mass 512 p ≤
      ∫ x in cell 512 p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i :=
  flatOrdinaryQ80_add_correction_le (by decide) p hp rl hlo hq hv hf ht

example (p : Index 512) (hp : p.1 ≤ p.2) (plane : Plane) (lo hi : ℚ)
    (hlo : 2 ≤ lo / aq) (hle : lo < hi) (hden : 0 < (I80.point (hi - lo)).lo)
    (hq : ∀ x ∈ cell 512 p,
      (plane.c : ℝ) / a + ((plane.d : ℝ) / a) * x 0 + ((plane.b : ℝ) / a) * x 1 ∈
          Icc ((lo / aq : ℚ) : ℝ) ((hi / aq : ℚ) : ℝ) ∧
        (plane.c : ℝ) / a + ((plane.d : ℝ) / a) * x 0 + ((plane.b : ℝ) / a) * x 1 ≤ argument x)
    {v top : ℝ} (hv : 0 ≤ v) (hf : ∀ x ∈ cell 512 p, v ≤ adoptedH248Floor (argument x))
    (ht : ∀ x ∈ cell 512 p, residual x ≤ top) :
    ((chordOrdinaryQ80 512 p plane lo hi).decodeLo : ℝ) + (4 * v / top) * mass 512 p ≤
      ∫ x in cell 512 p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i :=
  chordOrdinaryQ80_add_correction_le (by decide) p hp plane lo hi hlo hle hden hq hv hf ht

#print axioms flatOrdinaryQ80_add_correction_le
#print axioms chordOrdinaryQ80_add_correction_le
