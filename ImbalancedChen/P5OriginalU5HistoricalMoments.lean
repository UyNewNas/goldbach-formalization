import ImbalancedChen.P2HistoricLogPointInterpreter
import ImbalancedChen.P5OriginalU5CellLowerBound
import ImbalancedChen.P5OriginalU5CellMoments

/-! The historical Q80 evaluation order for the mass and two first
moments of the original half-open U5 mesh, including the strict diagonal. -/

namespace ImbalancedChen.P5OriginalU5HistoricalMoments

open Certificates.P2HistoricQ80DefectLookup (I80 Q)
open Certificates.P2HistoricLogPointInterpreter (logI logI_contains_of_one_le)
open P5OriginalU5PairMesh P5OriginalU5CellLowerBound P5OriginalU5CellMoments

def endpointQ (m i : ℕ) : ℚ := 417 / 5000 + (19 / 125 - 417 / 5000) * (i : ℚ) / m

@[simp] theorem cast_endpointQ (m i : ℕ) : (endpointQ m i : ℝ) = endpoint m i := by
  norm_num [endpointQ, endpoint, Part5OriginalUpsilon5CausalDictionary.a,
    Part5OriginalUpsilon5CausalDictionary.h]

def widthQ (m : ℕ) (i : Fin m) : ℚ := endpointQ m (i.val + 1) - endpointQ m i.val

@[simp] theorem cast_widthQ (m : ℕ) (i : Fin m) : (widthQ m i : ℝ) = intervalWidth m i := by
  simp [widthQ, intervalWidth]

def cellLog (m : ℕ) (i : Fin m) : I80 :=
  logI (endpointQ m (i.val + 1) / endpointQ m i.val)

theorem cellLog_contains {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (cellLog m i).Contains (logRatio m i) := by
  have hlo : 0 < endpointQ m i.val := by
    have hreal : (0 : ℝ) < (endpointQ m i.val : ℝ) := by
      rw [cast_endpointQ]
      exact (by norm_num [Part5OriginalUpsilon5CausalDictionary.a] :
        0 < Part5OriginalUpsilon5CausalDictionary.a).trans_le (endpoint_bounds hm i).1
    exact_mod_cast hreal
  have hmono : endpointQ m i.val ≤ endpointQ m (i.val + 1) := by
    have hreal : (endpointQ m i.val : ℝ) ≤ (endpointQ m (i.val + 1) : ℝ) := by
      simpa only [cast_endpointQ] using (endpoint_bounds hm i).2.1.le
    exact_mod_cast hreal
  have hratio : (1 : ℚ) ≤ endpointQ m (i.val + 1) / endpointQ m i.val := by
    apply (le_div_iff₀ hlo).mpr
    simpa only [one_mul] using hmono
  simpa only [cellLog, logRatio, Rat.cast_div, cast_endpointQ] using
    logI_contains_of_one_le _ hratio

def massQ80 (m : ℕ) (p : Index m) : I80 :=
  let lt := cellLog m p.2
  let lu := cellLog m p.1
  if p.1 = p.2 then (lt.mul lt).div (I80.point 2) else lt.mul lu

def firstMomentQ80 (m : ℕ) (p : Index m) : I80 :=
  let width := I80.point (widthQ m p.1)
  if p.1 = p.2 then
    width.sub ((I80.point (endpointQ m p.1.val)).mul (cellLog m p.1))
  else width.mul (cellLog m p.2)

def secondMomentQ80 (m : ℕ) (p : Index m) : I80 :=
  let width := I80.point (widthQ m p.2)
  if p.1 = p.2 then
    ((I80.point (endpointQ m (p.2.val + 1))).mul (cellLog m p.2)).sub width
  else width.mul (cellLog m p.1)

/-- The directed integer operations enclose the exact three integrals
on each pair cell, with the historical formulas for both types of cells. -/
theorem cellMomentsQ80_contains {m : ℕ} (hm : 0 < m) (p : Index m) (hp : p.1 ≤ p.2) :
    (massQ80 m p).Contains (mass m p) ∧
      (firstMomentQ80 m p).Contains (firstMoment m p) ∧
      (secondMomentQ80 m p).Contains (secondMoment m p) := by
  rcases p with ⟨i, j⟩
  change i ≤ j at hp
  have hi := cellLog_contains hm i
  have hwi : (I80.point (widthQ m i)).Contains (intervalWidth m i) := by
    simpa only [cast_widthQ] using I80.point_contains (widthQ m i)
  by_cases h : i = j
  · subst j
    have hlo : (I80.point (endpointQ m i.val)).Contains (endpoint m i.val) := by
      simpa only [cast_endpointQ] using I80.point_contains (endpointQ m i.val)
    have hhi : (I80.point (endpointQ m (i.val + 1))).Contains (endpoint m (i.val + 1)) := by
      simpa only [cast_endpointQ] using I80.point_contains (endpointQ m (i.val + 1))
    have h2 : 0 < (I80.point (2 : ℚ)).lo := by
      change 0 < ⌊(2 : ℚ) * Q⌋
      exact lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) (Int.le_floor.mpr (by norm_num [Q]))
    refine ⟨?_, ?_, ?_⟩
    · simpa only [massQ80, if_true, mass, diagonal_mass hm i, pow_two, Rat.cast_ofNat]
        using I80.div_contains (I80.mul_contains hi hi) (I80.point_contains (2 : ℚ)) h2
    · simpa only [firstMomentQ80, if_true, firstMoment, diagonal_first hm i] using
        I80.sub_contains hwi (I80.mul_contains hlo hi)
    · simpa only [secondMomentQ80, if_true, secondMoment, diagonal_second hm i] using
        I80.sub_contains (I80.mul_contains hhi hi) hwi
  · have hij := lt_of_le_of_ne hp h
    have hj := cellLog_contains hm j
    have hwj : (I80.point (widthQ m j)).Contains (intervalWidth m j) := by
      simpa only [cast_widthQ] using I80.point_contains (widthQ m j)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [massQ80, if_neg h, mass, offDiagonal_mass hm hij,
        mul_comm (logRatio m j) (logRatio m i)] using I80.mul_contains hj hi
    · simpa only [firstMomentQ80, if_neg h, firstMoment, offDiagonal_first hm hij] using
        I80.mul_contains hwi hj
    · simpa only [secondMomentQ80, if_neg h, secondMoment, offDiagonal_second hm hij,
        mul_comm (intervalWidth m j) (logRatio m i)] using I80.mul_contains hwj hi

end ImbalancedChen.P5OriginalU5HistoricalMoments
