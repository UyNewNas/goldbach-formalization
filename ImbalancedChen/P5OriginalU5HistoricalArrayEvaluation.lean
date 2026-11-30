import ImbalancedChen.P5OriginalU5HistoricalGeometry
import ImbalancedChen.P2HistoricSieveArrayEval

/-! Computational bridge for the original U5 Q80 mesh. The existing
row formula is evaluated with shared sieve nodes and shared cell logarithms.
All directed arithmetic, chord tests, diagonal moments and clamps are
definitionally the original ones. -/
namespace ImbalancedChen.P5OriginalU5HistoricalArrayEvaluation

open Certificates.P2HistoricQ80DefectLookup (I80 Plane a ordinaryChordQ80 bankDefectLookup)
open P2HistoricSieveTableSemantics (sf)
open P2HistoricSieveArrayEval
open P5OriginalU5PairMesh P5OriginalU5HistoricalMoments P5OriginalU5HistoricalGeometry
open scoped BigOperators

private def massWith {m : ℕ} (logs : Fin m → I80) (p : Index m) : I80 :=
  let lt := logs p.2
  let lu := logs p.1
  if p.1 = p.2 then (lt.mul lt).div (I80.point 2) else lt.mul lu

private def firstWith {m : ℕ} (logs : Fin m → I80) (p : Index m) : I80 :=
  let width := I80.point (widthQ m p.1)
  if p.1 = p.2 then width.sub ((I80.point (endpointQ m p.1.val)).mul (logs p.1))
  else width.mul (logs p.2)

private def secondWith {m : ℕ} (logs : Fin m → I80) (p : Index m) : I80 :=
  let width := I80.point (widthQ m p.2)
  if p.1 = p.2 then ((I80.point (endpointQ m (p.2.val + 1))).mul (logs p.2)).sub width
  else width.mul (logs p.1)

/-- Same integer row expression, with the repeated queries supplied once. -/
def cellNumeratorWith {m : ℕ} (query : ℚ → I80) (logs : Fin m → I80)
    (p : Index m) : ℤ :=
  let mass := massWith logs p
  let mt := secondWith logs p
  let mu := firstWith logs p
  let residual := residualRangeQ m p
  let flat := (((query (residual.1 / a)).mul mass).mul (I80.point 4)).div (I80.point a)
  let chord := fun plane : Plane =>
    (ordinaryChordQ80 query mass mt mu plane (boxRange m p plane).1 (boxRange m p plane).2).lo
  let correction := (((I80.point 4).mul (bankDefectLookup (correctionQueryQ80 m p))).mul mass).div
    (I80.point residual.2)
  max 0 (((eligibleChordPlanes m p).map chord).foldl max flat.lo) + max 0 correction.lo

theorem cellNumeratorWith_eq (m : ℕ) (p : Index m) :
    cellNumeratorWith (sf 16384 8) (cellLog m) p = cellNumerator m p := rfl

def logFromArray {m : ℕ} (logs : Array I80) (i : Fin m) : I80 :=
  logs[i.val]?.getD (I80.raw 0)

theorem logFromArray_eq (m : ℕ) (i : Fin m) :
    logFromArray (Array.ofFn (cellLog m)) i = cellLog m i := by
  simp [logFromArray, i.isLt]

def arrayNumerator (m : ℕ) : ℤ :=
  let sieve := arrayState 16384 (8 * 16384)
  let logs := Array.ofFn (cellLog m)
  ∑ p ∈ orderedIndices m,
    cellNumeratorWith (sfWithArray 16384 8 sieve) (logFromArray logs) p

/-- Exact sum equality; no numerical assertion or approximation is used. -/
theorem arrayNumerator_eq_totalNumerator (m : ℕ) :
    arrayNumerator m = totalNumerator m := by
  have hsf : sfWithArray 16384 8 (arrayState 16384 (8 * 16384)) = sf 16384 8 :=
    funext (sfWithArray_eq_sf 16384 8)
  have hlog : logFromArray (Array.ofFn (cellLog m)) = cellLog m :=
    funext (logFromArray_eq m)
  simp only [arrayNumerator, totalNumerator, hsf, hlog, cellNumeratorWith_eq]

end ImbalancedChen.P5OriginalU5HistoricalArrayEvaluation
