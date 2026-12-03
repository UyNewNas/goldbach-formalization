import ImbalancedChen.P2OriginalSaving16JensenFloor
import ImbalancedChen.P2OriginalSaving19SourceJson
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
The existing original G16 decoder and numerical row definitions, moved
verbatim out of OriginalArchive so an indexed original cell can be checked
without evaluating every other cell. Qualified declaration names, formulas,
record fields, and simplexValid are unchanged. This module asserts no
numerical certificate and no integral endpoint.
-/
namespace ImbalancedChen.P2OriginalSaving16OriginalArchive
open P2OriginalSaving19Archive (SourceJson)
open P2OriginalSaving16JensenFloor (q96Floor)
open scoped BigOperators
noncomputable section

def parseInteger (s : String) : Except String Int :=
  match SourceJson.intChars s.toList with
  | some z => .ok z
  | none => .error "invalid original integer"

def parseRational (s : String) : Except String ℚ := do
  let chars := s.toList
  let numerator := chars.takeWhile (fun c => c != '/')
  match chars.dropWhile (fun c => c != '/') with
  | [] => return (← parseInteger (String.ofList numerator) : ℤ)
  | '/' :: denominator =>
    let n ← parseInteger (String.ofList numerator)
    let d ← parseInteger (String.ofList denominator)
    if d = 0 then throw "zero original rational denominator"
    return (n : ℚ) / (d : ℚ)
  | _ => throw "invalid original rational"

def rationalField (j : SourceJson) (key : String) : Except String ℚ := do
  parseRational (← j.getObjValAs? String key)

def rationalArray (j : SourceJson) : Except String (Array ℚ) := do
  (← j.getArr?).mapM fun v => do parseRational (← v.getStr?)

def rationalArrayField (j : SourceJson) (key : String) : Except String (Array ℚ) := do
  rationalArray (← j.getObjVal? key)

structure SimplexRecord where
  simplexId : Nat
  vertexIds : Array Nat
  physicalVolume : ℚ
  meanGap : ℚ
  factorMaxima : Array ℚ
  gapWeightedMeans : Array ℚ
  maxBound : ℚ
  jensenBound : ℚ
  maxFloor : ℤ
  jensenFloor : ℤ
  deriving Inhabited, DecidableEq

def decodeSimplex (j : SourceJson) : Except String SimplexRecord := do
  return {
    simplexId := ← j.getObjValAs? Nat "simplex_id"
    vertexIds := ← j.getObjValAs? (Array Nat) "vertex_ids"
    physicalVolume := ← rationalField j "physical_volume"
    meanGap := ← rationalField j "mean_gap"
    factorMaxima := ← rationalArrayField j "factor_maxima"
    gapWeightedMeans := ← rationalArrayField j "gap_weighted_means"
    maxBound := ← rationalField j "max_bound"
    jensenBound := ← rationalField j "jensen_bound"
    maxFloor := ← parseInteger (← j.getObjValAs? String "max_floor_Q96")
    jensenFloor := ← parseInteger (← j.getObjValAs? String "jensen_floor_Q96") }

/-- Geometry is retained in its original source order, including every
active-basis and face-ledger record. They are not treated as proof fields. -/
structure CellRecord where
  cellId : Nat
  dimension : Nat
  physicalJacobian : Nat
  leftMasks : Array Nat
  rightMasks : Array Nat
  facetOriginalIndices : Array Nat
  positiveNormalBalance : Array ℚ
  normalRank : Nat
  active8 : Array SourceJson
  vertices : Array (Array ℚ)
  vertexValues : Array SourceJson
  allOriginalMinima : Array ℚ
  facetVertices : Array (Array Nat)
  faceLedger : Array SourceJson
  simplices : Array SimplexRecord
  physicalVolume : ℚ
  integralGap : ℚ
  deriving Inhabited

def decodeCell (j : SourceJson) : Except String CellRecord := do
  return {
    cellId := ← j.getObjValAs? Nat "cell_id"
    dimension := ← j.getObjValAs? Nat "dimension"
    physicalJacobian := ← j.getObjValAs? Nat "physical_jacobian"
    leftMasks := ← j.getObjValAs? (Array Nat) "left_masks"
    rightMasks := ← j.getObjValAs? (Array Nat) "right_masks"
    facetOriginalIndices := ← j.getObjValAs? (Array Nat) "facet_original_indices"
    positiveNormalBalance := ← rationalArrayField j "positive_normal_balance"
    normalRank := ← j.getObjValAs? Nat "normal_rank"
    active8 := ← (← j.getObjVal? "active8_enumeration").getArr?
    vertices := ← (← (← j.getObjVal? "vertices").getArr?).mapM rationalArray
    vertexValues := ← (← j.getObjVal? "vertex_values").getArr?
    allOriginalMinima := ← rationalArrayField j "all_original_constraint_minima"
    facetVertices := ← j.getObjValAs? (Array (Array Nat)) "facet_vertices"
    faceLedger := ← (← j.getObjVal? "face_ledger").getArr?
    simplices := ← (← (← j.getObjVal? "simplices").getArr?).mapM decodeSimplex
    physicalVolume := ← rationalField j "physical_volume"
    integralGap := ← rationalField j "integral_gap" }

abbrev QPoint := Fin 8 → ℚ
def point (c : CellRecord) (v : Nat) : QPoint := fun j => (c.vertices.getD v #[]).getD j.val 0
def simplexVertices (c : CellRecord) (r : SimplexRecord) : Fin 9 → QPoint :=
  fun i => point c (r.vertexIds.getD i.val 0)

def comparisonQ (t : QPoint) : ℚ := 57 / 64 - (3 / 2) * (t 1 + t 2)
def capQ (t : QPoint) : ℚ := (1 + (t 0 + t 7)) / 2 - 1 / 1000000
def gapQ (t : QPoint) : ℚ := capQ t - comparisonQ t
def factorsQ (t : QPoint) : Fin 10 → ℚ :=
  ![comparisonQ t - ∑ i, t i, capQ t - ∑ i, t i,
    t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7]
def gapTotalQ (v : Fin 9 → QPoint) : ℚ := ∑ i : Fin 9, gapQ (v i)
def meansQ (v : Fin 9 → QPoint) (j : Fin 10) : ℚ :=
  ((∑ i : Fin 9, factorsQ (v i) j) +
    (∑ i : Fin 9, gapQ (v i) * factorsQ (v i) j) / gapTotalQ v) / 10
def edgeMatrix (v : Fin 9 → QPoint) : Matrix (Fin 8) (Fin 8) ℚ :=
  fun i j => v i.succ j - v 0 j
def physicalVolumeQ (v : Fin 9 → QPoint) : ℚ := |(edgeMatrix v).det| / (8 : Nat).factorial
def jensenQ (v : Fin 9 → QPoint) : ℚ :=
  4 * physicalVolumeQ v * (gapTotalQ v / 9) / ∏ j : Fin 10, meansQ v j

def simplexValid (c : CellRecord) (s : Fin c.simplices.size) : Prop :=
  let r := c.simplices[s]
  let v := simplexVertices c r
  r.simplexId = s.val ∧ r.vertexIds.size = 9 ∧
  (∀ k : Fin 9, r.vertexIds.getD k.val 0 < c.vertices.size) ∧
  0 < physicalVolumeQ v ∧ 0 < gapTotalQ v ∧
  r.physicalVolume = physicalVolumeQ v ∧ r.meanGap = gapTotalQ v / 9 ∧
  r.gapWeightedMeans.size = 10 ∧
  (∀ j : Fin 10, r.gapWeightedMeans.getD j.val 0 = meansQ v j) ∧
  r.jensenBound = jensenQ v ∧ r.jensenFloor = q96Floor (jensenQ v)

instance (c : CellRecord) (s : Fin c.simplices.size) : Decidable (simplexValid c s) :=
  inferInstanceAs (Decidable (let r := c.simplices[s]; let v := simplexVertices c r;
    r.simplexId = s.val ∧ r.vertexIds.size = 9 ∧
    (∀ k : Fin 9, r.vertexIds.getD k.val 0 < c.vertices.size) ∧
    0 < physicalVolumeQ v ∧ 0 < gapTotalQ v ∧
    r.physicalVolume = physicalVolumeQ v ∧ r.meanGap = gapTotalQ v / 9 ∧
    r.gapWeightedMeans.size = 10 ∧
    (∀ j : Fin 10, r.gapWeightedMeans.getD j.val 0 = meansQ v j) ∧
    r.jensenBound = jensenQ v ∧ r.jensenFloor = q96Floor (jensenQ v)))

end
end ImbalancedChen.P2OriginalSaving16OriginalArchive
