import PAQIGeneric
import ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance
open ImbalancedChen
open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DLogMoments
open P2OriginalCompactOriginalCertificateAcceptance
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31
abbrev LogProvider := ℚ → Option I80
def LogSound (L : LogProvider) : Prop :=
  ∀ q v, L q=some v → Certificates.P2HistoricLogPointInterpreter.logI q=v
def checkLog (q : ℚ) (v : I80) : Bool :=
  decide ((Certificates.P2HistoricLogPointInterpreter.logI q).lo=v.lo) &&
  decide ((Certificates.P2HistoricLogPointInterpreter.logI q).hi=v.hi)
theorem checkLog_sound (q : ℚ) (v : I80) (h : checkLog q v=true) :
    Certificates.P2HistoricLogPointInterpreter.logI q=v := by
  simp only [checkLog, Bool.and_eq_true, decide_eq_true_eq] at h
  exact i80_fields_eq _ _ h.1 h.2
def chainCheck (R : Rect) (l h : ℚ) : List ZPiece → Bool
  | [] => decide (l=h)
  | p::ps =>
    decide (l < p.stop) && decide (p.stop ≤ h) &&
    decide (p.stop ≤ zcore R ∨ zcore R ≤ l) &&
    check (withZ R l p.stop) p.plane p.witness &&
    decide (diag R=true → p.witness=.above → p.plane.b=p.plane.c) &&
    chainCheck R p.stop h ps
theorem chainCheck_sound (R : Rect) (l h : ℚ) (ps : List ZPiece)
    (hc : chainCheck R l h ps=true) : chain R l h ps := by
  induction ps generalizing l with
  | nil =>
    simpa [chainCheck,chain] using hc
  | cons p ps ih =>
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
    exact ⟨h1,h2,h3,h4,h5,ih _ h6⟩
def geometryLocal (R : Rect) (ps : List ZPiece) (x y : I80) : Bool :=
  decide (0 < R.x0 ∧ R.x0 < R.x1 ∧ 0 < R.y0 ∧ R.y0 < R.y1 ∧ R.x1 ≤ 19/96 ∧
    (diag R=true ∨ R.y1 ≤ R.x0)) &&
  decide (0 < x.lo ∧ x.lo ≤ x.hi) &&
  decide (0 < y.lo ∧ y.lo ≤ y.hi) &&
  (if 1/100 < zmax R then chainCheck R (1/100) (zmax R) ps else true)
def geometryCheck (L : LogProvider) (row : Row) : Bool :=
  match L (row.rect.x1/row.rect.x0), L (row.rect.y1/row.rect.y0) with
  | some x,some y => geometryLocal row.rect row.pieces x y
  | _,_ => false
theorem geometryLocal_sound (row : Row) (x y : I80)
    (hx : logWidth row.rect.x0 row.rect.x1=x)
    (hy : logWidth row.rect.y0 row.rect.y1=y)
    (hc : geometryLocal row.rect row.pieces x y=true) : GeometryOK row := by
  simp only [geometryLocal,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hbase,hxg⟩,hyg⟩,hchain⟩
  rcases hbase with ⟨h1,h2,h3,h4,h5,h6⟩
  constructor
  · exact ⟨h1,h2,h3,h4,h5,h6,
      by simpa only [logGuard,hx] using hxg,
      by simpa only [logGuard,hy] using hyg⟩
  · intro hz
    rw [if_pos hz] at hchain
    exact chainCheck_sound _ _ _ _ hchain
theorem geometryCheck_sound (L : LogProvider) (hL : LogSound L) (row : Row)
    (hc : geometryCheck L row=true) : GeometryOK row := by
  cases hx : L (row.rect.x1/row.rect.x0) with
  | none => simp [geometryCheck,hx] at hc
  | some x =>
    cases hy : L (row.rect.y1/row.rect.y0) with
    | none => simp [geometryCheck,hx,hy] at hc
    | some y =>
      apply geometryLocal_sound row x y
      · exact hL _ _ hx
      · exact hL _ _ hy
      · simpa only [geometryCheck,hx,hy] using hc
theorem allCheck_sound {α : Type} (P : α → Prop) (checkOne : α → Bool)
    (hs : ∀ x, checkOne x=true → P x) (xs : List α)
    (h : xs.all checkOne=true) : ∀ x ∈ xs, P x := by
  intro x hx
  exact hs x ((List.all_eq_true.mp h) x hx)
theorem row_join (xs ys : List Row) (gx : ∀ row ∈ xs, GeometryOK row)
    (gy : ∀ row ∈ ys, GeometryOK row)
    (nx : ∀ row ∈ xs, NumericOK row) (ny : ∀ row ∈ ys, NumericOK row) :
    (∀ row ∈ xs++ys, GeometryOK row) ∧ (∀ row ∈ xs++ys, NumericOK row) := by
  constructor <;> intro row hr
  · rcases List.mem_append.mp hr with h|h
    · exact gx row h
    · exact gy row h
  · rcases List.mem_append.mp hr with h|h
    · exact nx row h
    · exact ny row h
theorem row_sum_join (xs ys : List Row) (a b : ℤ)
    (ha : (xs.map Row.upper).sum=a) (hb : (ys.map Row.upper).sum=b) :
    ((xs++ys).map Row.upper).sum=a+b := by
  simp only [List.map_append,List.sum_append,ha,hb]
theorem row_map_join (xs ys : List Row) (a b : List Rect)
    (ha : xs.map Row.rect=a) (hb : ys.map Row.rect=b) :
    (xs++ys).map Row.rect=a++b := by
  simp only [List.map_append,ha,hb]
end F031V31
#print axioms F031V31.checkLog_sound
#print axioms F031V31.chainCheck_sound
#print axioms F031V31.geometryLocal_sound
#print axioms F031V31.geometryCheck_sound
#print axioms F031V31.allCheck_sound
#print axioms F031V31.row_join
#print axioms F031V31.row_sum_join
#print axioms F031V31.row_map_join
