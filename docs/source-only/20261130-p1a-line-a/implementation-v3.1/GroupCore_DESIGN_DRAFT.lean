import ProviderCatalog

/-! F031 V3.1 design-only group core. No final-root consumer import.
Extracted verbatim from RootAssembly; same GroupFacts type and declarations. -/
open ImbalancedChen
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactOriginalCertificateAcceptance
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31

/-- The certificate itself is an explicit parameter. All four claims refer
to this exact list, not separately constructed copies. -/
structure GroupFacts (xs : List Row) (rects : List Rect) (charge : ℤ) : Prop where
  source : xs.map Row.rect=rects
  geometry : ∀ row ∈ xs, GeometryOK row
  numeric : ∀ row ∈ xs, NumericOK row
  sum : (xs.map Row.upper).sum=charge

theorem groupFromChecks
    (ints : List (IKey × (ℤ × ℤ))) (logs : List (ℚ × I80))
    (hI : ∀ e ∈ ints, integralAt e.1=e.2)
    (hL : logs.all (fun e => checkLog e.1 e.2)=true)
    (xs : List Row) (rects : List Rect) (charge : ℤ)
    (hSource : xs.map Row.rect=rects)
    (hSum : (xs.map Row.upper).sum=charge)
    (hG : xs.all (geometryCheck (logCatalog logs))=true)
    (hN : xs.all (numericCheck (integralCatalog ints) (logCatalog logs))=true) :
    GroupFacts xs rects charge := by
  obtain ⟨hg,hn⟩ := rowGroup_sound ints logs hI hL xs hG hN
  exact ⟨hSource,hg,hn,hSum⟩

theorem groupAppend (xs ys : List Row) (rx ry : List Rect) (sx sy : ℤ)
    (hx : GroupFacts xs rx sx) (hy : GroupFacts ys ry sy) :
    GroupFacts (xs++ys) (rx++ry) (sx+sy) := by
  obtain ⟨hg,hn⟩ := row_join xs ys hx.geometry hy.geometry hx.numeric hy.numeric
  exact ⟨row_map_join xs ys rx ry hx.source hy.source,hg,hn,
    row_sum_join xs ys sx sy hx.sum hy.sum⟩

theorem groupTransport (xs : List Row) (r s : List Rect) (a b : ℤ)
    (h : GroupFacts xs r a) (hr : r=s) (hs : a=b) : GroupFacts xs s b := by
  subst s
  subst b
  exact h

end F031V31
#print axioms F031V31.groupFromChecks
#print axioms F031V31.groupAppend
#print axioms F031V31.groupTransport
