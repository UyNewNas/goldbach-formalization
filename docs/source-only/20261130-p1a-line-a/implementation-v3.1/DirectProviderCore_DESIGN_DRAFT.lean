import PointPrefixProvider
import GroupCore

/-! F031 V3.1 validation-only design pilot. Not compiled.
The direct provider composition is an optional smallest-row pilot, not
a replacement of the existing catalog proof path or a production unlock.
No global table is evaluated by these definitions. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DQuery
open P2OriginalCompactPrimitive2DAffineCandidate
open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactOriginalCertificateAcceptance
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31

def directQuery (t : TableProvider) (a : PrefixProvider) : QueryProvider :=
  queryO (pointO t) a (t 196608)

theorem directQuery_sound (t : TableProvider) (ht : TableSound t)
    (a : PrefixProvider) (ha : PrefixSound a) : QuerySound (directQuery t a) := by
  intro q v hv
  exact queryO_sound (pointO t) (pointO_sound t ht)
    a ha (t 196608) (ht 196608) q v hv

def directIntegral (t : TableProvider) (a : PrefixProvider) : IntegralProvider :=
  integralO (pointO t) (directQuery t a)

theorem directIntegral_sound (t : TableProvider) (ht : TableSound t)
    (a : PrefixProvider) (ha : PrefixSound a) : IntegralSound (directIntegral t a) := by
  intro A C l h v hv
  exact integralO_sound (pointO t) (pointO_sound t ht)
    (directQuery t a) (directQuery_sound t ht a ha) A C l h v hv

-- Same four premises, same row list. No inverse lookup argument.
theorem groupFromProviders (I : IntegralProvider) (hI : IntegralSound I)
    (L : LogProvider) (hL : LogSound L)
    (xs : List Row) (rects : List Rect) (charge : ℤ)
    (hs : xs.map Row.rect=rects)
    (hg : xs.all (geometryCheck L)=true)
    (hn : xs.all (numericCheck I L)=true)
    (hu : (xs.map Row.upper).sum=charge) : GroupFacts xs rects charge := by
  exact ⟨hs,
    allCheck_sound GeometryOK (geometryCheck L) (geometryCheck_sound L hL) xs hg,
    allCheck_sound NumericOK (numericCheck I L) (numericCheck_sound I hI L hL) xs hn,
    hu⟩

end F031V31

#print axioms F031V31.directQuery_sound
#print axioms F031V31.directIntegral_sound
#print axioms F031V31.groupFromProviders
