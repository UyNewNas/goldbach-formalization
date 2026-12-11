import PointPrefixProvider
import Block443SourceSumPilot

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
open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition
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

namespace F031V31Block443Pilot
open F031V31

-- 79 keys from actual 187 row bounds; ordered by first occurrence.
def logKeys : List ℚ := [
  ((11105 : ℚ) / 10512),
  ((6361 : ℚ) / 5768),
  ((11698 : ℚ) / 11105),
  ((13315 : ℚ) / 12722),
  ((13908 : ℚ) / 13315),
  ((6442 : ℚ) / 5849),
  ((12129 : ℚ) / 11536),
  ((12722 : ℚ) / 12129),
  ((12291 : ℚ) / 11698),
  ((12884 : ℚ) / 12291),
  ((21617 : ℚ) / 21024),
  ((14501 : ℚ) / 13908),
  ((22210 : ℚ) / 21617),
  ((15094 : ℚ) / 14501),
  ((22803 : ℚ) / 22210),
  ((23396 : ℚ) / 22803),
  ((15687 : ℚ) / 15094),
  ((31967 : ℚ) / 31374),
  ((32560 : ℚ) / 31967),
  ((16280 : ℚ) / 15687),
  ((25175 : ℚ) / 24582),
  ((25768 : ℚ) / 25175),
  ((23989 : ℚ) / 23396),
  ((24582 : ℚ) / 23989),
  ((30781 : ℚ) / 30188),
  ((31374 : ℚ) / 30781),
  ((7035 : ℚ) / 6442),
  ((14663 : ℚ) / 14070),
  ((15256 : ℚ) / 14663),
  ((24851 : ℚ) / 24258),
  ((25444 : ℚ) / 24851),
  ((13477 : ℚ) / 12884),
  ((14070 : ℚ) / 13477),
  ((27223 : ℚ) / 26630),
  ((27816 : ℚ) / 27223),
  ((26037 : ℚ) / 25444),
  ((26630 : ℚ) / 26037),
  ((29919 : ℚ) / 29326),
  ((30512 : ℚ) / 29919),
  ((28733 : ℚ) / 28140),
  ((29326 : ℚ) / 28733),
  ((26361 : ℚ) / 25768),
  ((26954 : ℚ) / 26361),
  ((29595 : ℚ) / 29002),
  ((30188 : ℚ) / 29595),
  ((27547 : ℚ) / 26954),
  ((28140 : ℚ) / 27547),
  ((28409 : ℚ) / 27816),
  ((29002 : ℚ) / 28409),
  ((52129 : ℚ) / 51536),
  ((52722 : ℚ) / 52129),
  ((53315 : ℚ) / 52722),
  ((53908 : ℚ) / 53315),
  ((54501 : ℚ) / 53908),
  ((55094 : ℚ) / 54501),
  ((55687 : ℚ) / 55094),
  ((56280 : ℚ) / 55687),
  ((64527 : ℚ) / 63934),
  ((65120 : ℚ) / 64527),
  ((57411 : ℚ) / 56818),
  ((58004 : ℚ) / 57411),
  ((56873 : ℚ) / 56280),
  ((57466 : ℚ) / 56873),
  ((58059 : ℚ) / 57466),
  ((58652 : ℚ) / 58059),
  ((58597 : ℚ) / 58004),
  ((59190 : ℚ) / 58597),
  ((59245 : ℚ) / 58652),
  ((59838 : ℚ) / 59245),
  ((59783 : ℚ) / 59190),
  ((60376 : ℚ) / 59783),
  ((62155 : ℚ) / 61562),
  ((62748 : ℚ) / 62155),
  ((63341 : ℚ) / 62748),
  ((63934 : ℚ) / 63341),
  ((60969 : ℚ) / 60376),
  ((61562 : ℚ) / 60969),
  ((60431 : ℚ) / 59838),
  ((61024 : ℚ) / 60431)
]

-- Direct exact log calculation on requested keys only. This is a pilot
-- fallback when an archived log value is unavailable. Missing keys reject.
def localLog (q : ℚ) : Option I80 :=
  if q ∈ logKeys then some (Certificates.P2HistoricLogPointInterpreter.logI q) else none

theorem localLog_sound : LogSound localLog := by
  intro q v hv
  by_cases h : q ∈ logKeys
  · simpa only [localLog,if_pos h,Option.some.injEq] using hv
  · simp only [localLog,if_neg h,Option.none_ne_some] at hv

theorem block443OfCheckedProviders
    (t : TableProvider) (ht : TableSound t)
    (a : PrefixProvider) (ha : PrefixSound a)
    (L : LogProvider) (hL : LogSound L)
    (hg : rows.all (geometryCheck L)=true)
    (hn : rows.all (numericCheck (directIntegral t a) L)=true) :
    GroupFacts rows (rows_443.map toRect) (633014006619969263394 : ℤ) :=
  groupFromProviders (directIntegral t a) (directIntegral_sound t ht a ha)
    L hL rows _ _ source_bound hg hn sum_checked

end F031V31Block443Pilot
#print axioms F031V31.directQuery_sound
#print axioms F031V31.directIntegral_sound
#print axioms F031V31.groupFromProviders
#print axioms F031V31Block443Pilot.localLog_sound
#print axioms F031V31Block443Pilot.block443OfCheckedProviders
