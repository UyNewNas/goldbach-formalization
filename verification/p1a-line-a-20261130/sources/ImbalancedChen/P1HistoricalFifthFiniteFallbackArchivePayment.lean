import ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePreservation
import ImbalancedChen.P1HistoricalFifthFiniteFallbackArchiveGeometry
import ImbalancedChen.P1OriginalFourthIntegerGeometryAdmission

/-! Instantiate the proved preservation on the actual indexed fifth
bank. The fourth input is kept literally; its original integer admission
supplies geometry, without assuming a completed byte-array replay. -/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePayment
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P2OriginalFourthCapProducerInterface
open P1HistoricalFifthCommonSourceData
open P1HistoricalFifthFiniteFallbackArchivePreservation
open P1HistoricalFifthFiniteFallbackArchiveGeometry
open P1HistoricalFifthFiniteFallbackLateLedger
open P1HistoricalFifthFiniteFallbackSignedTree (raw)
open P1OriginalFifthGrid400RefinedFullBoxCover
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P1OriginalFourthIntegerGeometryAdmission (integerGeometryAccept integerGeometryAccept_geometry)

attribute [local irreducible] P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

theorem actual_fifth_geometry
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) :
    let d := sourceData rows4 licensed4 e q chi omega
    ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ mu := by
  change ∀ r ∈ P1HistoricalFifthGlobalOwnerGate.licensedRows e q chi omega, ∀ t,
    P1OriginalVariableFifthContinuation.eligible e chi (refinedMesh q) omega
      (P1HistoricalFifthGlobalOwnerGate.globalOwners e q chi omega) r t →
        t 0 ≤ mu
  intro r hr t he
  exact (indexed_eligible_below e q chi omega r hr t he).le

/-- The real indexed bank's fifth signed gain is exactly unchanged by
finiteization, for arbitrary original fourth inputs. -/
theorem actual_fifth_gain_preserved
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) (m N cap : ℕ) (z : ℝ)
    (hN : 1 ≤ (N:ℝ)) :
    let d := sourceData rows4 licensed4 e q chi omega
    charge5 d m N cap false z = charge5 d m N cap true z :=
  fifth_gain_preserved (sourceData rows4 licensed4 e q chi omega) m N cap z hN
    (actual_fifth_geometry rows4 licensed4 e q chi omega)

/-- The actual indexed fifth source needs no archive-separation
hypothesis. The only fourth-side premise is the original row geometry
licence, not a signed gain or density estimate. -/
theorem actual_archive_raw5_difference_eq_raw3
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) (m N : ℕ)
    (hN : 1 ≤ (N:ℝ))
    (h4 : ∀ r ∈ rows4, licensed4 r → r.Geometry) :
    let d := sourceData rows4 licensed4 e q chi omega
    raw5 d m N false - raw5 d m N true = raw d m N false - raw d m N true :=
  raw5_difference_eq_raw3 (sourceData rows4 licensed4 e q chi omega) m N hN
    h4 (actual_fifth_geometry rows4 licensed4 e q chi omega)

theorem exists_actual_archive_fifth_raw_density_eighth
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (he : 0 < (e:ℝ)) (hes : (e:ℝ) < (3/256:ℝ)/100)
    (hchi : chi < (e:ℝ)/10)
    (h4 : ∀ r ∈ rows4, licensed4 r → r.Geometry) :
    let d := sourceData rows4 licensed4 e q chi omega
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      |(raw5 d m N false-raw5 d m N true)*Real.log (N:ℝ)/singularSeries N| <
        P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve/8 :=
  exists_fifth_raw_density_payment (sourceData rows4 licensed4 e q chi omega)
    he hes hchi h4 (actual_fifth_geometry rows4 licensed4 e q chi omega) _
    (div_pos P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve_pos (by norm_num))

/-- Literal row image and admission predicate of the original fourth
wire bank, using the already proved mathematical-integer check.
The record input is not replaced by an arbitrary geometry predicate. -/
def rowsFromRecords (records : List FourthWireRow) : Finset ProducerRow :=
  (records.map FourthWireRow.toProducerRow).toFinset

def admissionFromRecords (records : List FourthWireRow) (r : ProducerRow) : Prop :=
  ∃ raw ∈ records, raw.toProducerRow = r ∧ integerGeometryAccept raw = true

theorem admissionFromRecords_geometry (records : List FourthWireRow)
    (r : ProducerRow) (hr : admissionFromRecords records r) : r.Geometry := by
  obtain ⟨raw,_,rfl,hg⟩ := hr
  exact integerGeometryAccept_geometry raw hg

/-- No row-geometry or fifth-archive condition is supplied by the caller:
the old integer check and the actual indexed fifth bank discharge both.
Full authentication of the original fourth byte payload is independent. -/
theorem exists_checked_fourth_actual_fifth_raw_density_eighth
    (records : List FourthWireRow) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (he : 0 < (e:ℝ)) (hes : (e:ℝ) < (3/256:ℝ)/100)
    (hchi : chi < (e:ℝ)/10) :
    let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      |(raw5 d m N false-raw5 d m N true)*Real.log (N:ℝ)/singularSeries N| <
        P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve/8 :=
  exists_actual_archive_fifth_raw_density_eighth (rowsFromRecords records)
    (admissionFromRecords records) e q chi omega he hes hchi
    (fun r _ hr => admissionFromRecords_geometry records r hr)

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePayment
