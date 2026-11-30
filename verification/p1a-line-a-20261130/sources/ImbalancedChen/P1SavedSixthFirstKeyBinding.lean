import ImbalancedChen.P1SavedSixthFirstKeyBlock0
import ImbalancedChen.P1SavedSixthFirstKeyBlock1
import ImbalancedChen.P1SavedSixthFirstKeyBlock2
import ImbalancedChen.P1SavedSixthFirstKeyBlock3
import ImbalancedChen.P1SavedSixthFirstKeyBlock4
import ImbalancedChen.P1SavedSixthFirstKeyBlock5
import ImbalancedChen.P1HistoricalFifthFiniteFallbackLaterPreservation

/-! Compose the exact 54 original byte segments and instantiate the
already verified late density transfer. -/
namespace ImbalancedChen.P1SavedSixthFirstKeyBinding
noncomputable section
open scoped Classical BigOperators
open P1SavedSixthFirstKeyCheck
open P1HistoricalFifthOriginalByteLiteral P1HistoricalFifthSigned64Payload
open P4AOriginalSavedSixthArchive
open VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1HistoricalFifthFiniteFallbackLaterPreservation
open P1HistoricalFifthFiniteFallbackLateLedger (poly policy5)
open P1HistoricalFifthFiniteFallbackArchivePreservation (raw5)
open P1HistoricalFifthCommonSourceData (sourceData)
open P1HistoricalFifthFiniteFallbackArchivePayment (rowsFromRecords admissionFromRecords)
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P1HistoricalFifthFiniteFallbackPolicy (sigma)
open P4AAll22OriginalKLedger20261024zSourceOnly (densityReserve)

open private originalPart000 originalPart000_length originalPart001 originalPart001_length originalPart002 originalPart002_length originalPart003 originalPart003_length originalPart004 originalPart004_length originalPart005 originalPart005_length originalPart006 originalPart006_length originalPart007 originalPart007_length originalPart008 originalPart008_length from ImbalancedChen.P4AOriginalSavedSixthArchive
open private originalPart009 originalPart009_length originalPart010 originalPart010_length originalPart011 originalPart011_length originalPart012 originalPart012_length originalPart013 originalPart013_length originalPart014 originalPart014_length originalPart015 originalPart015_length originalPart016 originalPart016_length originalPart017 originalPart017_length from ImbalancedChen.P4AOriginalSavedSixthArchive
open private originalPart018 originalPart018_length originalPart019 originalPart019_length originalPart020 originalPart020_length originalPart021 originalPart021_length originalPart022 originalPart022_length originalPart023 originalPart023_length originalPart024 originalPart024_length originalPart025 originalPart025_length originalPart026 originalPart026_length from ImbalancedChen.P4AOriginalSavedSixthArchive
open private originalPart027 originalPart027_length originalPart028 originalPart028_length originalPart029 originalPart029_length originalPart030 originalPart030_length originalPart031 originalPart031_length originalPart032 originalPart032_length originalPart033 originalPart033_length originalPart034 originalPart034_length originalPart035 originalPart035_length from ImbalancedChen.P4AOriginalSavedSixthArchive
open private originalPart036 originalPart036_length originalPart037 originalPart037_length originalPart038 originalPart038_length originalPart039 originalPart039_length originalPart040 originalPart040_length originalPart041 originalPart041_length originalPart042 originalPart042_length originalPart043 originalPart043_length originalPart044 originalPart044_length from ImbalancedChen.P4AOriginalSavedSixthArchive
open private originalPart045 originalPart045_length originalPart046 originalPart046_length originalPart047 originalPart047_length originalPart048 originalPart048_length originalPart049 originalPart049_length originalPart050 originalPart050_length originalPart051 originalPart051_length originalPart052 originalPart052_length originalPart053 originalPart053_length from ImbalancedChen.P4AOriginalSavedSixthArchive
attribute [local irreducible] originalPart000 originalPart001 originalPart002 originalPart003 originalPart004 originalPart005 originalPart006 originalPart007 originalPart008 originalPart009 originalPart010 originalPart011 originalPart012 originalPart013 originalPart014 originalPart015 originalPart016 originalPart017 originalPart018 originalPart019 originalPart020 originalPart021 originalPart022 originalPart023 originalPart024 originalPart025 originalPart026 originalPart027 originalPart028 originalPart029 originalPart030 originalPart031 originalPart032 originalPart033 originalPart034 originalPart035 originalPart036 originalPart037 originalPart038 originalPart039 originalPart040 originalPart041 originalPart042 originalPart043 originalPart044 originalPart045 originalPart046 originalPart047 originalPart048 originalPart049 originalPart050 originalPart051 originalPart052 originalPart053

private theorem glue {l r : ByteLiteral} {o n : ℕ}
    (h : l.byteLength = n) (hl : Valid l o) (hr : Valid r (o+n)) :
    Valid (.node l r) o := by
  apply valid_node hl
  rw [h]
  exact hr

private theorem glueLength {l r : ByteLiteral} {m n : ℕ}
    (hl : l.byteLength = m) (hr : r.byteLength = n) :
    (ByteLiteral.node l r).byteLength = m+n :=
  congrArg₂ Nat.add hl hr

theorem original_valid : Valid originalLiteral 0 := by
  unfold originalLiteral
  exact (glue (glueLength (glueLength (glueLength (glueLength (glueLength originalPart000_length originalPart001_length) (glueLength originalPart002_length originalPart003_length)) (glueLength (glueLength originalPart004_length originalPart005_length) (glueLength originalPart006_length originalPart007_length))) (glueLength (glueLength (glueLength originalPart008_length originalPart009_length) (glueLength originalPart010_length originalPart011_length)) (glueLength (glueLength originalPart012_length originalPart013_length) (glueLength originalPart014_length originalPart015_length)))) (glueLength (glueLength (glueLength (glueLength originalPart016_length originalPart017_length) (glueLength originalPart018_length originalPart019_length)) (glueLength (glueLength originalPart020_length originalPart021_length) (glueLength originalPart022_length originalPart023_length))) (glueLength (glueLength (glueLength originalPart024_length originalPart025_length) (glueLength originalPart026_length originalPart027_length)) (glueLength (glueLength originalPart028_length originalPart029_length) (glueLength originalPart030_length originalPart031_length))))) (glue (glueLength (glueLength (glueLength (glueLength originalPart000_length originalPart001_length) (glueLength originalPart002_length originalPart003_length)) (glueLength (glueLength originalPart004_length originalPart005_length) (glueLength originalPart006_length originalPart007_length))) (glueLength (glueLength (glueLength originalPart008_length originalPart009_length) (glueLength originalPart010_length originalPart011_length)) (glueLength (glueLength originalPart012_length originalPart013_length) (glueLength originalPart014_length originalPart015_length)))) (glue (glueLength (glueLength (glueLength originalPart000_length originalPart001_length) (glueLength originalPart002_length originalPart003_length)) (glueLength (glueLength originalPart004_length originalPart005_length) (glueLength originalPart006_length originalPart007_length))) (glue (glueLength (glueLength originalPart000_length originalPart001_length) (glueLength originalPart002_length originalPart003_length)) (glue (glueLength originalPart000_length originalPart001_length) (glue originalPart000_length part000_valid part001_valid) (glue originalPart002_length part002_valid part003_valid)) (glue (glueLength originalPart004_length originalPart005_length) (glue originalPart004_length part004_valid part005_valid) (glue originalPart006_length part006_valid part007_valid))) (glue (glueLength (glueLength originalPart008_length originalPart009_length) (glueLength originalPart010_length originalPart011_length)) (glue (glueLength originalPart008_length originalPart009_length) (glue originalPart008_length part008_valid part009_valid) (glue originalPart010_length part010_valid part011_valid)) (glue (glueLength originalPart012_length originalPart013_length) (glue originalPart012_length part012_valid part013_valid) (glue originalPart014_length part014_valid part015_valid)))) (glue (glueLength (glueLength (glueLength originalPart016_length originalPart017_length) (glueLength originalPart018_length originalPart019_length)) (glueLength (glueLength originalPart020_length originalPart021_length) (glueLength originalPart022_length originalPart023_length))) (glue (glueLength (glueLength originalPart016_length originalPart017_length) (glueLength originalPart018_length originalPart019_length)) (glue (glueLength originalPart016_length originalPart017_length) (glue originalPart016_length part016_valid part017_valid) (glue originalPart018_length part018_valid part019_valid)) (glue (glueLength originalPart020_length originalPart021_length) (glue originalPart020_length part020_valid part021_valid) (glue originalPart022_length part022_valid part023_valid))) (glue (glueLength (glueLength originalPart024_length originalPart025_length) (glueLength originalPart026_length originalPart027_length)) (glue (glueLength originalPart024_length originalPart025_length) (glue originalPart024_length part024_valid part025_valid) (glue originalPart026_length part026_valid part027_valid)) (glue (glueLength originalPart028_length originalPart029_length) (glue originalPart028_length part028_valid part029_valid) (glue originalPart030_length part030_valid part031_valid))))) (glue (glueLength (glueLength (glueLength (glueLength originalPart032_length originalPart033_length) (glueLength originalPart034_length originalPart035_length)) (glueLength (glueLength originalPart036_length originalPart037_length) (glueLength originalPart038_length originalPart039_length))) (glueLength (glueLength (glueLength originalPart040_length originalPart041_length) (glueLength originalPart042_length originalPart043_length)) (glueLength (glueLength originalPart044_length originalPart045_length) (glueLength originalPart046_length originalPart047_length)))) (glue (glueLength (glueLength (glueLength originalPart032_length originalPart033_length) (glueLength originalPart034_length originalPart035_length)) (glueLength (glueLength originalPart036_length originalPart037_length) (glueLength originalPart038_length originalPart039_length))) (glue (glueLength (glueLength originalPart032_length originalPart033_length) (glueLength originalPart034_length originalPart035_length)) (glue (glueLength originalPart032_length originalPart033_length) (glue originalPart032_length part032_valid part033_valid) (glue originalPart034_length part034_valid part035_valid)) (glue (glueLength originalPart036_length originalPart037_length) (glue originalPart036_length part036_valid part037_valid) (glue originalPart038_length part038_valid part039_valid))) (glue (glueLength (glueLength originalPart040_length originalPart041_length) (glueLength originalPart042_length originalPart043_length)) (glue (glueLength originalPart040_length originalPart041_length) (glue originalPart040_length part040_valid part041_valid) (glue originalPart042_length part042_valid part043_valid)) (glue (glueLength originalPart044_length originalPart045_length) (glue originalPart044_length part044_valid part045_valid) (glue originalPart046_length part046_valid part047_valid)))) (glue (glueLength (glueLength originalPart048_length originalPart049_length) (glueLength originalPart050_length originalPart051_length)) (glue (glueLength originalPart048_length originalPart049_length) (glue originalPart048_length part048_valid part049_valid) (glue originalPart050_length part050_valid part051_valid)) (glue originalPart052_length part052_valid part053_valid))))

/-- Every original NPY row's first key is certified by its original
eight-byte field. No re-encoded typed archive is used. -/
theorem original_firstKey_le (i : Row) :
    word i 1 ≤ (77:ℤ) := by
  let k := 128+8*(11*i.val+1)
  have hk : k+8 ≤ originalLiteral.byteLength := by
    rw [original_length]
    dsimp [k]
    have hi := i.isLt
    omega
  have hu : unsignedWord i 1 ≤ 77 := by
    change unsignedLE ((originalLiteral.bytes.drop k).take 8) ≤ 77
    apply original_valid.2 k hk
    · dsimp [k]; omega
    · dsimp [k]; omega
    · dsimp [k]; omega
  unfold word
  rw [if_pos (hu.trans_lt (by decide : (77:ℕ)<2^63))]
  exact_mod_cast hu

theorem actual_source_first_lt_mu (i : Row) (t : SixPoint)
    (h : Source i t) : t 0 < mu := by
  have ht := (h.2.1 (0:Fin 6)).2
  change t 0 < ((word i 1:ℝ)+1)/denominator i at ht
  rw [h.1] at ht
  have hkey : (word i 1:ℝ) ≤ 77 := by exact_mod_cast original_firstKey_le i
  unfold mu
  linarith

/-- The previous conditional interface is now instantiated with the
exact original 632104 source rows, old comparison and endpoint. -/
abbrev actualSaved : SavedSixthInput := ⟨Source,oldUpper,endpoint⟩

theorem actualSaved_below (i : Fin 632104) (t : SixPoint)
    (h : actualSaved.source i t) : t 0 ≤ mu :=
  (actual_source_first_lt_mu i t h).le

theorem actual_complete6_gain_preserved (d : OriginalData) (m N cap : ℕ)
    (hN : 1 ≤ (N:ℝ)) (z : ℝ) :
    poly (policy5 d m N false) N cap z -
      poly (completePolicy6 actualSaved d m N false) N cap z =
    poly (policy5 d m N true) N cap z -
      poly (completePolicy6 actualSaved d m N true) N cap z :=
  complete6_gain_preserved actualSaved actualSaved_below d m N cap hN z

abbrev actual87 (d : OriginalData) (m N : ℕ) (finite : Bool) :=
  raw87Policy N (completePolicy6 actualSaved d m N finite)

theorem actual87_difference_eq_raw5 (d : OriginalData) (m N : ℕ)
    (hN : 1 ≤ (N:ℝ)) :
    rawRoot (actual87 d m N false) N - rawRoot (actual87 d m N true) N =
      raw5 d m N false - raw5 d m N true :=
  raw87_difference_eq_raw5 actualSaved actualSaved_below d m N hN

/-- This pays the entire finite fallback defect on the literal saved
sixth and original 87-source direct continuation, with the original
checked fourth-record input. Numerical gains, full87 unique ownership,
and finite boxed compilation are not inferred from this result. -/
theorem exists_actual87_raw_payment
    (records : List FourthWireRow) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (he : 0 < (e:ℝ)) (hes : (e:ℝ) < (3/256:ℝ)/100)
    (hchi : chi < (e:ℝ)/10) :
    let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      |(rawRoot (actual87 d m N false) N-rawRoot (actual87 d m N true) N) *
        Real.log (N:ℝ)/singularSeries N| < densityReserve/8 := by
  obtain ⟨m,N0,hm,hN0,H⟩ := exists_same_mesh_late_raw_payment records e q chi omega he hes hchi
  exact ⟨m,N0,hm,hN0,fun N hN hEven => (H N hN hEven).2 actualSaved actualSaved_below⟩

theorem exists_actual87_physical_payment
    (records : List FourthWireRow) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (he : 0 < (e:ℝ)) (hes : (e:ℝ) < (3/256:ℝ)/100)
    (hchi : chi < (e:ℝ)/10) (nu eta epsilonMax : ℝ)
    (hnu : 0 < nu) (heta : 0 < eta) (hmax : 0 < epsilonMax) :
    let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
    ∃ m : ℕ, 2 ≤ m ∧ ∃ eps : ℝ,
      0 < eps ∧ eps < 1/8 ∧ eps < epsilonMax ∧
      nu*eps < sigma m/128 ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
        let w := (N:ℝ)^(nu*eps^2)
        let z := (N:ℝ)^(19/96:ℝ)
        let L := (N:ℝ)^(nu*eps)
        1 < w ∧ 1 < L ∧ w ≤ z ∧ w ≤ L ∧ z ≤ (N:ℝ) ∧
        P1HistoricalFifthFiniteFallbackPhysicalDensity.normalize N
          (physicalAt (actual87 d m N true) N w z L) ≤
        P1HistoricalFifthFiniteFallbackPhysicalDensity.normalize N
          (rawRoot (actual87 d m N false) N) + densityReserve/8 + eta := by
  obtain ⟨m,hm,eps,hε,hε8,hεmax,hεsigma,N0,hN0,H⟩ :=
    exists_same_mesh_late_physical_payment records e q chi omega he hes hchi nu eta epsilonMax hnu heta hmax
  refine ⟨m,hm,eps,hε,hε8,hεmax,hεsigma,N0,hN0,?_⟩
  intro N hN hEven
  obtain ⟨hw,hL,hwz,hwL,hzN,_,h87⟩ := H N hN hEven
  exact ⟨hw,hL,hwz,hwL,hzN,h87 actualSaved actualSaved_below⟩

end
end ImbalancedChen.P1SavedSixthFirstKeyBinding
