import ImbalancedChen.P1OriginalFourthArchiveWireSource
import ImbalancedChen.P1Full87ActualTaggedDensity

/-!
Attach the original fourth wire archive to the Full87 tagged density theorem.
The source bank and the density estimate use the same producer rows and
integer admission predicate.
-/
namespace ImbalancedChen.P1Full87OriginalFourthTaggedDensity
noncomputable section
open scoped Classical BigOperators
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow toCommonRow_producer)
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P1HistoricalFifthCommonSourceData (sourceData)
open P1HistoricalFifthFiniteFallbackArchivePayment (rowsFromRecords admissionFromRecords)
open P1Full87ActualTaggedCoefficient (rho)
open P1HistoricalFifthFiniteFallbackPolicy (sigma)
open P4AOriginalFull87HistoryCore (width)
open P4AOriginalFull87SourceDictionary (Cell)
open P4AOriginalFull87SourcePrimeTests (cellIntegral)
open P4AOriginalVariableFifthPhysicalLedger (raw)
open P1Full87ActualFiniteEighth (parent6)

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

def originalRecords : List FourthWireRow := originalFourthWireRows.map toCommonRow

theorem originalRecords_length : originalRecords.length = 3699127 := by
  rw [originalRecords, List.length_map]
  exact originalFourth_wire_source.2.1

theorem original_rows_eq : rowsFromRecords originalRecords = originalRows4 := by
  simp only [originalRecords, rowsFromRecords, originalRows4, List.map_map,
    Function.comp_def, toCommonRow_producer]

theorem original_admission_eq : admissionFromRecords originalRecords = originalAdmission4 := by
  funext r
  apply propext
  constructor
  · rintro ⟨common, hmem, hrow, hgeometry⟩
    obtain ⟨wire, hw, rfl⟩ := List.mem_map.mp hmem
    exact ⟨wire, hw, (toCommonRow_producer wire).symm.trans hrow, hgeometry⟩
  · rintro ⟨wire, hw, hrow, hgeometry⟩
    exact ⟨toCommonRow wire, List.mem_map.mpr ⟨wire, hw, rfl⟩,
      (toCommonRow_producer wire).trans hrow, hgeometry⟩

/-- The Full87 tagged density estimate specialized to the original fourth archive. -/
theorem exists_original_fourth_tagged_source_gain
    (nu eta betaMax : ℝ)
    (hnu : 0 < nu) (heta : 0 < eta) (hMax : 0 < betaMax) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ n0 : ℕ, ∀ n ≥ n0,
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
    ∀ chi : ℝ, 0 < chi → chi < (e:ℝ)/10 →
    ∃ q0 : ℕ, 0 < q0 ∧ ∀ q ≥ q0, ∀ omega : ℝ, omega ≤ 1/100 →
    let d := sourceData originalRows4 originalAdmission4 e q chi omega
    ∃ m : ℕ, 2 ≤ m ∧ ∃ beta : ℝ, 0 < beta ∧ beta < 1/8 ∧ beta < betaMax ∧
      nu*beta < 1/1000 ∧ nu*beta < sigma m/128 ∧
      ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N ≥ N0, Even N → ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
        let w := (N:ℝ)^(nu*beta^2)
        let z := (N:ℝ)^(19/96:ℝ)
        let L := (N:ℝ)^(nu*beta)
        let moduli := P4AUpperTaggedBetaAttachment.support N N w z
        let Rho := rho (width r) n d m N N w z tau L
        1 < w ∧ 1 < L ∧ w ≤ z ∧ w ≤ L ∧ z ≤ (N:ℝ) ∧
        physicalDensitySum moduli Rho * Real.log (N:ℝ) / singularSeries N <
          raw (parent6 d m N false) N N 0 z * Real.log (N:ℝ) / singularSeries N -
            (∑ c : Cell, cellIntegral c) + eta ∧
        (∀ k : ℤ, actualSmallRoughIndicator N z k ≤
          physicalDivisorSum moduli Rho k.natAbs) ∧
        (∀ b : ℕ, |Rho b| ≤ 1) ∧
        (∀ b : ℕ, Rho b ≠ 0 →
          Squarefree b ∧ b.Coprime N ∧ (b:ℝ) < (N:ℝ)^(599/1000:ℝ)) := by
  simpa only [original_rows_eq, original_admission_eq] using
    P1Full87ActualTaggedDensity.exists_tagged_source_gain
      originalRecords nu eta betaMax hnu heta hMax

end
end ImbalancedChen.P1Full87OriginalFourthTaggedDensity
