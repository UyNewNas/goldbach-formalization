import ImbalancedChen.P1Full87ActualTaggedCoefficient
import ImbalancedChen.P1Full87ActualCompilerPayment

/-!
The actual tagged coefficient pays its finite-cell compiler defect with one
pre-N width, at the same beta already chosen for the source/fallback gain.
The finite scalar and native-wall catalogue is fixed by the original coarse
data. No extra native-sign tag, second coefficient, or second beta is chosen.

This closes the fine-grid density transfer for the named actual rho. The
original fourth payload, all22 numerical savings, and signed prime-product
factorization remain separate from this source-level 87-integral estimate.
-/
namespace ImbalancedChen.P1Full87ActualTaggedDensity
noncomputable section
open scoped Classical BigOperators
open P1Full87ActualTaggedCoefficient (rho)
open P1Full87ActualCompilerReads (keep tag)
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P1HistoricalFifthCommonSourceData (sourceData)
open P1HistoricalFifthFiniteFallbackArchivePayment
  (rowsFromRecords admissionFromRecords admissionFromRecords_geometry actual_fifth_geometry)
open P1HistoricalFifthFiniteFallbackPolicy (sigma)
open P4AOriginalFull87HistoryCore (width)
open P4AOriginalFull87SourceDictionary (Cell)
open P4AOriginalFull87SourcePrimeTests (cellIntegral)
open P4AOriginalVariableFifthPhysicalLedger (raw)
open P1Full87ActualFiniteEighth (parent6)

attribute [local irreducible] P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- One actual rho has the pointwise, arithmetic, support and source-gain
conclusions with the changed-cell defect paid at the already selected beta. -/
theorem exists_tagged_source_gain
    (records : List FourthWireRow) (nu eta betaMax : ℝ)
    (hnu : 0 < nu) (heta : 0 < eta) (hMax : 0 < betaMax) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ n0 : ℕ, ∀ n ≥ n0,
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
    ∀ chi : ℝ, 0 < chi → chi < (e:ℝ)/10 →
    ∃ q0 : ℕ, 0 < q0 ∧ ∀ q ≥ q0, ∀ omega : ℝ, omega ≤ 1/100 →
    let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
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
  obtain ⟨B,hB,r0,Hr⟩ :=
    P1Full87ActualTaggedCoefficient.exists_tagged_source_gain_with_defect
      records nu (eta/2) betaMax hnu (by positivity) hMax
  refine ⟨r0,?_⟩
  intro r hr
  obtain ⟨n0,Hn⟩ := Hr r hr
  refine ⟨n0,?_⟩
  intro n hn
  obtain ⟨e0,he0,He⟩ := Hn n hn
  refine ⟨e0,he0,?_⟩
  intro e he hee chi hchi hchie
  obtain ⟨q0,hq0,Hq⟩ := He e he hee chi hchi hchie
  refine ⟨q0,hq0,?_⟩
  intro q hq omega homega
  let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
  obtain ⟨m,hm,beta,hbeta,hbeta8,hbetaMax,hsmall,hsigma,ts,hts,Ns,hNs,Hfamily⟩ :=
    Hq q hq omega homega
  have hde : 0 ≤ d.e := by change (0:ℚ) ≤ e; exact_mod_cast he.le
  have h4 : ∀ a ∈ d.rows4, d.licensed4 a → a.Geometry := by
    intro a _ ha
    exact admissionFromRecords_geometry records a ha
  have hw : 0 < nu*beta^2 := mul_pos hnu (sq_pos_of_pos hbeta)
  have hbeta1 : beta < 1 := hbeta8.trans (by norm_num)
  have hv : nu*beta^2 ≤ (19/96:ℝ) := by
    have hsquare : beta^2 < beta := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hsquare hnu
    linarith only [hmul,hsmall]
  have hrate := P1Full87ActualCompilerPayment.actual_rate (width r) n d hde h4
    (actual_fifth_geometry (rowsFromRecords records) (admissionFromRecords records)
      e q chi omega) m
  obtain ⟨tm,htm,Nm,hNm,Hcost⟩ :=
    P4AFull87PhysicalReserveFromRate.choose_width hrate B (nu*beta^2) (19/96) (eta/2)
      hB hw hv (by norm_num) (by positivity)
  refine ⟨m,hm,beta,hbeta,hbeta8,hbetaMax,hsmall,hsigma,min ts tm,lt_min hts htm,
    max Ns Nm,hNs.trans (le_max_left _ _),?_⟩
  intro N hN hEven tau ht htau
  have hsN : Ns ≤ N := (le_max_left _ _).trans hN
  have hmN : Nm ≤ N := (le_max_right _ _).trans hN
  have htsmall : tau ≤ ts := htau.trans (min_le_left _ _)
  have htmsmall : tau ≤ tm := htau.trans (min_le_right _ _)
  obtain ⟨hwN,hL,hwz,hwL,hzN,hgain,hmajorant,hbound,hsupport⟩ :=
    Hfamily N hsN hEven tau ht htsmall
  have hpaid := Hcost N hmN hEven N tau ht htmsmall
  refine ⟨hwN,hL,hwz,hwL,hzN,?_,hmajorant,hbound,hsupport⟩
  linarith only [hgain,hpaid]

end
end ImbalancedChen.P1Full87ActualTaggedDensity
