import ImbalancedChen.P1Full87ActualCompilerReads
import ImbalancedChen.P1Full87ActualTaggedSupport
import ImbalancedChen.P1Full87ActualJointDensity

/-!
One named tagged coefficient for the actual Full87 finite-fallback policy.
Its coarse tag is the genuine finite read word, not an arbitrary input.
The original 87-integral gain, pointwise majorant, absolute bound, arithmetic
carrier and strict 599/1000 support all refer to this same coefficient.

The density conclusion deliberately retains the literal changed-cell mass.
The uniform beta-attachment estimate bounds its contribution, but this file
does not claim that a pre-N width pays that mass. The native wall supplier,
the complete original fourth payload, all22 numerical closure and signed
prime-product factorization remain separate obligations.

Frozen source: b09e5791235ea2249ebc100db9d728251b276efa,
sieve-appendix.tex, sv:finite-realization: causal ancestor labels, even outer
and odd inner rounding, sign-sensitive beta attachment, and choices before N.
-/
namespace ImbalancedChen.P1Full87ActualTaggedCoefficient
noncomputable section
open scoped Classical BigOperators
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1Full87ActualCompilerReads (keep tag)
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P1HistoricalFifthCommonSourceData (sourceData)
open P1HistoricalFifthFiniteFallbackArchivePayment (rowsFromRecords admissionFromRecords)
open P1HistoricalFifthFiniteFallbackPolicy (sigma)
open P4AOriginalFull87HistoryCore (width)
open P4AOriginalFull87SourceDictionary (Cell)
open P4AOriginalFull87SourcePrimeTests (cellIntegral)
open P4AOriginalVariableFifthPhysicalLedger (raw)
open P1Full87ActualFiniteEighth (parent6)

attribute [local irreducible] P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- The coefficient uses the actual policy and its actual causal finite tag. -/
def rho (delta : ℝ) (n : ℕ) (d : OriginalData) (m N cap : ℕ)
    (w z tau L : ℝ) : ℕ → ℝ :=
  P4AUpperTaggedBetaAttachment.rho (keep delta n d m N) (tag delta n d m N)
    N cap w z tau L

/-- Actual source data and one pre-N schedule reach a genuine tagged upper
coefficient. Its remaining density defect is an explicit, nonnegative finite
sum of changed cells, rather than an assumed small error or a second rho. -/
theorem exists_tagged_source_gain_with_defect
    (records : List FourthWireRow) (nu eta betaMax : ℝ)
    (hnu : 0 < nu) (heta : 0 < eta) (hMax : 0 < betaMax) :
    ∃ B : ℝ, 0 < B ∧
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
        let changed := P4AUpperTaggedParityCompiler.changedMass
          (keep (width r) n d m N) (tag (width r) n d m N) N N w z tau
        1 < w ∧ 1 < L ∧ w ≤ z ∧ w ≤ L ∧ z ≤ (N:ℝ) ∧
        physicalDensitySum moduli Rho * Real.log (N:ℝ) / singularSeries N <
          raw (parent6 d m N false) N N 0 z * Real.log (N:ℝ) / singularSeries N -
            (∑ c : Cell, cellIntegral c) + eta + (B/(nu*beta^2))*changed ∧
        (∀ k : ℤ, actualSmallRoughIndicator N z k ≤
          physicalDivisorSum moduli Rho k.natAbs) ∧
        (∀ b : ℕ, |Rho b| ≤ 1) ∧
        (∀ b : ℕ, Rho b ≠ 0 →
          Squarefree b ∧ b.Coprime N ∧ (b:ℝ) < (N:ℝ)^(599/1000:ℝ)) := by
  obtain ⟨B,hB,HB⟩ := P4AUpperTaggedBetaAttachment.exists_density_difference_le_changedMass
  obtain ⟨r0,Hr⟩ :=
    P1Full87ActualJointDensity.exists_actual_finite_presieve_source_gain
      records nu eta betaMax hnu heta hMax
  refine ⟨B,hB,r0,?_⟩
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
  obtain ⟨m,hm,beta,hbeta,hbeta8,hbetaMax,hsmall,hsigma,Na,hNa,Ha⟩ := Hq q hq omega homega
  have hde : 0 ≤ d.e := by change (0:ℚ) ≤ e; exact_mod_cast he.le
  have hwexp : 0 < nu*beta^2 := mul_pos hnu (sq_pos_of_pos hbeta)
  obtain ⟨tau0,htau0,Hsupport⟩ :=
    P1Full87ActualTaggedSupport.data_physical_range (width r) n d hde m
      (nu*beta^2) (nu*beta) hwexp hsmall
  obtain ⟨Nb,hNb,Hdiff⟩ := HB nu hnu beta hbeta hbeta8
  refine ⟨m,hm,beta,hbeta,hbeta8,hbetaMax,hsmall,hsigma,tau0,htau0,
    max Na Nb,hNa.trans (le_max_left _ _),?_⟩
  intro N hN hEven tau ht hsmalltau
  have haN : Na ≤ N := (le_max_left _ _).trans hN
  have hbN : Nb ≤ N := (le_max_right _ _).trans hN
  have hN2 : 2 ≤ N := hNa.trans haN
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos hNr
  have hs : 0 < singularSeries N := singularSeries_pos N
  obtain ⟨hw,hL,hwz,hwL,hzN,hgain,_,_,_⟩ := Ha N haN hEven
  let w := (N:ℝ)^(nu*beta^2)
  let z := (N:ℝ)^(19/96:ℝ)
  let L := (N:ℝ)^(nu*beta)
  let F := keep (width r) n d m N
  let tags := tag (width r) n d m N
  let A := physicalDensitySum (P4AUpperTaggedBetaAttachment.support N N w z)
    (rho (width r) n d m N N w z tau L)
  let R := physicalDensitySum (actualSmallRoughModuli F N N w z)
    (actualSmallRoughRho F N N w z L)
  let E := (B/(nu*beta^2))*P4AUpperTaggedParityCompiler.changedMass F tags N N w z tau
  have hdiff := Hdiff N hbN hEven N (hwz.trans hzN) F tags z tau
  change |A-R| ≤ E*(singularSeries N/Real.log (N:ℝ)) at hdiff
  have hupper := (le_abs_self (A-R)).trans hdiff
  have hscaled := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hupper hlog.le) hs.le
  have hcancel : (E*(singularSeries N/Real.log (N:ℝ)))*Real.log (N:ℝ)/singularSeries N = E := by
    field_simp [hs.ne',hlog.ne']
  rw [sub_mul,sub_div,hcancel] at hscaled
  refine ⟨hw,hL,hwz,hwL,hzN,?_,?_,?_,?_⟩
  · change A*Real.log (N:ℝ)/singularSeries N <
      raw (parent6 d m N false) N N 0 z * Real.log (N:ℝ)/singularSeries N -
        (∑ c : Cell, cellIntegral c) + eta + E
    change R*Real.log (N:ℝ)/singularSeries N < _ at hgain
    linarith only [hgain,hscaled]
  · intro k
    exact P4AUpperTaggedBetaAttachment.rho_majorant F tags N N w z tau L
      hL hwL hwz hzN k
  · intro b
    exact P4AUpperTaggedBetaAttachment.rho_abs_le_one F tags N N w z tau L b
  · intro b hb
    have hmem : b ∈ P4AUpperTaggedBetaAttachment.support N N w z := by
      by_contra hn
      exact hb (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hn)
    refine ⟨P4AUpperTaggedBetaAttachment.support_squarefree N N w z hmem,
      P4AUpperTaggedBetaAttachment.support_coprime_target N N w z hmem,?_⟩
    exact (Hsupport tau ht hsmalltau).2 N N hN2 z tags b hb

end
end ImbalancedChen.P1Full87ActualTaggedCoefficient
