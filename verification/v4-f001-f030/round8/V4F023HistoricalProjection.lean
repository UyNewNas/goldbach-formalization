import ImbalancedChen.P1Full87OriginalFourthTaggedDensity

/-! V4 F023.tag / F023 historical-family projection.
The exact source data, schedule, even target, cutoff and rho are retained.
No assertion about a changed keep/tag or F037.identity. SOURCE_ONLY until
compiled and independently replayed in the original joint environment. -/
namespace ImbalancedChen.P1Full87OriginalFourthTaggedDensity
noncomputable section
open scoped Classical BigOperators
open P1OriginalFourthArchiveWireSource
open P1HistoricalFifthCommonSourceData (sourceData)
open P1HistoricalFifthFiniteFallbackPolicy (sigma)
open P1Full87ActualTaggedCoefficient (rho)
open P4AOriginalFull87HistoryCore (width)

theorem exists_original_fourth_F023_projection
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
        (∀ k : ℤ, 0 ≤ actualSmallRoughIndicator N z k ∧
          actualSmallRoughIndicator N z k ≤
          physicalDivisorSum moduli Rho k.natAbs) ∧
        (∀ b : ℕ, |Rho b| ≤ 1) ∧
        (∀ b : ℕ, Rho b ≠ 0 →
          Squarefree b ∧ b.Coprime N ∧ (b:ℝ) < (N:ℝ)^(599/1000:ℝ)) := by
  obtain ⟨r0, Hr⟩ :=
    exists_original_fourth_tagged_source_gain nu eta betaMax hnu heta hMax
  refine ⟨r0, ?_⟩
  intro r hr
  obtain ⟨n0, Hn⟩ := Hr r hr
  refine ⟨n0, ?_⟩
  intro n hn
  obtain ⟨e0, he0, He⟩ := Hn n hn
  refine ⟨e0, he0, ?_⟩
  intro e he hee chi hchi hchie
  obtain ⟨q0, hq0, Hq⟩ := He e he hee chi hchi hchie
  refine ⟨q0, hq0, ?_⟩
  intro q hq omega homega
  obtain ⟨m, hm, beta, hbeta, hbeta8, hbetaMax, hsmall, hsigma,
    tau0, htau0, N0, hN0, Hfamily⟩ := Hq q hq omega homega
  refine ⟨m, hm, beta, hbeta, hbeta8, hbetaMax, hsmall, hsigma,
    tau0, htau0, N0, hN0, ?_⟩
  intro N hN hEven tau ht htau
  obtain ⟨hw, hL, hwz, hwL, hzN, _, hmajorant, hbound, hsupport⟩ :=
    Hfamily N hN hEven tau ht htau
  refine ⟨hw, hL, hwz, hwL, hzN, ?_, hbound, hsupport⟩
  intro k
  exact ⟨actualSmallRoughIndicator_nonneg N _ k, hmajorant k⟩

end
end ImbalancedChen.P1Full87OriginalFourthTaggedDensity
