import ImbalancedChen.P5OriginalU5SelectedEndpoint

open Filter
open ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite
open ImbalancedChen.P2OriginalPairSourceReceiver ImbalancedChen.P2OriginalSelectedPairNativeData
open ImbalancedChen.P2OriginalLowerWholeBoxBranchSelect (CandidateBank)

example (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (R : PairRange) (mesh : ℕ) (bank : CandidateBank mesh)
        (buffer : ℚ) (β B : ℝ) (D Y : ℕ) (smooth : ℕ → ℝ),
        0 ≤ buffer → buffer ≤ 1 / 1000 → 0 < β → β < 1 / 8 →
        attachmentNu * β ≤ (buffer : ℝ) → Y ≤ N →
        D ≤ Nat.ceil ((N : ℝ) / Real.log (N : ℝ) ^ (A + 3)) →
        (∀ p ∈ chenPrimePrefix (2 * N), 0 ≤ smooth p ∧ smooth p ≤ 1) →
        (∀ p ∈ chenPrimePrefix (2 * N), Y < p → p ≤ N → smooth p = 1) →
        (∀ p ∈ chenPrimePrefix (2 * N), N + D < p → smooth p = 0) →
        |primitiveClassicalComplement B N β (selectedPolicy R bank buffer false N) -
          (Part3.primeProductSignedError 1 (2 * N) N
            (liveClassicalTailModuli B N β (selectedPolicy R bank buffer false N))
            (physicalRho N β (selectedPolicy R bank buffer false N))
            (P5S1SingletonPP.singletonWeight (2 * N) smooth) +
           Part3.primeProductSignedError 1 (2 * N) N
            (liveClassicalTailModuli B N β (selectedPolicy R bank buffer false N))
            (physicalRho N β (selectedPolicy R bank buffer false N))
            (P5S1SingletonPP.singletonWeight (2 * N) (singletonLowerTrimWeight Y smooth)))| ≤
          40 * (N : ℝ) / Real.log (N : ℝ) ^ A :=
  eventually_selected_primitiveComplement_endpoint_paid A

#print axioms eventually_selected_primitiveComplement_endpoint_paid
