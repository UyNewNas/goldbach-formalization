import ImbalancedChen.P5OriginalU5SelectedLowerTrim

open Filter
open ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite
open ImbalancedChen.P2OriginalPairSourceReceiver ImbalancedChen.P2OriginalSelectedPairNativeData
open ImbalancedChen.P2OriginalLowerWholeBoxBranchSelect (CandidateBank)

example (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (R : PairRange) (mesh : ℕ) (bank : CandidateBank mesh)
        (buffer : ℚ) (β B : ℝ) (D : ℕ) (smooth : ℕ → ℝ),
        0 ≤ buffer → buffer ≤ 1 / 1000 → 0 < β → β < 1 / 8 →
        attachmentNu * β ≤ (buffer : ℝ) →
        D ≤ Nat.ceil ((N : ℝ) / Real.log (N : ℝ) ^ 6) →
        (∀ p ∈ chenPrimePrefix (2 * N), 0 ≤ smooth p ∧ smooth p ≤ 1) →
        (∀ p ∈ chenPrimePrefix (2 * N), originalSingletonLowerCut κ N < p → p ≤ N →
          smooth p = 1) →
        (∀ p ∈ chenPrimePrefix (2 * N), N + D < p → smooth p = 0) →
        |primitiveClassicalComplement B N β (selectedPolicy R bank buffer false N) -
          Part3.primeProductSignedError 1 (2 * N) N
            (liveClassicalTailModuli B N β (selectedPolicy R bank buffer false N))
            (physicalRho N β (selectedPolicy R bank buffer false N))
            (P5S1SingletonPP.singletonWeight (2 * N) smooth)| ≤ δ * singularNormalization N :=
  eventually_selected_primitiveComplement_smooth_paid κ hκ hκ1 δ hδ

#print axioms exists_originalU5_singletonLowerTrim_power
#print axioms eventually_selected_primitiveComplement_smooth_paid
