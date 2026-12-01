import ImbalancedChen.P3BM001GramRestoration

/-! Direct application of the previously audited alpha-common-prime
Gram estimate to the actual disjoint deletion in the restored block.
The two modules use different Decidable instances for logically
identical masks; compare their actual terms rather than defeq search. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators

private abbrev C (X : ℝ) : Finset ℕ :=
  Icc (Nat.ceil X) (Nat.floor (2*X))

set_option maxHeartbeats 500000 in
theorem eventually_alphaMask_logAccuracy
    (A : ℕ) {delta : ℝ} (hdelta : 0<delta) :
    ∀ᶠ x : ℝ in atTop, ∀ (U Q D R : ℝ),
      1≤U → 1≤Q → 1≤D → 1≤R → U≤x → D≤x → R≤x →
      Q*D≤U*x^(-delta) →
      ∀ (S : Finset ℕ) (L : ℕ),
      S⊆Icc 1 (Nat.floor (2*U)) →
      (Real.log x)^(A+7)≤(L:ℝ)-1 →
      ∀ (alpha : ℕ→ℂ) (psi : ℕ→ℝ) (eta : ℕ→ℕ→ℂ),
      (∀ n∈S,‖alpha n‖≤1) →
      (∀ q∈C Q,|psi q|≤1) →
      (∀ d∈C D,∀ r∈C R,‖eta d r‖≤(d.divisors.card:ℝ)*(r.divisors.card:ℝ)) →
      ‖block S (C Q) (C D) (C R) alpha eta psi (alphaMask L)‖ ≤
        160*(3:ℝ)^7*U^2/(Q*D*(Real.log x)^A) := by
  filter_upwards [eventually_principal_alpha_common_gram_logAccuracy A hdelta] with x hx
  intro U Q D R hU hQ hD hR hUx hDx hRx hmarg S L hS hL alpha psi eta ha hpsi heta
  have hb := hx U Q D R hU hQ hD hR hUx hDx hRx hmarg S L hS hL
    alpha psi eta ha hpsi heta (fun ell r s _ _=>¬modulusBad L ell r s)
  refine le_trans ?_ hb
  apply le_of_eq
  congr 1
  unfold block
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  congr 1
  unfold pairMass alphaMask commonPrime
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    exact h2 ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.2,h1.2.2.2.1⟩
  · exfalso
    exact h1 ⟨h3.1,h3.2.1,h3.2.2.1,h3.2.2.2.2,h3.2.2.2.1⟩
  · rfl

end
end ImbalancedChen.Part3.M001
