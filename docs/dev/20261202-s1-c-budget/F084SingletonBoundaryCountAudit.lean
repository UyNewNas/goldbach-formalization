import ImbalancedChen.P2EnhancedSingletonBoundaryCount

open Finset ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonSignedAP
open scoped Classical

example
    (N cap rank m : ℕ) (Q w : ℝ) (hm : RoughPrimeSupportedAt w m)
    (hR : 1 < Q / (m : ℝ)) (hw : w ≤ Q / (m : ℝ)) :
    let P := actualSmallPrimeFinset N cap w
    singletonCellSignedCount N cap rank Q w m =
      singletonSiftedPrimeCount N m P +
        (if Even rank then -1 else (1 : ℝ)) *
          ∑ q ∈ P, ∑ s ∈ singletonRosserBoundaryTerms N cap rank w (Q / (m : ℝ)) q,
            singletonSiftedPrimeCount N (m * (q * s.prod id)) (P.filter (· < q)) := by
  exact singletonCellSignedCount_eq_sifted_add_boundaries N cap rank m Q w hm hR hw

example {N cap rank m q : ℕ} {Q w : ℝ}
    (hm : 0 < m) (hw0 : 0 < w)
    (hw : (if Even rank then w ^ 2 else w) ≤ Q / (m : ℝ))
    (hq : q ∈ actualSmallPrimeFinset N cap w)
    {s : Finset ℕ} (hs : s ∈ singletonRosserBoundaryTerms N cap rank w (Q / (m : ℝ)) q) :
    ((m * (q * s.prod id) : ℕ) : ℝ) < Q := by
  exact singletonRosserBoundary_modulus_lt hm hw0 hw hq hs

example {N cap rank m q : ℕ} {w R : ℝ}
    (hm : RoughPrimeSupportedAt w m) (hmN : m.Coprime N)
    (hq : q ∈ actualSmallPrimeFinset N cap w)
    {s : Finset ℕ} (hs : s ∈ singletonRosserBoundaryTerms N cap rank w R q) :
    (m * (q * s.prod id)).Coprime N ∧
      ∀ p ∈ (actualSmallPrimeFinset N cap w).filter (· < q), p.Coprime (m * (q * s.prod id)) := by
  exact singletonRosserBoundary_coprime hm hmN hq hs

example
    (N cap rank : ℕ) (w R : ℝ) (hEven : Even N)
    (hcap : w ≤ (cap : ℝ)) (hR : 1 < R) (hw : w ≤ R) :
    let P := actualSmallPrimeFinset N cap w
    singletonCellSmallDensity N cap rank w R =
      actualSmallEulerProduct N cap w +
        (if Even rank then -1 else (1 : ℝ)) *
          ∑ q ∈ P, ∑ s ∈ singletonRosserBoundaryTerms N cap rank w R q,
            actualSmallEulerProduct N cap (q : ℝ) / (Nat.totient (q * s.prod id) : ℝ) := by
  exact singletonCellSmallDensity_eq_euler_add_boundaries N cap rank w R hEven hcap hR hw

example (N m : ℕ) (P : Finset ℕ) (hm : 0 < m)
    (hcop : ∀ q ∈ P, q.Coprime m) :
    singletonSiftedPrimeCount N m P =
      (((range (N / m + 1)).filter (fun k =>
        (N - m * k).Prime ∧ ∀ q ∈ P, ¬q ∣ k)).card : ℝ) := by
  exact singletonSiftedPrimeCount_eq_quotient N m P hm hcop

#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonCellSignedCount_eq_sifted_add_boundaries
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonRosserBoundary_modulus_lt
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonRosserBoundary_coprime
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonCellSmallDensity_eq_euler_add_boundaries
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonSiftedPrimeCount_eq_quotient
