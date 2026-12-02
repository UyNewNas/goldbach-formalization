import ImbalancedChen.P2EnhancedSingletonSignedFactor
import ImbalancedChen.P2EnhancedSingletonSignedSupport
import ImbalancedChen.OriginalSelectedEndpointQuotientInflation

/-!
The original full and selected-complement tests on the rough singleton
vector pay the corresponding tests on its upper endpoints. The rank
bound counts all marked and residual rough slots, including the inserted
prime. Selected slots retain their original positions.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P5Z.OriginalOrdinaryBetaRegroup P2EnhancedNativeLowerResidualFactor
open P2EnhancedSelectedSortedDwellMerge OriginalSelectedEndpointQuotientInflation20261026b
open scoped Classical

/-- The full vector and the retained selected complement use one rank
budget. The same original selection is applied before taking upper endpoints. -/
theorem active_rough_endpoint_support {ι : Type*} {N cap p r : ℕ}
    {Q s0 x rho tau lam cover : ℝ} {t : Fin 3 → ℝ} {E : Finset ι} {B : ι → ℕ} {j : ι} {i : Fin 3}
    (hj : j ∈ E) (hp : p ∈ primeWindow (B j * N) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)))
    (hx : 1 < x) (hrho : 0 < rho) (htau : 0 ≤ tau) (hlam : lam ≤ 5 / 8)
    (hw : x ^ rho ≤ cutoff Q (B j) s0) (hQ : Q ≤ x ^ lam)
    (hBrough : RoughPrimeSupportedAt (x ^ rho) (B j))
    (hr : r ∈ roughSupport ((B j * p) * N) cap (x ^ rho) (cutoff Q (B j) s0))
    (ha : lowerRoughWeight ((B j * p) * N) cap (x ^ rho) (cutoff Q (B j) s0)
      (Q / ((B j * p : ℕ) : ℝ)) r ≠ 0)
    (old : List ℕ) (S : ℕ → Prop) (hB : old.prod = B j) (hBsf : Squarefree (B j))
    (hR : 1 < Q / (B j : ℝ)) (ht : 2 ≤ t i) (ht0 : t i ≤ s0) (hgate : 2 ≤ s0 * (1 - 1 / t i))
    (holdPrime : ∀ q ∈ old, q.Prime) (holdSort : old.Pairwise (· ≥ ·))
    (holdWell : actualDwellSupport (x ^ lam) old) (hgates : RemainingSquares (x ^ lam) old S)
    (hselected : ∀ q, S q → q ∈ old)
    (upper : ℕ → ℕ)
    (hsize : ∀ q ∈ (B j * p * r).primeFactorsList.reverse,
      q ≤ upper q ∧ (upper q : ℝ) ≤ x ^ tau * (q : ℝ))
    (hbudget : lam + tau * ((actualRoughVectorRankBound rho : ℝ) + 1) ≤ cover) :
    let v := (B j * p * r).primeFactorsList.reverse
    let A := ((selected old S).map upper).prod
    v.length ≤ actualRoughVectorRankBound rho ∧
      actualDwellSupport (x ^ cover) (v.map upper) ∧
      0 < A ∧ actualDwellSupport (x ^ cover / (A : ℝ)) ((remaining v S).map upper) := by
  let v := (B j * p * r).primeFactorsList.reverse
  have hrough := roughSupport_rough hr
  obtain ⟨hpp, _, hpz, _⟩ := mem_primeWindow.mp hp
  have hmem := active_rough_mem_singletonAtoms hj hp hw hr ha
  obtain ⟨hfull, hsf, _, hselect, hremain, _⟩ := activeAtom_full_and_selected hmem hQ old S hB hBsf
    hR ht ht0 hgate holdPrime holdSort holdWell hgates hselected
  change actualDwellSupport (x ^ lam) v at hfull
  change Squarefree (B j * p * r) at hsf
  change selected v S = selected old S at hselect
  change actualDwellSupport (x ^ lam / ((selected old S).prod : ℝ)) (remaining v S) at hremain
  have hpos (q : ℕ) (hq : q ∈ v) : 0 < q :=
    (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hq)).pos
  have hvrough (q : ℕ) (hq : q ∈ v) : x ^ rho ≤ (q : ℝ) := by
    have hq' := List.mem_reverse.mp hq
    have hpf := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactorsList hq', Nat.dvd_of_mem_primeFactorsList hq', hsf.ne_zero⟩
    rw [Nat.primeFactors_mul (mul_ne_zero hBrough.1 hpp.ne_zero) hrough.1,
      Nat.primeFactors_mul hBrough.1 hpp.ne_zero, hpp.primeFactors, Finset.mem_union,
      Finset.mem_union, Finset.mem_singleton] at hpf
    rcases hpf with (hBq | rfl) | hrq
    · exact hBrough.2 q hBq
    · exact hw.trans hpz
    · exact hrough.2 q hrq
  have hrank : v.length ≤ actualRoughVectorRankBound rho := by
    by_cases hv : v = []
    · simp only [hv, List.length_nil, Nat.zero_le]
    exact actualRoughPrimeVector_length_le hx hrho hlam v hv hpos hvrough hfull
  have hupper := actualDwellSupport_upper_inflation hx htau id upper v hrank (fun q hq => (hsize q hq).2)
    (by simpa only [List.map_id] using hfull) hbudget
  have hpart : (selected v S ++ remaining v S).Perm v := by
    simpa only [selected, remaining, decide_not] using
      List.filter_append_perm (fun q => decide (S q)) v
  have hlen : (selected v S).length + (remaining v S).length ≤ actualRoughVectorRankBound rho := by
    rw [← List.length_append, hpart.length_eq]
    exact hrank
  have hs := selected_endpoint_quotient_support hx htau (selected v S) (remaining v S) upper
    (fun q hq => hpos q (hpart.mem_iff.mp (List.mem_append_left _ hq)))
    (fun q hq => (hsize q (hpart.mem_iff.mp (List.mem_append_left _ hq))).1)
    (fun q hq => (hsize q (hpart.mem_iff.mp hq)).2)
    hlen
    (by simpa only [hselect] using hremain) hbudget
  exact ⟨hrank, hupper, by simpa only [hselect] using hs.2⟩

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
