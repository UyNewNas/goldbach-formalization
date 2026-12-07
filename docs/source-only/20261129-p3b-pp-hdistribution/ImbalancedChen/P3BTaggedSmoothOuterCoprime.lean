import ImbalancedChen.P4AUpperTaggedBetaAttachment
import ImbalancedChen.P4BSmoothPrimeVariableProfile

/-! F045: the literal tagged support and the original rank-two smooth
outer weight have zero exact coprime correction. No change to the
physical coefficient or prime-product distribution estimate. -/
namespace ImbalancedChen.P3BWallPaidTerminal

noncomputable section
open scoped Classical BigOperators
open Part3 P4B

/-- The same tagged coefficient used by Full87 has only prime factors
below the physical cutoff, even when a modulus exceeds the Medium cap.
The original smooth outer support is strictly above that cutoff. -/
theorem tagged_smooth_outer_coprime_sum_eq_zero
    {b trim width w tau L : ℝ} {N : ℕ}
    (hb : 0 < b) (hN : 2 ≤ N) (hwidth : 0 < width)
    (hw : w ≤ (N : ℝ) ^ (19/96 : ℝ))
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - 19/96)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    let z := (N : ℝ) ^ (19/96 : ℝ)
    let Q := P4AUpperTaggedBetaAttachment.support N N w z
    let rho := P4AUpperTaggedBetaAttachment.rho keep tag N N w z tau L
    let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width
    (∑ q ∈ Q, rho q *
      (((∑ t ∈ labelledPrimeTuples 2 N,
          if Nat.Coprime (labelledProduct t) q then V t else 0) -
        (∑ t ∈ labelledPrimeTuples 2 N, V t)) /
          (Nat.totient q : ℝ))) = 0 := by
  classical
  intro z Q rho V
  have hroughProduct :
      (P2LowerFiniteCellRounding.roughProduct N N w z).primeFactors =
        (roughPrimeUniverse N N w z).toFinset := by
    have hprod : (∏ p ∈ (roughPrimeUniverse N N w z).toFinset, p) =
        (roughPrimeUniverse N N w z).prod := by
      simpa using List.prod_toFinset (fun p : ℕ => p)
        (roughPrimeUniverse_nodup N N w z)
    change (roughPrimeUniverse N N w z).prod.primeFactors = _
    rw [← hprod]
    exact Nat.primeFactors_prod (fun p hp =>
      mem_roughPrimeUniverse_prime (List.mem_toFinset.mp hp))
  have hcop : ∀ q ∈ Q, ∀ t ∈ labelledPrimeTuples 2 N,
      V t ≠ 0 → Nat.Coprime (labelledProduct t) q := by
    intro q hq t ht hV
    have hprofile : smoothPrimeVariableProfile b N
        (manuscriptHalfProductCutoff trim N) width (primeTuplePoint N t) ≠ 0 := by
      simpa only [V, ← smoothPhysicalPairOuterRamp_eq_primeVariableProfile] using hV
    have hslots := smoothPrimeVariableProfile_nonzero_above_rpow hb
      (by norm_num : (0 : ℝ) < 19/96) hN hwidth hgap
      (primeTuplePoint_mem_positivePrimeOrthant ht) hprofile
    obtain ⟨⟨a,d⟩,had,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ha,hd⟩ := Finset.mem_product.mp had
    unfold labelledProduct
    apply Nat.coprime_prod_left_iff.mpr
    intro i _
    let p := (t i).val
    have hp : Nat.Prime p := (Finset.mem_filter.mp ht).2 i
    have hz : z < (p : ℝ) := hslots i
    apply hp.coprime_iff_not_dvd.mpr
    intro hdiv
    rcases hp.dvd_mul.mp hdiv with hpa | hpd
    · have hpf : p ∈ a.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp,hpa,(actualSmallRosserSupport_squarefree N N w ha).ne_zero⟩
      have hsmall := (actualSmallRosserSupport_smallPrimeSupportedAt N N w ha).2 p hpf
      exact (not_lt_of_ge hz.le) (hsmall.trans_le hw)
    · have hdvd : d ∣ P2LowerFiniteCellRounding.roughProduct N N w z :=
        (Nat.mem_divisors.mp hd).1
      have hpf : p ∈ (P2LowerFiniteCellRounding.roughProduct N N w z).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp,hpd.trans hdvd,
          (P2LowerFiniteCellRounding.roughProduct_squarefree N N w z).ne_zero⟩
      rw [hroughProduct] at hpf
      exact (not_lt_of_ge hz.le) (mem_roughPrimeUniverse_upper (List.mem_toFinset.mp hpf))
  apply Finset.sum_eq_zero
  intro q hq
  have hmass : (∑ t ∈ labelledPrimeTuples 2 N,
      if Nat.Coprime (labelledProduct t) q then V t else 0) =
      ∑ t ∈ labelledPrimeTuples 2 N, V t := by
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hV : V t = 0
    · simp only [hV, ite_self]
    · rw [if_pos (hcop q hq t ht hV)]
  rw [hmass, sub_self, zero_div, mul_zero]

end
end ImbalancedChen.P3BWallPaidTerminal
