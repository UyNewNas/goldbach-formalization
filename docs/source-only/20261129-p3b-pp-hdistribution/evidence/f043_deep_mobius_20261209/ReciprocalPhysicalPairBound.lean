import WeightedReciprocalPrefixCandidate
import ReciprocalActualMaskedPairPhase

namespace ImbalancedChen.Part3
noncomputable section
open Finset
open scoped BigOperators
open ImbalancedChen.P3BSharpTwoLongMellin
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- Literal pair summand of the physical modulus second moment.
The zero-modulus extension is unused on Ioc l u. -/
def reciprocalPhysicalPair (q d n n' N : ℕ) (k : ℤ) : ℂ :=
  if hq : q ≠ 0 then
    letI : NeZero q := ⟨hq⟩
    if (d*n).Coprime q ∧ (d*n').Coprime q then
      ZMod.stdAddChar ((((N : ℤ)*k : ℤ) : ZMod q) *
        (((d*n : ℕ) : ZMod q)⁻¹ - ((d*n' : ℕ) : ZMod q)⁻¹))
    else 0
  else 0

/-- Actual off-diagonal pair, before summing over the two long variables.
No independent modulus, numerator, or coprimality mask is supplied. -/
theorem norm_reciprocalPhysicalPair_Ioc_le
    (d n n' N l u : ℕ) (k : ℤ)
    (hd : 0 < d) (hn : 0 < n) (hn' : 0 < n')
    (hne : n ≠ n') (hlu : l < u) :
    let g := n.gcd n'
    let a := n/g
    let b := n'/g
    let L := (d*n).lcm (d*n')
    let C := (N : ℤ)*k*((b : ℤ)-(a : ℤ))
    ‖∑ q ∈ Ioc l u, reciprocalPhysicalPair q d n n' N k‖ ≤
      (1 + (2*Real.pi * |(C : ℝ)| / (L : ℝ))/(l+1 : ℕ)) *
        (2 * (L.divisors.card : ℝ)^2 * Real.sqrt L * (1 + Real.log L) +
          (((u-l : ℕ) : ℝ)/L) * (L.gcd C.natAbs : ℝ)) := by
  let g := n.gcd n'
  let a := n/g
  let b := n'/g
  let L := (d*n).lcm (d*n')
  let C := (N : ℤ)*k*((b : ℤ)-(a : ℤ))
  have hL0 : L ≠ 0 := Nat.lcm_ne_zero (Nat.mul_ne_zero hd.ne' hn.ne')
    (Nat.mul_ne_zero hd.ne' hn'.ne')
  haveI : NeZero L := ⟨hL0⟩
  have hL : 2 ≤ L := by
    have hp : 0 < L := Nat.pos_of_ne_zero hL0
    have h1 : d*n ≤ L := Nat.le_of_dvd hp (Nat.dvd_lcm_left _ _)
    have h2 : d*n' ≤ L := Nat.le_of_dvd hp (Nat.dvd_lcm_right _ _)
    have h3 : n ≤ d*n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ d by omega)
    have h4 : n' ≤ d*n' := by
      simpa using Nat.mul_le_mul_right n' (show 1 ≤ d by omega)
    omega
  have heq : (∑ q ∈ Ioc l u, reciprocalPhysicalPair q d n n' N k) =
      ∑ q ∈ Ioc l u,
        Complex.exp (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ))) *
          reciprocalPhase L (-C) (q : ZMod L) := by
    apply sum_congr rfl
    intro q hq
    have hq0 : q ≠ 0 := by have := (mem_Ioc.mp hq).1; omega
    letI : NeZero q := ⟨hq0⟩
    simp only [reciprocalPhysicalPair, dif_pos hq0]
    exact reciprocal_actual_pair_masked_phase q d n n' N k hd hn hn'
  change ‖∑ q ∈ Ioc l u, reciprocalPhysicalPair q d n n' N k‖ ≤ _
  rw [heq]
  exact norm_weighted_reciprocal_Ioc_le L l u hL C hlu
end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.norm_reciprocalPhysicalPair_Ioc_le
