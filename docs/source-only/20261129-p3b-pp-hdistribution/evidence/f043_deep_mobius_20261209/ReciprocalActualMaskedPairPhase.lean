import ReciprocalActualPairPhase
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion

namespace ImbalancedChen.Part3
noncomputable section
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The actual pair phase in the modulus second moment, including the
physical double coprimality mask. Outside the mask both sides are zero. -/
theorem reciprocal_actual_pair_masked_phase
    (q d n n' N : ℕ) [NeZero q] (k : ℤ)
    (hd : 0 < d) (hn : 0 < n) (hn' : 0 < n') :
    let g := n.gcd n'
    let a := n/g
    let b := n'/g
    let L := (d*n).lcm (d*n')
    let C := (N : ℤ)*k*((b : ℤ)-(a : ℤ))
    (if (d*n).Coprime q ∧ (d*n').Coprime q then
      ZMod.stdAddChar ((((N : ℤ)*k : ℤ) : ZMod q) *
        (((d*n : ℕ) : ZMod q)⁻¹ - ((d*n' : ℕ) : ZMod q)⁻¹))
      else 0) =
      Complex.exp (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ))) *
      @reciprocalPhase L ⟨Nat.lcm_ne_zero (Nat.mul_ne_zero hd.ne' hn.ne')
        (Nat.mul_ne_zero hd.ne' hn'.ne')⟩ (-C) (q : ZMod L) := by
  let g := n.gcd n'
  let a := n/g
  let b := n'/g
  let L := (d*n).lcm (d*n')
  let C := (N : ℤ)*k*((b : ℤ)-(a : ℤ))
  have : NeZero L := ⟨Nat.lcm_ne_zero (Nat.mul_ne_zero hd.ne' hn.ne')
    (Nat.mul_ne_zero hd.ne' hn'.ne')⟩
  change (if (d*n).Coprime q ∧ (d*n').Coprime q then
      ZMod.stdAddChar ((((N : ℤ)*k : ℤ) : ZMod q) *
        (((d*n : ℕ) : ZMod q)⁻¹ - ((d*n' : ℕ) : ZMod q)⁻¹))
      else 0) =
      Complex.exp (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ))) *
        reciprocalPhase L (-C) (q : ZMod L)
  have hmask : IsUnit (q : ZMod L) ↔ (d*n).Coprime q ∧ (d*n').Coprime q := by
    rw [ZMod.isUnit_iff_coprime]
    constructor
    · intro h
      exact ⟨(h.coprime_dvd_right (Nat.dvd_lcm_left (d*n) (d*n'))).symm,
        (h.coprime_dvd_right (Nat.dvd_lcm_right (d*n) (d*n'))).symm⟩
    · rintro ⟨hB,hB'⟩
      exact (hB.symm.mul_right hB'.symm).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  by_cases h : (d*n).Coprime q ∧ (d*n').Coprime q
  · rw [if_pos h, reciprocalPhase, if_pos (hmask.mpr h)]
    calc
      _ = ZMod.stdAddChar (((-C : ℤ) : ZMod L) * (q : ZMod L)⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ))) :=
        reciprocal_actual_pair_phase q d n n' N k hd hn hn' h.1 h.2
      _ = _ := mul_comm _ _
  · rw [if_neg h, reciprocalPhase, if_neg (fun hu => h (hmask.mp hu)), mul_zero]

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_actual_pair_masked_phase
