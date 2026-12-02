import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.Divisors

/-!
# The actual F041 smooth/coprime packet partition: arithmetic supplier

The manuscript's packet decomposition requires unique `u = ν * n`, with
`ν | A^∞` and `n.Coprime A`. This module supplies only that arithmetic step.
The actual beta-coefficient mass identity is its consumer; no spectral estimate
or replacement coefficient is introduced here.
-/

namespace ImbalancedChen.Part3.M001

/-- Every positive absolute first beta coordinate belongs to exactly one packet
whose divisor is supported on the prime factors of the actual nonzero residue.
By `Nat.exists_dvd_pow_iff`, the prime support condition is exactly `ν | A^∞`.
-/
theorem f041_existsUnique_smooth_coprime_divisor
    (A u : ℕ) (hA : A ≠ 0) (hu : u ≠ 0) :
    ∃! ν, ν ∣ u ∧ ν.primeFactors ⊆ A.primeFactors ∧
      Nat.Coprime (u / ν) A := by
  classical
  let S := u.divisors.filter (fun ν => ν.primeFactors ⊆ A.primeFactors)
  have hS : S.Nonempty := by
    refine ⟨1, ?_⟩
    simp [S, hu]
  let ν := S.max' hS
  have hνmem : ν ∈ S := Finset.max'_mem S hS
  have hνdiv : ν ∣ u := (Nat.mem_divisors.mp (Finset.mem_filter.mp hνmem).1).1
  have hνsmooth : ν.primeFactors ⊆ A.primeFactors :=
    (Finset.mem_filter.mp hνmem).2
  have hνpos : 0 < ν := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hνmem).1
  have hνne : ν ≠ 0 := Nat.ne_of_gt hνpos
  have hνcop : Nat.Coprime (u / ν) A := by
    by_contra hnot
    obtain ⟨p, hp, hpn, hpA⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hmuldiv : ν * p ∣ u := by
      obtain ⟨k, hk⟩ := hpn
      refine ⟨k, ?_⟩
      calc
        u = ν * (u / ν) := (Nat.mul_div_cancel' hνdiv).symm
        _ = ν * (p * k) := by rw [hk]
        _ = (ν * p) * k := (Nat.mul_assoc ν p k).symm
    have hmulsmooth : (ν * p).primeFactors ⊆ A.primeFactors := by
      intro q hq
      have hqprime := Nat.prime_of_mem_primeFactors hq
      rcases hqprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hqν | hqp
      · exact hνsmooth (hqprime.mem_primeFactors hqν hνne)
      · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp
        subst q
        exact hp.mem_primeFactors hpA hA
    have hmulmem : ν * p ∈ S :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmuldiv, hu⟩, hmulsmooth⟩
    have hmax : ν * p ≤ ν := Finset.le_max' S (ν * p) hmulmem
    have hlt : ν < ν * p := by
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hνpos
    exact (Nat.not_lt_of_ge hmax) hlt
  refine ⟨ν, ⟨hνdiv, hνsmooth, hνcop⟩, ?_⟩
  intro μ hμ
  have hμne : μ ≠ 0 := by
    intro hzero
    exact hu (by simpa [hzero] using hμ.1)
  have hνpow : ν ∣ A ^ ν := (Nat.dvd_pow_self_iff hνne hA).mpr hνsmooth
  have hμpow : μ ∣ A ^ μ := (Nat.dvd_pow_self_iff hμne hA).mpr hμ.2.1
  have hνcross : Nat.Coprime ν (u / μ) :=
    Nat.Coprime.of_dvd_left hνpow (hμ.2.2.symm.pow_left ν)
  have hμcross : Nat.Coprime μ (u / ν) :=
    Nat.Coprime.of_dvd_left hμpow (hνcop.symm.pow_left μ)
  apply Nat.dvd_antisymm
  · apply hμcross.dvd_mul_right.mp
    simpa only [Nat.mul_div_cancel' hνdiv] using hμ.1
  · apply hνcross.dvd_mul_right.mp
    simpa only [Nat.mul_div_cancel' hμ.1] using hνdiv

end ImbalancedChen.Part3.M001
