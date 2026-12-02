import Mathlib
import ImbalancedChen.Part3RoughAuxiliarySW

/-!
Focused declaration-subset overlay for the actual Phase-I upper terminal.
Original source: ImbalancedChen/Part3RoughSlotCharacterLift.lean
Original commit: f63b9a65f0367cf8cd999dab720a8f8ba22c5611
Original Git blob: 2451d36f89f3c3ce124b881bc36e4f1d755839cb
The retained declarations below are copied byte-for-byte with unchanged
fully qualified names, types and bodies. Omitted declarations of the full
parent module, including its analytic SW results, are not supplied or
claimed verified by this focused module. New mathematics: 0.
-/

namespace ImbalancedChen.Part3.RoughSlotCharacterLift20261026b
noncomputable section
open Classical Finset
open scoped BigOperators

def smallPrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor z+1)).filter Nat.Prime
def smallProduct (z : ℝ) : ℕ := ∏ p ∈ smallPrimes z, p

theorem smallPrimes_prime {z : ℝ} {p : ℕ} (hp : p ∈ smallPrimes z) : Nat.Prime p :=
  (Finset.mem_filter.mp hp).2

theorem mem_smallPrimes {z : ℝ} (hz : 0 ≤ z) {p : ℕ} :
    p ∈ smallPrimes z ↔ Nat.Prime p ∧ (p : ℝ) ≤ z := by
  simp only [smallPrimes,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff hz]
  tauto

theorem smallProduct_ne_zero (z : ℝ) : smallProduct z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (smallPrimes_prime hp).ne_zero

theorem smallProduct_primeFactors (z : ℝ) :
    (smallProduct z).primeFactors = smallPrimes z :=
  Nat.primeFactors_prod (fun p hp => smallPrimes_prime hp)

/-- The strict actual rough inequality is equivalent to coprimality with
the finite product including a prime exactly at the cutoff. -/
theorem rough_predicate_iff_coprime {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    (∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ)) ↔ n.Coprime (smallProduct z) := by
  rw [smallProduct,Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    have hprime := smallPrimes_prime hp
    apply Nat.Coprime.symm
    apply hprime.coprime_iff_not_dvd.mpr
    intro hpn
    exact (not_lt_of_ge ((mem_smallPrimes hz).mp hp).2) (h p hprime hpn)
  · intro h p hp hpn
    by_contra hnot
    have hmem : p ∈ smallPrimes z := (mem_smallPrimes hz).mpr ⟨hp,le_of_not_gt hnot⟩
    exact (hp.coprime_iff_not_dvd.mp (h p hmem).symm) hpn

theorem roughOneSlot_eq_coprime_indicator {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    roughOneSlot z n = if n.Coprime (smallProduct z) then (1 : ℂ) else 0 := by
  simp only [roughOneSlot,rough_predicate_iff_coprime hz]

end
end ImbalancedChen.Part3.RoughSlotCharacterLift20261026b
