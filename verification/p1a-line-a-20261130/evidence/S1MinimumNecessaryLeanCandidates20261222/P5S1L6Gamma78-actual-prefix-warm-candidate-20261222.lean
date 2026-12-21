import ImbalancedChen.P5S1ActualMarkedCutoff
import ImbalancedChen.P5S1WuMarkedCarrier
import MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherCarriers

/-!
Actual retained-L6 W2 Gamma7/Gamma8 two-prime atom. The literal Wu
words [0,0] and [0,1] use the SAME two-slot prefix carrier below.
The original mask B*N remains visible; no equality with the Chen
primitive carrier is asserted before paying the centre-prime exceptions.
This file is a candidate, with no analytic or numerical assumptions.
-/

namespace ImbalancedChen.P5S1L6Gamma78

noncomputable section
open scoped Classical
open Wu2008DoubleSieve
open P5S1ActualMarkedCutoff

private theorem new_factor_ge {q1 q2 r : ℕ}
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (h12 : q1 ≤ q2)
    (hr : Nat.Prime r) (h : r ∣ q1 * q2) : (q1 : ℝ) ≤ (r : ℝ) := by
  rcases hr.dvd_mul.mp h with h | h
  · rcases (Nat.dvd_prime hq1).mp h with h | h
    · exact (hr.ne_one h).elim
    · subst r
      exact le_rfl
  · rcases (Nat.dvd_prime hq2).mp h with h | h
    · exact (hr.ne_one h).elim
    · subst r
      exact_mod_cast h12

/-- Exact ordinary two-prime W2 source at the moving minimum q1.
A proper tightening of the strip does not alter B, the pair, or its mask.
The RHS centre exceptions have the original Wu, not the Chen, carrier. -/
theorem gamma78_atom_card_plus_strip (N B q1 q2 : ℕ) (z : ℝ)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (h12 : q1 ≤ q2)
    (hOld : ∀ r : ℕ, Nat.Prime r → r ∣ B → (q1 : ℝ) ≤ (r : ℝ))
    (hz : z ≤ (q1 : ℝ)) :
    (secondFunctionalMotherPrefixCarrier N B [q1, q2]).card +
      (leastPrimeStrip N (B * (q1 * q2)) z (q1 : ℝ)).card =
      (chenSiftedQuotientPrimeSource N (B * (q1 * q2)) z).card +
        ((secondFunctionalMotherPrefixCarrier N B [q1, q2]).filter
          (fun p => ¬ Nat.Coprime p N)).card := by
  have hPrefix :
      secondFunctionalMotherPrefixCarrier N B [q1, q2] =
        sourceSieveCarrier N (B * (q1 * q2)) (B * N) (q1 : ℝ) := by
    simp [secondFunctionalMotherPrefixCarrier, fourthRowMotherPrefixCarrier]
  have hMask : (B * (q1 * q2)) * N = (B * N) * (q1 * q2) := by ac_rfl
  have hSifted (n : ℕ) :
      Sifted (B * N) n (q1 : ℝ) ↔ Sifted ((B * (q1 * q2)) * N) n (q1 : ℝ) := by
    rw [hMask]
    constructor
    · intro h r hr hcop hrz hrd
      exact h r hr (hcop.of_dvd_right (dvd_mul_right (B * N) (q1 * q2))) hrz hrd
    · intro h r hr hcop hrz hrd
      have hcop' : r.Coprime ((B * N) * (q1 * q2)) :=
        hr.coprime_iff_not_dvd.mpr fun hd =>
          (hr.dvd_mul.mp hd).elim (hr.coprime_iff_not_dvd.mp hcop)
            (fun hq => (not_lt_of_ge (new_factor_ge hq1 hq2 h12 hr hq)) hrz)
      exact h r hr hcop' hrz hrd
  have hCarrier :
      sourceSieveCarrier N (B * (q1 * q2)) (B * N) (q1 : ℝ) =
        sourceSieveCarrier N (B * (q1 * q2)) ((B * (q1 * q2)) * N) (q1 : ℝ) := by
    ext p
    simp only [sourceSieveCarrier, Finset.mem_filter, hSifted]
  have hShield (r : ℕ) (hr : Nat.Prime r) (hd : r ∣ B * (q1 * q2)) :
      (q1 : ℝ) ≤ (r : ℝ) :=
    (hr.dvd_mul.mp hd).elim (hOld r hr) (new_factor_ge hq1 hq2 h12 hr)
  have hCard := P5S1WuMarkedCarrier.sourceSieveCarrier_card_eq_quotient_add_exceptions
    N (B * (q1 * q2)) (q1 : ℝ) hShield
  have hStrip := card_sifted_eq_add_strip (N := N) (b := B * (q1 * q2)) hz
  rw [hPrefix, hCarrier]
  omega

end
end ImbalancedChen.P5S1L6Gamma78
