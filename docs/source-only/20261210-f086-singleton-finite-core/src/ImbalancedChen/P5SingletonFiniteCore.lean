import ImbalancedChen.Part3DistributionTargets
import ImbalancedChen.CurrentChenInitialRosser
import ImbalancedChen.CurrentChenMeanLedger

/-! F086 S1 isolated compile candidate: exact declaration bodies extracted
from SingletonPrimeProductTransportP5.lean (blob cb138f511293799da1532aa749926a1a5a5fa11a).
No new mathematical declarations. Do not co-import the original module until
these existing declarations have been moved to one canonical provider. -/
namespace ImbalancedChen.P5S1SingletonPP

noncomputable section

open Filter
open scoped BigOperators
open Part3

/-- A rank-one source weight is fixed before any modulus is summed. -/
def singletonWeight (P : ℕ) (omega : ℕ → ℝ)
    (t : Fin 1 → Fin (P + 1)) : ℝ := omega (t 0).val

theorem labelledProduct_singleton (P : ℕ) (t : Fin 1 → Fin (P + 1)) :
    labelledProduct t = (t 0).val := by
  simp only [labelledProduct, Fin.prod_univ_one]

/-- Exact singleton label transport, including the inclusive prime cap. -/
theorem sum_labelledSingleton (P : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ labelledPrimeTuples 1 P, f (t 0).val) =
      ∑ p ∈ chenPrimePrefix P, f p := by
  classical
  refine Finset.sum_bij (fun t _ => (t 0).val) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_chenPrimePrefix.mpr
      ⟨Nat.le_of_lt_succ (t 0).isLt, (Finset.mem_filter.mp ht).2 0⟩
  · intro t _ht s _hs heq
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact Fin.ext heq
  · intro p hp
    obtain ⟨hpP, hprime⟩ := mem_chenPrimePrefix.mp hp
    let t : Fin 1 → Fin (P + 1) := fun _ => ⟨p, Nat.lt_succ_of_le hpP⟩
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    intro i
    exact hprime
  · intro t _ht
    rfl

/-- The literal PP mean is the exact primitive-coprime mean, with all
signs inside the one final signed sum. No total-mass substitution occurs. -/
theorem primeProductSignedError_singleton_eq
    (P N : ℕ) (Q : Finset ℕ) (rho omega : ℕ → ℝ) :
    primeProductSignedError 1 P N Q rho (singletonWeight P omega) =
      ∑ q ∈ Q, rho q * finitePrimitiveDiscrepancy (chenPrimePrefix P) omega N q := by
  classical
  unfold primeProductSignedError
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg (fun x : ℝ => rho q * x)
  simp only [singletonWeight, labelledProduct_singleton]
  rw [sum_labelledSingleton P (fun p => omega p *
    ((if Nat.ModEq q p N then 1 else 0) -
      (if p.Coprime q then 1 else 0) / (q.totient : ℝ))), finitePrimitiveDiscrepancy_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

/-- The PP target's unit singleton is centred at the actual coprime prime
mass. Replacing it by the total prime count costs the modulus-prime term. -/
theorem primeProductSignedError_singleton_unit_eq_AP
    (N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ) :
    primeProductSignedError 1 N N Q rho (singletonWeight N (fun _ => 1)) =
      (∑ q ∈ Q, rho q * (chenPrimeAPCount N N q -
        ((chenPrimePrefix N).card : ℝ) / (Nat.totient q : ℝ))) +
      ∑ q ∈ Q, rho q * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ)) := by
  classical
  rw [primeProductSignedError_singleton_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have hAP : finiteCongruenceMass (chenPrimePrefix N) (fun _ => 1) N q =
      chenPrimeAPCount N N q := by
    simp [finiteCongruenceMass, chenPrimeAPCount]
  rw [finitePrimitiveDiscrepancy, hAP, chenPrimePrefix_coprime_mass]
  ring

/-- Full original-prime AP mass in terms of the exact PP target, with
centre and modulus prime corrections separately visible and signed. -/
theorem original_signed_AP_mass_eq_PP
    (N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ) :
    (∑ q ∈ Q, rho q * (chenPrimeAPCount N N q - chenCentrePrimeAPCount N N q)) =
      ((chenPrimePrefix N).card : ℝ) * physicalDensitySum Q rho +
        primeProductSignedError 1 N N Q rho (singletonWeight N (fun _ => 1)) -
        (∑ q ∈ Q, rho q * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ))) -
        ∑ q ∈ Q, rho q * chenCentrePrimeAPCount N N q := by
  rw [primeProductSignedError_singleton_unit_eq_AP]
  simp only [physicalDensitySum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

end
end ImbalancedChen.P5S1SingletonPP
