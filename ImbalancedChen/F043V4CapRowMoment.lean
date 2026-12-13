import ImbalancedChen.Part3ProperPowerResidualPayment

/-! F043.9.rev1: quadratic envelope of the same physical rho row.
Use complex norm as in the historical signed-modulus supplier; the
real original coefficient is embedded without changing its identity. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

def capPhysicalRow (N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℂ) (b : ℕ) : ℂ :=
  ∑ q ∈ Q, rho q * ((if Nat.ModEq q b N then (1 : ℂ) else 0) -
    (if Nat.Coprime b q then (1 : ℂ) else 0) / (q.totient : ℂ))

theorem capPhysicalRow_sq_le (N J : ℕ) (Q : Finset ℕ) (rho : ℕ → ℂ)
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ q ∈ Q, ‖rho q‖ ≤ Cρ * (q.divisors.card : ℝ)^J)
    (b : ℕ) (hb : b ≠ N) :
    ‖capPhysicalRow N Q rho b‖^2 ≤
      2 * Cρ^2 * ((Nat.dist b N).divisors.card : ℝ)^(2*(J+1)) +
        2 * (SignedModulusPayment.meanMass Q rho)^2 := by
  let u : ℝ := Cρ * ((Nat.dist b N).divisors.card : ℝ)^(J+1)
  let v : ℝ := SignedModulusPayment.meanMass Q rho
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := SignedModulusPayment.meanMass_nonneg Q rho
  have hrow : ‖capPhysicalRow N Q rho b‖ ≤ u + v := by
    have h := SignedModulusPayment.signedRow_norm_le Q rho J hCρ hρ b N
    rw [if_neg hb] at h
    exact h.trans (add_le_add_right (SignedModulusPayment.coprimeMeanMass_le Q rho b) _)
  calc
    _ ≤ (u + v)^2 := pow_le_pow_left₀ (norm_nonneg _) hrow 2
    _ ≤ 2*u^2+2*v^2 := by nlinarith [sq_nonneg (u-v)]
    _ = _ := by
      dsimp [u,v]
      rw [show 2*(J+1) = (J+1)*2 by omega, pow_mul, mul_pow]
      ring

theorem capPhysicalRow_diagonal_le (N J : ℕ) (Q : Finset ℕ) (rho : ℕ → ℂ)
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ q ∈ Q, ‖rho q‖ ≤ Cρ * (q.divisors.card : ℝ)^J) :
    ‖capPhysicalRow N Q rho N‖ ≤
      SignedModulusPayment.modulusMass Q rho +
        SignedModulusPayment.meanMass Q rho := by
  have h := SignedModulusPayment.signedRow_norm_le Q rho J hCρ hρ N N
  rw [if_pos rfl] at h
  exact h.trans (add_le_add_right (SignedModulusPayment.coprimeMeanMass_le Q rho N) _)

/-- Uniform finite product bank quadratic estimate; the zero difference is
excluded by hB. No maximum of divisor values enters this bound. -/
theorem capPhysicalRow_weightedMoment_le (B : Finset ℕ) (N J k : ℕ)
    (Q : Finset ℕ) (rho : ℕ → ℂ) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ q ∈ Q, ‖rho q‖ ≤ Cρ * (q.divisors.card : ℝ)^J)
    (hB : ∀ b ∈ B, b ≠ N) :
    (∑ b ∈ B, (b.divisors.card : ℝ)^k * ‖capPhysicalRow N Q rho b‖^2) ≤
      2*Cρ^2 * (∑ b ∈ B, (b.divisors.card : ℝ)^k *
        ((Nat.dist b N).divisors.card : ℝ)^(2*(J+1))) +
      2*(SignedModulusPayment.meanMass Q rho)^2 *
        (∑ b ∈ B, (b.divisors.card : ℝ)^k) := by
  calc
    _ ≤ ∑ b ∈ B, (b.divisors.card : ℝ)^k *
        (2*Cρ^2*((Nat.dist b N).divisors.card : ℝ)^(2*(J+1)) +
         2*(SignedModulusPayment.meanMass Q rho)^2) :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
        (capPhysicalRow_sq_le N J Q rho hCρ hρ b (hB b hb)) (by positivity)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro b _ <;> ring

#print axioms capPhysicalRow_sq_le
#print axioms capPhysicalRow_diagonal_le
#print axioms capPhysicalRow_weightedMoment_le
end
end ImbalancedChen.Part3.F043V4
