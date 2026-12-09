import ImbalancedChen.P3BActualFarLowBetaCongruences

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators

/-- The same far-low mass on the original physical unit mask, independent of e. -/
def lowBetaFarUnitMass (N q W : ℕ) (d : MediumAtom) (T : ℝ) : ℂ :=
  ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
    if (n*m).Coprime q then d.alpha n * lowBeta d T m else 0

def lowBetaFarCentered (N q e W : ℕ) (d : MediumAtom) (T : ℝ) : ℂ :=
  lowBetaFarCongruence N q e W d T - lowBetaFarUnitMass N q W d T / (e.totient : ℂ)

/-- The divisor mean cancels for each nontrivial conductor. -/
theorem lowBetaFar_centered_divisor_sum (N q f W : ℕ) (d : MediumAtom) (T : ℝ)
    (hf : 1 < f) :
    (∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) *
      (e.totient : ℂ) * lowBetaFarCongruence N q e W d T) =
    ∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) *
      (e.totient : ℂ) * lowBetaFarCentered N q e W d T := by
  let a : ℕ → ℂ := fun n => if n = 1 then 1 else 0
  let b : ℕ → ℂ := fun _ => 1
  have hab : ∀ n : ℕ, 0 < n → ∑ e ∈ n.divisors, a e = b n := by
    intro n hn
    simp only [a,b]
    rw [Finset.sum_ite_eq']
    simp [Nat.mem_divisors,hn.ne']
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := a) (g := b)).mp hab f (by omega)
  have h' : (∑ p ∈ f.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) * b p.2) =
      ∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) := by
    simpa only [b,mul_one] using
      (Nat.sum_divisorsAntidiagonal' (n := f)
        (fun a _ => (ArithmeticFunction.moebius a : ℂ) * (1:ℂ)))
  rw [h'] at h
  have hm : (∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ)) = 0 := by
    simpa [a,show f ≠ 1 by omega] using h
  have hterm : ∀ e ∈ f.divisors,
      (ArithmeticFunction.moebius (f/e) : ℂ) * (e.totient : ℂ) * lowBetaFarCentered N q e W d T =
      (ArithmeticFunction.moebius (f/e) : ℂ) * (e.totient : ℂ) * lowBetaFarCongruence N q e W d T -
        (ArithmeticFunction.moebius (f/e) : ℂ) * lowBetaFarUnitMass N q W d T := by
    intro e he
    have hp : 0 < e := Nat.pos_of_mem_divisors he
    have ht : (e.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp).ne'
    unfold lowBetaFarCentered
    field_simp
  rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_mul, hm, zero_mul, sub_zero]

/-- Exact center of the existing high-conductor far-low sum. -/
theorem lowBetaFar_sum_eq_centered (R N q W : ℕ) (d : MediumAtom) (T : ℝ)
    (hR : 1 ≤ R) (hq : 0 < q) :
    (∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
      d.alpha n * lowBeta d T m * highProductKernel R N q (n*m)) =
      if N.Coprime q then
        (∑ f ∈ q.divisors with R < f,
          ∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) *
            (e.totient : ℂ) * lowBetaFarCentered N q e W d T) / (q.totient : ℂ)
      else 0 := by
  rw [lowBetaFar_sum_eq_congruences R N q W d T hR hq]
  split_ifs
  · congr 1
    apply sum_congr rfl
    intro f hf
    exact lowBetaFar_centered_divisor_sum N q f W d T (lt_of_le_of_lt hR (mem_filter.mp hf).2)
  · rfl

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
