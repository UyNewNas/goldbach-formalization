import ImbalancedChen.P3BActualFarBetaMode

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators

/-- Center each divisor-level progression by the original primitive mean,
while retaining the physical-level unit mask. -/
def centeredDivisorKernel (N x e : ℕ) : ℂ :=
  (if Nat.ModEq e x N then (e.totient : ℂ) else 0) - 1

private theorem moebius_complement_sum_zero (f : ℕ) (hf : 1 < f) :
    (∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ)) = 0 := by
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
  simpa [a,show f ≠ 1 by omega] using h

theorem primitiveProductKernel_eq_centered (N x q f : ℕ)
    (hN : N.Coprime q) (hx : x.Coprime q) (hf : 1 < f) (hfq : f ∣ q) :
    primitiveProductKernel N x f =
      ∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) *
        centeredDivisorKernel N x e := by
  rw [primitiveProductKernel_eq_moebius N x q f hN hx (by omega) hfq]
  unfold centeredDivisorKernel
  simp_rw [mul_sub,mul_one]
  rw [sum_sub_distrib,moebius_complement_sum_zero f hf,sub_zero]

/-- Signed, mean-centered return of the actual high-conductor kernel.
Neither the high cutoff nor the physical coprimality mask is relaxed. -/
theorem highProductKernel_eq_centered (R N q x : ℕ)
    (hR : 1 ≤ R) (hq : 0 < q) :
    highProductKernel R N q x =
      if N.Coprime q ∧ x.Coprime q then
        (∑ f ∈ q.divisors with R < f,
          ∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) *
            centeredDivisorKernel N x e) / (q.totient : ℂ)
      else 0 := by
  by_cases hN : N.Coprime q
  · by_cases hx : x.Coprime q
    · rw [if_pos ⟨hN,hx⟩,highProductKernel_eq_primitive_sum R N q x hR hq hN hx]
      congr 1
      apply sum_congr rfl
      intro f hf
      exact primitiveProductKernel_eq_centered N x q f hN hx
        (lt_of_le_of_lt hR (mem_filter.mp hf).2) (Nat.dvd_of_mem_divisors (mem_filter.mp hf).1)
    · rw [if_neg (fun h => hx h.2)]
      unfold highProductKernel
      have hunit : ¬ IsUnit (x : ZMod q) := fun hu =>
        hx ((ZMod.isUnit_iff_coprime x q).mp hu)
      simp only [MulChar.map_nonunit _ hunit,star_zero,mul_zero,sum_const_zero,zero_div]
  · rw [if_neg (fun h => hN h.1)]
    unfold highProductKernel
    have hunit : ¬ IsUnit (N : ZMod q) := fun hu =>
      hN ((ZMod.isUnit_iff_coprime N q).mp hu)
    simp only [MulChar.map_nonunit _ hunit,zero_mul,sum_const_zero,zero_div]

theorem centeredDivisorKernel_one (N x : ℕ) : centeredDivisorKernel N x 1 = 0 := by
  simp [centeredDivisorKernel,Nat.ModEq,Nat.mod_one]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
