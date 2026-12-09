import ImbalancedChen.P3BActualFarLowBetaModeLiteral

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators

/-- Original high-conductor kernel, with both physical-level unit masks
and the Möbius signs retained before any norm. -/
theorem highProductKernel_eq_masked_moebius (R N q x : ℕ)
    (hR : 1 ≤ R) (hq : 0 < q) :
    highProductKernel R N q x =
      if N.Coprime q ∧ x.Coprime q then
        (∑ f ∈ q.divisors with R < f,
          ∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) *
            (if Nat.ModEq e x N then (e.totient:ℂ) else 0)) / (q.totient:ℂ)
      else 0 := by
  by_cases hn : N.Coprime q
  · by_cases hx : x.Coprime q
    · rw [if_pos ⟨hn,hx⟩, highProductKernel_eq_primitive_sum R N q x hR hq hn hx]
      congr 1
      apply sum_congr rfl
      intro f hf
      have hd := (mem_filter.mp hf).1
      exact primitiveProductKernel_eq_moebius N x q f hn hx
        (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd)
    · rw [if_neg (fun h => hx h.2)]
      unfold highProductKernel
      have hunit : ¬ IsUnit (x : ZMod q) := fun hu =>
        hx ((ZMod.isUnit_iff_coprime x q).mp hu)
      simp only [MulChar.map_nonunit _ hunit, star_zero, mul_zero, sum_const_zero, zero_div]
  · rw [if_neg (fun h => hn h.1)]
    unfold highProductKernel
    have hunit : ¬ IsUnit (N : ZMod q) := fun hu =>
      hn ((ZMod.isUnit_iff_coprime N q).mp hu)
    simp only [MulChar.map_nonunit _ hunit, zero_mul, sum_const_zero, zero_div]

/-- The exact far-low convolution in a residue class of a divisor of
the conductor, including the physical-level coprimality mask. -/
def lowBetaFarCongruence (N q e W : ℕ) (d : MediumAtom) (T : ℝ) : ℂ :=
  ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
    if (n*m).Coprime q ∧ Nat.ModEq e (n*m) N then
      d.alpha n * lowBeta d T m else 0

/-- Reorder the literal signed double sum by conductor and congruence
divisor. This is an identity, not a new cancellation estimate. -/
theorem lowBetaFar_sum_eq_congruences (R N q W : ℕ) (d : MediumAtom) (T : ℝ)
    (hR : 1 ≤ R) (hq : 0 < q) :
    (∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
      d.alpha n * lowBeta d T m * highProductKernel R N q (n*m)) =
      if N.Coprime q then
        (∑ f ∈ q.divisors with R < f,
          ∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) *
            (e.totient:ℂ) * lowBetaFarCongruence N q e W d T) / (q.totient:ℂ)
      else 0 := by
  by_cases hn : N.Coprime q
  · rw [if_pos hn]
    let F := q.divisors.filter (fun f => R < f)
    let C (n m f e : ℕ) : ℂ :=
      (ArithmeticFunction.moebius (f/e):ℂ) * (e.totient:ℂ) *
        (if (n*m).Coprime q ∧ Nat.ModEq e (n*m) N then d.alpha n * lowBeta d T m else 0)
    calc
      _ = ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
          (∑ f ∈ F, ∑ e ∈ f.divisors, C n m f e)/(q.totient:ℂ) := by
        apply sum_congr rfl
        intro n _
        apply sum_congr rfl
        intro m _
        rw [highProductKernel_eq_masked_moebius R N q (n*m) hR hq]
        by_cases hx : (n*m).Coprime q
        · rw [if_pos ⟨hn,hx⟩, ←mul_div_assoc]
          congr 1
          simp only [mul_sum]
          apply sum_congr rfl
          intro f _
          apply sum_congr rfl
          intro e _
          dsimp only [C]
          by_cases he : Nat.ModEq e (n*m) N
          · rw [if_pos he,if_pos ⟨hx,he⟩]
            ring
          · rw [if_neg he,if_neg (fun h => he h.2)]
            simp
        · rw [if_neg (fun h => hx h.2)]
          simp [C,hx]
      _ = (∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
          ∑ f ∈ F, ∑ e ∈ f.divisors, C n m f e)/(q.totient:ℂ) := by simp only [sum_div]
      _ = _ := by
        congr 1
        change (∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
            ∑ f ∈ F, ∑ e ∈ f.divisors, C n m f e) =
          ∑ f ∈ F, ∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) *
            (e.totient : ℂ) * lowBetaFarCongruence N q e W d T
        simp only [sum_filter]
        calc
          _ = ∑ n ∈ d.alphaCarrier, ∑ f ∈ F, ∑ e ∈ f.divisors,
              ∑ m ∈ d.betaCarrier, if W < Nat.dist (n*m) N then C n m f e else 0 := by
            apply sum_congr rfl
            intro n _
            calc
              _ = ∑ m ∈ d.betaCarrier, ∑ f ∈ F, ∑ e ∈ f.divisors,
                  if W < Nat.dist (n*m) N then C n m f e else 0 := by
                apply sum_congr rfl
                intro m _
                split_ifs <;> simp
              _ = _ := by
                rw [sum_comm]
                apply sum_congr rfl
                intro f _
                exact sum_comm
          _ = _ := by
            rw [sum_comm]
            apply sum_congr rfl
            intro f _
            rw [sum_comm]
            apply sum_congr rfl
            intro e _
            unfold lowBetaFarCongruence
            simp only [sum_filter, mul_sum]
            apply sum_congr rfl
            intro n _
            apply sum_congr rfl
            intro m _
            dsimp only [C]
            split_ifs <;> simp
  · rw [if_neg hn]
    apply sum_eq_zero
    intro n _
    apply sum_eq_zero
    intro m _
    rw [highProductKernel_eq_masked_moebius R N q (n*m) hR hq,
      if_neg (fun h => hn h.1),mul_zero]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
