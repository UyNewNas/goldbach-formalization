import ImbalancedChen.P3BM001DeletedProduct
import ImbalancedChen.P3BM001CauchyMultiplier

/-!
# Finite first-moment cost of the deleted exact product

The removed equation is the literal signed equality n*m=residue. Its
factorizations inject into the positive divisor antidiagonal of |residue|.
The correction is paid before squaring, on the actual q,d,r carriers.
No divisor estimate at zero and no post-square restoration is used here.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

private def exactProductPairs (a : MediumAtom) : Finset (ℕ × ℕ) :=
  (a.alphaCarrier ×ˢ a.betaCarrier).filter fun p =>
    ((p.1 * p.2 : ℕ) : ℤ) = a.residue

private theorem exactProductMass_eq_pairs (a : MediumAtom) :
    exactProductMass a = ∑ p ∈ exactProductPairs a, a.alpha p.1 * a.beta p.2 := by
  unfold exactProductMass exactProductPairs
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  split_ifs <;> simp

/-- The moving signed residue remains explicit in the finite factor count. -/
theorem exactProductMass_norm_le (a : MediumAtom) (B : ℕ)
    (ha : a.residue ≠ 0)
    (halpha : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1)
    (hbeta : ∀ m ∈ a.betaCarrier, ‖a.beta m‖ ≤ (m.divisors.card : ℝ) ^ B) :
    ‖exactProductMass a‖ ≤ (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by
  have ha0 : a.residue.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hsub : exactProductPairs a ⊆ a.residue.natAbs.divisorsAntidiagonal := by
    intro p hp
    have he := (mem_filter.mp hp).2
    have hprod : p.1 * p.2 = a.residue.natAbs := by
      simpa only [Int.natAbs_natCast] using congrArg Int.natAbs he
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨hprod, ha0⟩
  have hcard : (exactProductPairs a).card ≤ a.residue.natAbs.divisors.card := by
    calc
      _ ≤ a.residue.natAbs.divisorsAntidiagonal.card := card_le_card hsub
      _ = _ := by rw [← Nat.map_div_right_divisors]; exact card_map _
  rw [exactProductMass_eq_pairs]
  calc
    _ ≤ ∑ p ∈ exactProductPairs a, ‖a.alpha p.1 * a.beta p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ exactProductPairs a, (a.residue.natAbs.divisors.card : ℝ) ^ B := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hn, hm⟩ := mem_product.mp (mem_filter.mp hp).1
      have hprod := (Nat.mem_divisorsAntidiagonal.mp (hsub hp)).1
      have hdiv : p.2 ∣ a.residue.natAbs := ⟨p.1, by rw [← hprod]; ring⟩
      have htau : (p.2.divisors.card : ℝ) ≤ (a.residue.natAbs.divisors.card : ℝ) := by
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd ha0 hdiv)
      rw [norm_mul]
      calc
        _ ≤ 1 * (p.2.divisors.card : ℝ) ^ B :=
          mul_le_mul (halpha _ hn) (hbeta _ hm) (norm_nonneg _) zero_le_one
        _ ≤ (a.residue.natAbs.divisors.card : ℝ) ^ B := by
          rw [one_mul]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) htau B
    _ = ((exactProductPairs a).card : ℝ) *
        (a.residue.natAbs.divisors.card : ℝ) ^ B := by simp
    _ ≤ (a.residue.natAbs.divisors.card : ℝ) *
        (a.residue.natAbs.divisors.card : ℝ) ^ B := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- The full signed Lambda coefficient is summed before the triangle bound.
Both divisor costs are averaged on their actual dyadic carriers. -/
theorem literalLambdaCoefficientMass_norm_le (a : MediumAtom)
    (Is It Iu Iv : Finset ℕ) (j k : ℕ) (hQ : 1 ≤ a.Q1)
    (h1 : ∀ q ∈ factorCarrier a.Q1, ‖a.gamma1 q‖ ≤ 1)
    (h2 : ∀ q ∈ factorCarrier a.Q2, ‖a.gamma2 q‖ ≤ 1)
    (h3 : ∀ q ∈ factorCarrier a.Q3, ‖a.gamma3 q‖ ≤ 1) :
    ‖∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
        ∑ d ∈ dyadicCarrier j, ∑ r ∈ dyadicCarrier k,
          literalLambda a Is It Iu Iv d r‖ ≤
      8 * a.Q1 * (2 : ℝ) ^ j * (2 : ℝ) ^ k *
        (1 + Real.log (2 * (2 : ℝ) ^ j)) *
        (1 + Real.log (2 * (2 : ℝ) ^ k)) := by
  let TD : ℝ := ∑ d ∈ dyadicCarrier j, (d.divisors.card : ℝ)
  let TR : ℝ := ∑ r ∈ dyadicCarrier k, (r.divisors.card : ℝ)
  have hD : TD ≤ 2 * (2 : ℝ) ^ j * (1 + Real.log (2 * (2 : ℝ) ^ j)) := by
    simpa only [Nat.reducePow, Nat.reduceSub, pow_one] using
      principalVariance_rough_divisor_mean (dyadicCarrier j)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (dyadicCarrier_subset j) 1
  have hR : TR ≤ 2 * (2 : ℝ) ^ k * (1 + Real.log (2 * (2 : ℝ) ^ k)) := by
    simpa only [Nat.reducePow, Nat.reduceSub, pow_one] using
      principalVariance_rough_divisor_mean (dyadicCarrier k)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (dyadicCarrier_subset k) 1
  have hinner : ‖∑ d ∈ dyadicCarrier j, ∑ r ∈ dyadicCarrier k,
      literalLambda a Is It Iu Iv d r‖ ≤ TD * TR := by
    calc
      _ ≤ ∑ d ∈ dyadicCarrier j, ‖∑ r ∈ dyadicCarrier k,
          literalLambda a Is It Iu Iv d r‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ dyadicCarrier j, ∑ r ∈ dyadicCarrier k,
          (d.divisors.card : ℝ) * (r.divisors.card : ℝ) := by
        apply sum_le_sum
        intro d _
        exact (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
          literalLambda_norm_le a h2 h3 Is It Iu Iv d r)
      _ = TD * TR := by
        simp only [TD, TR, sum_mul, mul_sum]
        exact sum_comm
  have hTD : 0 ≤ TD := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hTR : 0 ≤ TR := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hD0 : 0 ≤ 2 * (2 : ℝ) ^ j * (1 + Real.log (2 * (2 : ℝ) ^ j)) :=
    hTD.trans hD
  calc
    _ ≤ ∑ q ∈ factorCarrier a.Q1, ‖a.gamma1 q *
        ∑ d ∈ dyadicCarrier j, ∑ r ∈ dyadicCarrier k,
          literalLambda a Is It Iu Iv d r‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ factorCarrier a.Q1, TD * TR := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul]
      exact (mul_le_mul (h1 q hq) hinner (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    _ = ((factorCarrier a.Q1).card : ℝ) * (TD * TR) := by simp
    _ ≤ (2 * a.Q1) *
        ((2 * (2 : ℝ) ^ j * (1 + Real.log (2 * (2 : ℝ) ^ j))) *
         (2 * (2 : ℝ) ^ k * (1 + Real.log (2 * (2 : ℝ) ^ k)))) := by
      exact mul_le_mul (factorCarrier_card_le_two_mul hQ)
        (mul_le_mul hD hR hTR hD0) (mul_nonneg hTD hTR) (by linarith)
    _ = _ := by ring

theorem exactProductSignedBlock_eq_coefficient_mul_mass (a : MediumAtom)
    (D R Is It Iu Iv : Finset ℕ) :
    exactProductSignedBlock a D R Is It Iu Iv =
      (∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
        ∑ d ∈ D, ∑ r ∈ R, literalLambda a Is It Iu Iv d r) * exactProductMass a := by
  simp only [exactProductSignedBlock, sum_mul, mul_sum, mul_assoc]

/-- Explicit linear deletion budget on the actual signed dyadic block.
The residue divisor factor is displayed, not absorbed into a block-dependent
constant. This statement precedes any Cauchy square. -/
theorem exactProductSignedBlock_norm_le (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (ha : a.residue ≠ 0) (Is It Iu Iv : Finset ℕ) (j k : ℕ) :
    ‖exactProductSignedBlock a (dyadicCarrier j) (dyadicCarrier k) Is It Iu Iv‖ ≤
      (8 * a.Q1 * (2 : ℝ) ^ j * (2 : ℝ) ^ k *
        (1 + Real.log (2 * (2 : ℝ) ^ j)) *
        (1 + Real.log (2 * (2 : ℝ) ^ k))) *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by
  obtain ⟨_, _, hQ, _, _, _, _, _, _, _, _, _, halpha, _, hbeta, h1, h2, h3⟩ := hAdm
  have hc := literalLambdaCoefficientMass_norm_le a Is It Iu Iv j k hQ
    (fun q hq => (h1 q hq).1) (fun q hq => (h2 q hq).1) (fun q hq => (h3 q hq).1)
  have hm := exactProductMass_norm_le a B ha halpha hbeta
  rw [exactProductSignedBlock_eq_coefficient_mul_mass, norm_mul]
  exact mul_le_mul hc hm (norm_nonneg _) ((norm_nonneg _).trans hc)

end

end ImbalancedChen.Part3.M001
