import ImbalancedChen.P3BM001ActualCauchyDispersion

/-!
# Total first-moment cost of the actual exact-product corrections

The literal Lambda coefficient is first reindexed to its original physical
`q2,q3` pairs.  Each retained pair belongs to exactly one actual dyadic
block, so summing the correction norms charges each physical pair once.
The fixed original smooth/rough cutoffs and all three gamma coefficients
remain unchanged.  The result is a finite first-moment bound, prior to any
Cauchy square; it supplies no estimate for E1, E2, or the smooth tail.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

private theorem exactPartition_literalLambda_sum_eq_selected
    (a : MediumAtom) (z : ℝ) (D R Is It Iu Iv : Finset ℕ)
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v) :
    (∑ d ∈ D, ∑ r ∈ R, literalLambda a Is It Iu Iv d r) =
      ∑ p ∈ selectedModuli a z D R Is It Iu Iv,
        a.gamma2 p.1 * a.gamma3 p.2 := by
  rw [sum_selectedModuli_eq_lambdaFactorTuples a z D R Is It Iu Iv hQ2 hQ3
    hIs hIt hIu hIv]
  simpa only [mul_one, lambdaFactorTuples, sum_filter, sum_product, physicalFactors]
    using literalLambda_sum_reindex a D R Is It Iu Iv
      (fun s hs => (hIs s hs).1) (fun t ht => (hIt t ht).1)
      (fun u hu => (hIu u hu).1) (fun v hv => (hIv v hv).1)
      (fun _ _ => (1 : ℂ))

private theorem exactPartition_correction_norm_le_selected_card
    (a : MediumAtom) {B : ℕ} {sigma kappa c0 : ℝ}
    (hAdm : MediumAdmissible B sigma kappa c0 a) (ha : a.residue ≠ 0)
    (z : ℝ) (D R Is It Iu Iv : Finset ℕ)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v) :
    ‖exactProductSignedBlock a D R Is It Iu Iv‖ ≤
      ((factorCarrier a.Q1).card : ℝ) *
        ((selectedModuli a z D R Is It Iu Iv).card : ℝ) *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by
  obtain ⟨_, _, _, hQ2, hQ3, _, _, _, _, _, _, _, halpha, _, hbeta,
    h1, h2, h3⟩ := hAdm
  have hinner : ‖∑ p ∈ selectedModuli a z D R Is It Iu Iv,
      a.gamma2 p.1 * a.gamma3 p.2‖ ≤
      ((selectedModuli a z D R Is It Iu Iv).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ selectedModuli a z D R Is It Iu Iv,
          ‖a.gamma2 p.1 * a.gamma3 p.2‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ selectedModuli a z D R Is It Iu Iv, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp2, hp3⟩ := mem_product.mp (mem_filter.mp hp).1
        rw [norm_mul]
        exact (mul_le_mul (h2 _ hp2).1 (h3 _ hp3).1
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp
  have hcoefficient : ‖∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
      ∑ p ∈ selectedModuli a z D R Is It Iu Iv,
        a.gamma2 p.1 * a.gamma3 p.2‖ ≤
      ((factorCarrier a.Q1).card : ℝ) *
        ((selectedModuli a z D R Is It Iu Iv).card : ℝ) := by
    calc
      _ ≤ ∑ q ∈ factorCarrier a.Q1, ‖a.gamma1 q *
          ∑ p ∈ selectedModuli a z D R Is It Iu Iv,
            a.gamma2 p.1 * a.gamma3 p.2‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ factorCarrier a.Q1,
          ((selectedModuli a z D R Is It Iu Iv).card : ℝ) := by
        apply sum_le_sum
        intro q hq
        rw [norm_mul]
        exact (mul_le_mul (h1 _ hq).1 hinner
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp
  rw [exactProductSignedBlock_eq_coefficient_mul_mass,
    exactPartition_literalLambda_sum_eq_selected a z D R Is It Iu Iv hQ2 hQ3
      hIs hIt hIu hIv, norm_mul]
  exact mul_le_mul hcoefficient (exactProductMass_norm_le a B ha halpha hbeta)
    (norm_nonneg _) (by positivity)

/-- The cardinal costs partition exactly over the same uniquely owned
actual blocks as the original signed pair weights. -/
private theorem exactPartition_sum_selected_card
    (a : MediumAtom) (z y : ℝ) (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3) :
    (∑ j ∈ dyadicIndexCarrier (actualProductCap a),
      ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
        ((selectedModuli a z (dyadicCarrier j) (dyadicCarrier k)
          (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
          (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)).card : ℝ)) =
      ((retainedModuli a z y).card : ℝ) := by
  have h := sum_retainedModuli_eq_sum_selectedModuli a z y hQ2 hQ3
    (fun _ => (1 : ℂ))
  simpa using (congrArg Complex.re h).symm

/-- Summing the actual exact-product corrections charges each retained
physical pair once, with no dyadic-bank or logarithmic multiplicity.
The residue is the original signed integer and its divisor budget remains
explicit.  This is a linear deletion payment before the dispersion square. -/
theorem actualDyadicExactProductCorrection_sum_norm_le (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (ha : a.residue ≠ 0) :
    (∑ j ∈ dyadicIndexCarrier (actualProductCap a),
      ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
        ‖actualDyadicExactProductCorrection a j k‖) ≤
      8 * a.Q1 * a.Q2 * a.Q3 *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  have hQ1 : 1 ≤ a.Q1 := hAdm.2.2.1
  have hQ2 : 1 ≤ a.Q2 := hAdm.2.2.2.1
  have hQ3 : 1 ≤ a.Q3 := hAdm.2.2.2.2.1
  have hblock (j k : ℕ) : ‖actualDyadicExactProductCorrection a j k‖ ≤
      ((factorCarrier a.Q1).card : ℝ) *
        ((selectedModuli a z (dyadicCarrier j) (dyadicCarrier k)
          (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
          (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)).card : ℝ) *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by
    exact exactPartition_correction_norm_le_selected_card a hAdm ha z
      (dyadicCarrier j) (dyadicCarrier k)
      (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
      (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)
      (fun s hs => actualSmoothSupport_isSmooth z y a.Q2 hs)
      (fun t ht => actualSmoothSupport_isSmooth z y a.Q3 ht)
      (fun u hu => actualRoughSupport_isRough z a.Q2 hu)
      (fun v hv => actualRoughSupport_isRough z a.Q3 hv)
  have hretNat : (retainedModuli a z y).card ≤
      (factorCarrier a.Q2).card * (factorCarrier a.Q3).card := by
    rw [← card_product]
    exact card_le_card (filter_subset _ _)
  have hret : ((retainedModuli a z y).card : ℝ) ≤
      ((factorCarrier a.Q2).card : ℝ) * ((factorCarrier a.Q3).card : ℝ) := by
    exact_mod_cast hretNat
  have hcount : ((factorCarrier a.Q1).card : ℝ) *
      ((retainedModuli a z y).card : ℝ) ≤ 8 * a.Q1 * a.Q2 * a.Q3 := by
    calc
      _ ≤ (2 * a.Q1) * ((2 * a.Q2) * (2 * a.Q3)) := by
        exact mul_le_mul (factorCarrier_card_le_two_mul hQ1)
          (hret.trans (mul_le_mul (factorCarrier_card_le_two_mul hQ2)
            (factorCarrier_card_le_two_mul hQ3) (Nat.cast_nonneg _) (by linarith)))
          (Nat.cast_nonneg _) (by linarith)
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
          ((factorCarrier a.Q1).card : ℝ) *
            ((selectedModuli a z (dyadicCarrier j) (dyadicCarrier k)
              (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
              (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)).card : ℝ) *
            (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by
      exact sum_le_sum fun j _ => sum_le_sum fun k _ => hblock j k
    _ = ((factorCarrier a.Q1).card : ℝ) *
        (∑ j ∈ dyadicIndexCarrier (actualProductCap a),
          ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
            ((selectedModuli a z (dyadicCarrier j) (dyadicCarrier k)
              (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
              (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)).card : ℝ)) *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by
      simp only [sum_mul, mul_sum]
    _ = ((factorCarrier a.Q1).card : ℝ) * ((retainedModuli a z y).card : ℝ) *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by
      rw [exactPartition_sum_selected_card a z y hQ2 hQ3]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

end

end ImbalancedChen.Part3.M001
