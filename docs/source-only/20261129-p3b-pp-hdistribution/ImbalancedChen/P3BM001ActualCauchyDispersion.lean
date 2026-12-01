import ImbalancedChen.P3BM001CauchyVariance
import ImbalancedChen.P3BM001ExactProductBudget

/-!
# Original retained block to the deleted-product dispersion variance

This module instantiates the finite Cauchy and S1/S2-prime/S3-prime
identity with the original physical block and its canonical Lambda.
The complete original divisor-bounded beta is retained. Its second moment
has an explicit fixed logarithmic budget, proved by an ordinary divisor mean.
The exact-product correction stays linear and outside the Cauchy square.

These are finite entrance estimates. They do not pay the later coprimality
removals, Poisson restoration, E1/E2 estimates or smooth-tail error.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- The original physical q2,q3 block at the manuscript's actual z,y. -/
def actualDyadicSignedBlock (a : MediumAtom) (j k : ℕ) : ℂ :=
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  actualLambdaBlockSignedError a z (dyadicCarrier j) (dyadicCarrier k)
    (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
    (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)

def actualDyadicExactProductCorrection (a : MediumAtom) (j k : ℕ) : ℂ :=
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  exactProductSignedBlock a (dyadicCarrier j) (dyadicCarrier k)
    (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
    (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)

theorem actualDyadicSignedBlock_eq_deleted_add_correction (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (j k : ℕ) :
    actualDyadicSignedBlock a j k = actualDyadicDeletedSignedBlock a j k +
      actualDyadicExactProductCorrection a j k := by
  unfold actualDyadicSignedBlock actualDyadicDeletedSignedBlock
    actualDyadicExactProductCorrection
  exact actualLambdaBlockSignedError_eq_deletedSignedBlock_add_exactProductSignedBlock
    a _ hAdm _ _ _ _ _ _
    (fun s hs => actualSmoothSupport_isSmooth _ _ _ hs)
    (fun t ht => actualSmoothSupport_isSmooth _ _ _ ht)
    (fun u hu => actualRoughSupport_isRough _ _ hu)
    (fun v hv => actualRoughSupport_isRough _ _ hv)

/-- The original signedError has the exact tail plus all deleted blocks
and their linear corrections, using the already proved unique dyadic owner. -/
theorem signedError_eq_smoothTail_add_deleted_blocks (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    a.signedError =
      smoothTailSignedError a
        (a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3))
        (a.scale ^ (1 / Real.log (Real.log a.scale))) +
      ∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
          (actualDyadicDeletedSignedBlock a j k + actualDyadicExactProductCorrection a j k) := by
  rw [signedError_eq_smoothTail_add_actualLambdaBlocks a _ _
    hAdm.2.2.2.1 hAdm.2.2.2.2.1]
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact actualDyadicSignedBlock_eq_deleted_add_correction a hAdm j k

/-- The original physical block, after its exact linear correction is
removed, satisfies the literal ana:variance Cauchy estimate. All d values
remain inside the original signed block. -/
theorem actualDyadicSignedBlock_cauchy_dispersion (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (j k : ℕ) (psi : ℝ → ℝ) (hpsi : ∀ t : ℝ, 0 ≤ psi t)
    (hpsi1 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → psi t = 1) :
    ‖actualDyadicSignedBlock a j k - actualDyadicExactProductCorrection a j k‖ ^ 2 ≤
      (4 * a.V * (a.Q1 * (2 : ℝ) ^ j) *
        (1 + Real.log (2 * a.V)) ^ (2 ^ (2 * B) - 1)) *
      (actualDyadicDispersionS1 a j k psi -
        2 * (actualDyadicDispersionS2 a j k psi).re + actualDyadicDispersionS3 a j k psi) := by
  have hdata := hAdm
  obtain ⟨_, hV, hQ, _, _, _, _, _, _, _, _, _, _, _, hbeta, h1, _, _⟩ := hdata
  rw [actualDyadicSignedBlock_eq_deleted_add_correction a hAdm, add_sub_cancel_right,
    ← actualDyadicDeletedVariance_eq_dispersion]
  exact (actualDyadicDeletedSignedBlock_norm_sq_le_variance a j k psi hQ hV
    (fun q hq => (h1 q hq).1) (fun q hq => (h1 q hq).2) hpsi hpsi1).trans
    (mul_le_mul_of_nonneg_right (cauchyMultiplier_le_VY a B j hQ hV hbeta)
      (actualDyadicDeletedVariance_nonneg a j k psi hpsi))

private theorem actualCauchy_residue_ne_zero (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hc0 : 0 < c0) : a.residue ≠ 0 := by
  obtain ⟨hU, hV, _, _, _, _, hres, _⟩ := hAdm
  have hx : 0 < a.scale :=
    mul_pos (zero_lt_one.trans_le hU) (zero_lt_one.trans_le hV)
  intro hz
  rw [hz, Int.natAbs_zero, Nat.cast_zero] at hres
  exact (not_le_of_gt (mul_pos hc0 hx)) hres

theorem actualDyadicExactProductCorrection_norm_le (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hc0 : 0 < c0) (j k : ℕ) :
    ‖actualDyadicExactProductCorrection a j k‖ ≤
      (8 * a.Q1 * (2 : ℝ) ^ j * (2 : ℝ) ^ k *
        (1 + Real.log (2 * (2 : ℝ) ^ j)) *
        (1 + Real.log (2 * (2 : ℝ) ^ k))) *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by
  unfold actualDyadicExactProductCorrection
  exact exactProductSignedBlock_norm_le a hAdm
    (actualCauchy_residue_ne_zero a hAdm hc0) _ _ _ _ j k

/-- An explicit entrance bound for the original retained signed block.
The first term is linear exact-product deletion; the square root contains
the actual S1/S2-prime/S3-prime, without an assumed analytic budget. -/
theorem actualDyadicSignedBlock_norm_le_correction_add_sqrt_dispersion (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hc0 : 0 < c0) (j k : ℕ) (psi : ℝ → ℝ) (hpsi : ∀ t : ℝ, 0 ≤ psi t)
    (hpsi1 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → psi t = 1) :
    ‖actualDyadicSignedBlock a j k‖ ≤
      (8 * a.Q1 * (2 : ℝ) ^ j * (2 : ℝ) ^ k *
        (1 + Real.log (2 * (2 : ℝ) ^ j)) *
        (1 + Real.log (2 * (2 : ℝ) ^ k))) *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) +
      Real.sqrt ((4 * a.V * (a.Q1 * (2 : ℝ) ^ j) *
        (1 + Real.log (2 * a.V)) ^ (2 ^ (2 * B) - 1)) *
        (actualDyadicDispersionS1 a j k psi -
          2 * (actualDyadicDispersionS2 a j k psi).re + actualDyadicDispersionS3 a j k psi)) := by
  have hs := Real.sqrt_le_sqrt (actualDyadicSignedBlock_cauchy_dispersion
    a hAdm j k psi hpsi hpsi1)
  rw [Real.sqrt_sq (norm_nonneg _)] at hs
  calc
    _ = ‖actualDyadicExactProductCorrection a j k +
        (actualDyadicSignedBlock a j k - actualDyadicExactProductCorrection a j k)‖ := by
      congr 1
      ring
    _ ≤ ‖actualDyadicExactProductCorrection a j k‖ +
        ‖actualDyadicSignedBlock a j k - actualDyadicExactProductCorrection a j k‖ :=
      norm_add_le _ _
    _ ≤ _ := add_le_add (actualDyadicExactProductCorrection_norm_le a hAdm hc0 j k) hs

end

end ImbalancedChen.Part3.M001
