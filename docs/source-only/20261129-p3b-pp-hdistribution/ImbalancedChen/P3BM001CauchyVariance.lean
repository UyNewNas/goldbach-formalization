import ImbalancedChen.P3BM001DeletedProduct
import ImbalancedChen.P3BM001ActualBlockGeometry
import ImbalancedChen.Part3ComplexDispersion

/-!
# The deleted-product Cauchy inequality and literal dispersion variance

This is the finite content of `ana:variance`.  The exact product is already
deleted in `deletedX`.  The Cauchy index is the single product of the q,
d and m carriers, so all d in a block are summed before Cauchy is applied.
The r sum and its complex literal Lambda remain inside each squared row.

The two nonnegative majorants enlarge only the q and m carriers. The
original active-gamma coprimality gate is retained in the enlarged q
carrier. The coefficient cost is at most #Q * #D * sum_m |beta_m|^2.
The actual wrappers fix the original smooth/rough supports before any
q,d,m,r is selected.

No nonzero-frequency estimate, E1/E2 budget, or restricted-medium estimate
is asserted by these finite identities.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

def dispersionCRow (a : MediumAtom) (R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (q d m : ℕ) : ℂ :=
  ∑ r ∈ R, eta d r * dispersionC a (q*d) r m

def deletedXRow (a : MediumAtom) (R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (q d m : ℕ) : ℂ :=
  ∑ r ∈ R, eta d r * deletedX a (q*d) r m

def deletedDispersionRow (a : MediumAtom) (R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (q d m : ℕ) : ℂ :=
  deletedXRow a R eta q d m - dispersionCRow a R eta q d m

theorem deletedDispersionRow_eq_sum (a : MediumAtom) (R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (q d m : ℕ) :
    deletedDispersionRow a R eta q d m =
      ∑ r ∈ R, eta d r * (deletedX a (q*d) r m - dispersionC a (q*d) r m) := by
  unfold deletedDispersionRow deletedXRow dispersionCRow
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  ring

/-- The manuscript's S1, with the literal coprime principal mass. -/
def dispersionS1 (a : MediumAtom) (Q D M R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (wQ wM : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ d ∈ D, ∑ m ∈ M,
    (wQ q * wM m) * ‖dispersionCRow a R eta q d m‖^2

/-- The manuscript's complex S2-prime; conjugation stays on the C row. -/
def dispersionS2 (a : MediumAtom) (Q D M R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (wQ wM : ℕ → ℝ) : ℂ :=
  ∑ q ∈ Q, ∑ d ∈ D, ∑ m ∈ M,
    ((wQ q * wM m : ℝ) : ℂ) *
      (deletedXRow a R eta q d m * star (dispersionCRow a R eta q d m))

/-- The manuscript's S3-prime, after exact-product deletion. -/
def dispersionS3 (a : MediumAtom) (Q D M R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (wQ wM : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ d ∈ D, ∑ m ∈ M,
    (wQ q * wM m) * ‖deletedXRow a R eta q d m‖^2

def deletedVariance (a : MediumAtom) (Q D M R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (wQ wM : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ d ∈ D, ∑ m ∈ M,
    (wQ q * wM m) * ‖deletedDispersionRow a R eta q d m‖^2

private theorem cauchyVariance_real_mul_re (t : ℝ) (z : ℂ) :
    ((t : ℂ) * z).re = t * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem cauchyVariance_norm_sub_sq (x c : ℂ) :
    ‖x-c‖^2 = ‖c‖^2 - 2*(x * star c).re + ‖x‖^2 := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, starRingEnd_apply]
  ring

/-- Exact finite ana:variance. Neither reality nor positivity of eta,
alpha, gamma2 or gamma3 is used. -/
theorem deletedVariance_eq_dispersion (a : MediumAtom) (Q D M R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (wQ wM : ℕ → ℝ) :
    deletedVariance a Q D M R eta wQ wM =
      dispersionS1 a Q D M R eta wQ wM -
        2*(dispersionS2 a Q D M R eta wQ wM).re +
          dispersionS3 a Q D M R eta wQ wM := by
  unfold deletedVariance dispersionS1 dispersionS2 dispersionS3
  simp only [Complex.re_sum, cauchyVariance_real_mul_re]
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [deletedDispersionRow, cauchyVariance_norm_sub_sq]
  ring

theorem deletedVariance_nonneg (a : MediumAtom) (Q D M R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (wQ wM : ℕ → ℝ)
    (hQ : ∀ q ∈ Q, 0 ≤ wQ q) (hM : ∀ m ∈ M, 0 ≤ wM m) :
    0 ≤ deletedVariance a Q D M R eta wQ wM := by
  unfold deletedVariance
  exact sum_nonneg (fun q hq => sum_nonneg (fun d _ =>
    sum_nonneg (fun m hm =>
      mul_nonneg (mul_nonneg (hQ q hq) (hM m hm)) (sq_nonneg _))))

/-- One Cauchy inequality over the entire q,d,m product.  In particular
there is no separate application to each d. -/
theorem singleCauchy_rows_norm_sq_le (Q D M : Finset ℕ)
    (gamma beta : ℕ → ℂ) (row : ℕ → ℕ → ℕ → ℂ)
    (hgamma : ∀ q ∈ Q, ‖gamma q‖ ≤ 1) :
    ‖∑ q ∈ Q, ∑ d ∈ D, ∑ m ∈ M, (gamma q * beta m) * row q d m‖^2 ≤
      ((Q.card : ℝ) * (D.card : ℝ) * (∑ m ∈ M, ‖beta m‖^2)) *
        ∑ q ∈ Q, ∑ d ∈ D, ∑ m ∈ M, ‖row q d m‖^2 := by
  have hcoef :
      (∑ z ∈ (Q ×ˢ D) ×ˢ M, ‖gamma z.1.1 * beta z.2‖^2) ≤
        (Q.card : ℝ) * (D.card : ℝ) * (∑ m ∈ M, ‖beta m‖^2) := by
    simp only [sum_product, norm_mul, mul_pow]
    calc
      _ ≤ ∑ _q ∈ Q, ∑ _d ∈ D, ∑ m ∈ M, ‖beta m‖^2 := by
        apply sum_le_sum
        intro q hq
        apply sum_le_sum
        intro d _
        apply sum_le_sum
        intro m _
        have hsq : ‖gamma q‖^2 ≤ (1 : ℝ) := by
          simpa only [one_pow] using
            pow_le_pow_left₀ (norm_nonneg _) (hgamma q hq) 2
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖beta m‖)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have hc := complex_finset_cauchy_norm_sq ((Q ×ˢ D) ×ˢ M)
    (fun z => gamma z.1.1 * beta z.2)
    (fun z => row z.1.1 z.1.2 z.2)
  have hv : 0 ≤ ∑ z ∈ (Q ×ˢ D) ×ˢ M, ‖row z.1.1 z.1.2 z.2‖^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  simpa only [sum_product] using
    hc.trans (mul_le_mul_of_nonneg_right hcoef hv)

theorem deletedSignedBlock_eq_rows (a : MediumAtom)
    (D R Is It Iu Iv : Finset ℕ) :
    deletedSignedBlock a D R Is It Iu Iv =
      ∑ q ∈ factorCarrier a.Q1, ∑ d ∈ D, ∑ m ∈ a.betaCarrier,
        (a.gamma1 q * a.beta m) *
          deletedDispersionRow a R (literalLambda a Is It Iu Iv) q d m := by
  simp only [deletedSignedBlock, deletedDispersionRow_eq_sum]

theorem deletedSignedBlock_norm_sq_le_finiteVariance (a : MediumAtom)
    (D R Is It Iu Iv : Finset ℕ)
    (hgamma : ∀ q ∈ factorCarrier a.Q1, ‖a.gamma1 q‖ ≤ 1) :
    ‖deletedSignedBlock a D R Is It Iu Iv‖^2 ≤
      (((factorCarrier a.Q1).card : ℝ) * (D.card : ℝ) *
        (∑ m ∈ a.betaCarrier, ‖a.beta m‖^2)) *
      deletedVariance a (factorCarrier a.Q1) D a.betaCarrier R
        (literalLambda a Is It Iu Iv) (fun _ => 1) (fun _ => 1) := by
  rw [deletedSignedBlock_eq_rows]
  simpa only [deletedVariance, one_mul] using
    singleCauchy_rows_norm_sq_le (factorCarrier a.Q1) D a.betaCarrier
      a.gamma1 a.beta (deletedDispersionRow a R (literalLambda a Is It Iu Iv)) hgamma

/-- The original first-factor carrier with its active reduced-residue gate. -/
def primitiveFactorCarrier (a : MediumAtom) : Finset ℕ :=
  (factorCarrier a.Q1).filter (fun q => Nat.Coprime q a.residue.natAbs)

/-- Smoothing retains the original reduced-residue gate on q. -/
def primitiveSmoothMajorantCarrier (a : MediumAtom) : Finset ℕ :=
  (smoothMajorantCarrier a.Q1).filter (fun q => Nat.Coprime q a.residue.natAbs)

theorem deletedSignedBlock_eq_primitive_rows (a : MediumAtom)
    (D R Is It Iu Iv : Finset ℕ)
    (hcoprime : ∀ q ∈ factorCarrier a.Q1,
      a.gamma1 q ≠ 0 → Nat.Coprime q a.residue.natAbs) :
    deletedSignedBlock a D R Is It Iu Iv =
      ∑ q ∈ primitiveFactorCarrier a, ∑ d ∈ D, ∑ m ∈ a.betaCarrier,
        (a.gamma1 q * a.beta m) *
          deletedDispersionRow a R (literalLambda a Is It Iu Iv) q d m := by
  rw [deletedSignedBlock_eq_rows]
  symm
  apply sum_subset (filter_subset _ _)
  intro q hq hnot
  have hg : a.gamma1 q = 0 := by
    by_contra hn
    exact hnot (mem_filter.mpr ⟨hq, hcoprime q hq hn⟩)
  simp only [hg, zero_mul, sum_const_zero]

/-- The single Cauchy step may discard inactive nonprimitive q before
squaring. Its cardinality cost is still bounded by the original Q carrier. -/
theorem deletedSignedBlock_norm_sq_le_primitiveFiniteVariance (a : MediumAtom)
    (D R Is It Iu Iv : Finset ℕ)
    (hgamma : ∀ q ∈ factorCarrier a.Q1, ‖a.gamma1 q‖ ≤ 1)
    (hcoprime : ∀ q ∈ factorCarrier a.Q1,
      a.gamma1 q ≠ 0 → Nat.Coprime q a.residue.natAbs) :
    ‖deletedSignedBlock a D R Is It Iu Iv‖^2 ≤
      (((factorCarrier a.Q1).card : ℝ) * (D.card : ℝ) *
        (∑ m ∈ a.betaCarrier, ‖a.beta m‖^2)) *
      deletedVariance a (primitiveFactorCarrier a) D a.betaCarrier R
        (literalLambda a Is It Iu Iv) (fun _ => 1) (fun _ => 1) := by
  rw [deletedSignedBlock_eq_primitive_rows a D R Is It Iu Iv hcoprime]
  have hc := singleCauchy_rows_norm_sq_le (primitiveFactorCarrier a) D a.betaCarrier
    a.gamma1 a.beta (deletedDispersionRow a R (literalLambda a Is It Iu Iv))
    (fun q hq => hgamma q (mem_filter.mp hq).1)
  have hsub : primitiveFactorCarrier a ⊆ factorCarrier a.Q1 := filter_subset _ _
  have hcard : ((primitiveFactorCarrier a).card : ℝ) ≤
      ((factorCarrier a.Q1).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hcoef := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg D.card))
    (sum_nonneg (fun m (_ : m ∈ a.betaCarrier) => sq_nonneg ‖a.beta m‖))
  have hv : 0 ≤ ∑ q ∈ primitiveFactorCarrier a, ∑ d ∈ D, ∑ m ∈ a.betaCarrier,
      ‖deletedDispersionRow a R (literalLambda a Is It Iu Iv) q d m‖^2 :=
    sum_nonneg (fun q _ => sum_nonneg (fun d _ => sum_nonneg (fun m _ => sq_nonneg _)))
  apply hc.trans
  simpa only [deletedVariance, one_mul] using mul_le_mul_of_nonneg_right hcoef hv

theorem factorCarrier_ratio_bounds {X : ℝ} (hX : 1 ≤ X) {n : ℕ}
    (hn : n ∈ factorCarrier X) :
    1 ≤ (n : ℝ)/X ∧ (n : ℝ)/X ≤ 2 := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hlo : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr hl)
  have hhi : (n : ℝ) ≤ 2*X :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by linarith))
  exact ⟨(le_div_iff₀ hX0).mpr (by simpa only [one_mul] using hlo),
    (div_le_iff₀ hX0).mpr hhi⟩

theorem factorCarrier_subset_smoothMajorantCarrier {X : ℝ} (hX : 1 ≤ X) :
    factorCarrier X ⊆ smoothMajorantCarrier X := by
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  have hlo : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr hl)
  have hhi : (n : ℝ) ≤ 2*X :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by linarith))
  exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩

/-- Both original interval carriers are enlarged after the one Cauchy
step, using the same majorant sampled at q/Q1 and m/V. -/
theorem deletedVariance_one_le_smooth (a : MediumAtom) (D R : Finset ℕ)
    (eta : ℕ → ℕ → ℂ) (psi : ℝ → ℝ)
    (hQ1 : 1 ≤ a.Q1) (hV : 1 ≤ a.V)
    (hpsi : ∀ t : ℝ, 0 ≤ psi t)
    (hpsi1 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → psi t = 1) :
    deletedVariance a (primitiveFactorCarrier a) D a.betaCarrier R eta
        (fun _ => 1) (fun _ => 1) ≤
      deletedVariance a (primitiveSmoothMajorantCarrier a) D
        (smoothMajorantCarrier a.V) R eta
        (fun q => psi ((q : ℝ)/a.Q1)) (fun m => psi ((m : ℝ)/a.V)) := by
  have hQsub : primitiveFactorCarrier a ⊆ primitiveSmoothMajorantCarrier a := by
    intro q hq
    obtain ⟨hq, hcoprime⟩ := mem_filter.mp hq
    exact mem_filter.mpr
      ⟨factorCarrier_subset_smoothMajorantCarrier hQ1 hq, hcoprime⟩
  have hMsub : a.betaCarrier ⊆ smoothMajorantCarrier a.V :=
    factorCarrier_subset_smoothMajorantCarrier hV
  have hqone : ∀ q ∈ primitiveFactorCarrier a, psi ((q : ℝ)/a.Q1) = 1 := by
    intro q hq
    exact hpsi1 _ (factorCarrier_ratio_bounds hQ1 (mem_filter.mp hq).1).1
      (factorCarrier_ratio_bounds hQ1 (mem_filter.mp hq).1).2
  have hmone : ∀ m ∈ a.betaCarrier, psi ((m : ℝ)/a.V) = 1 := by
    intro m hm
    exact hpsi1 _ (factorCarrier_ratio_bounds hV hm).1
      (factorCarrier_ratio_bounds hV hm).2
  unfold deletedVariance
  simp only [one_mul]
  calc
    _ = ∑ q ∈ primitiveFactorCarrier a, ∑ d ∈ D, ∑ m ∈ a.betaCarrier,
        (psi ((q : ℝ)/a.Q1) * psi ((m : ℝ)/a.V)) *
          ‖deletedDispersionRow a R eta q d m‖^2 := by
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro m hm
      rw [hqone q hq, hmone m hm, one_mul, one_mul]
    _ ≤ ∑ q ∈ primitiveFactorCarrier a, ∑ d ∈ D, ∑ m ∈ smoothMajorantCarrier a.V,
        (psi ((q : ℝ)/a.Q1) * psi ((m : ℝ)/a.V)) *
          ‖deletedDispersionRow a R eta q d m‖^2 := by
      apply sum_le_sum
      intro q _
      apply sum_le_sum
      intro d _
      exact sum_le_sum_of_subset_of_nonneg hMsub
        (fun m _ _ => mul_nonneg (mul_nonneg (hpsi _) (hpsi _)) (sq_nonneg _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hQsub
      (fun q _ _ => sum_nonneg (fun d _ => sum_nonneg (fun m _ =>
        mul_nonneg (mul_nonneg (hpsi _) (hpsi _)) (sq_nonneg _))))

theorem deletedSignedBlock_norm_sq_le_smoothedVariance (a : MediumAtom)
    (D R Is It Iu Iv : Finset ℕ) (psi : ℝ → ℝ)
    (hQ1 : 1 ≤ a.Q1) (hV : 1 ≤ a.V)
    (hgamma : ∀ q ∈ factorCarrier a.Q1, ‖a.gamma1 q‖ ≤ 1)
    (hcoprime : ∀ q ∈ factorCarrier a.Q1,
      a.gamma1 q ≠ 0 → Nat.Coprime q a.residue.natAbs)
    (hpsi : ∀ t : ℝ, 0 ≤ psi t)
    (hpsi1 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → psi t = 1) :
    ‖deletedSignedBlock a D R Is It Iu Iv‖^2 ≤
      (((factorCarrier a.Q1).card : ℝ) * (D.card : ℝ) *
        (∑ m ∈ a.betaCarrier, ‖a.beta m‖^2)) *
      deletedVariance a (primitiveSmoothMajorantCarrier a) D
        (smoothMajorantCarrier a.V) R (literalLambda a Is It Iu Iv)
        (fun q => psi ((q : ℝ)/a.Q1)) (fun m => psi ((m : ℝ)/a.V)) := by
  apply (deletedSignedBlock_norm_sq_le_primitiveFiniteVariance
    a D R Is It Iu Iv hgamma hcoprime).trans
  exact mul_le_mul_of_nonneg_left
    (deletedVariance_one_le_smooth a D R (literalLambda a Is It Iu Iv)
      psi hQ1 hV hpsi hpsi1)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sum_nonneg (fun _ _ => sq_nonneg _)))

/-- Actual fixed-support Lambda. Neither q nor m is an argument. -/
def actualDispersionLambda (a : MediumAtom) : ℕ → ℕ → ℂ :=
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  literalLambda a (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
    (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)

def actualDyadicDeletedSignedBlock (a : MediumAtom) (j k : ℕ) : ℂ :=
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  deletedSignedBlock a (dyadicCarrier j) (dyadicCarrier k)
    (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
    (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)

def actualDyadicDispersionS1 (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) : ℝ :=
  dispersionS1 a (primitiveSmoothMajorantCarrier a) (dyadicCarrier j)
    (smoothMajorantCarrier a.V) (dyadicCarrier k) (actualDispersionLambda a)
    (fun q => psi ((q : ℝ)/a.Q1)) (fun m => psi ((m : ℝ)/a.V))

def actualDyadicDispersionS2 (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) : ℂ :=
  dispersionS2 a (primitiveSmoothMajorantCarrier a) (dyadicCarrier j)
    (smoothMajorantCarrier a.V) (dyadicCarrier k) (actualDispersionLambda a)
    (fun q => psi ((q : ℝ)/a.Q1)) (fun m => psi ((m : ℝ)/a.V))

def actualDyadicDispersionS3 (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) : ℝ :=
  dispersionS3 a (primitiveSmoothMajorantCarrier a) (dyadicCarrier j)
    (smoothMajorantCarrier a.V) (dyadicCarrier k) (actualDispersionLambda a)
    (fun q => psi ((q : ℝ)/a.Q1)) (fun m => psi ((m : ℝ)/a.V))

def actualDyadicDeletedVariance (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) : ℝ :=
  deletedVariance a (primitiveSmoothMajorantCarrier a) (dyadicCarrier j)
    (smoothMajorantCarrier a.V) (dyadicCarrier k) (actualDispersionLambda a)
    (fun q => psi ((q : ℝ)/a.Q1)) (fun m => psi ((m : ℝ)/a.V))

theorem actualDyadicDeletedVariance_eq_dispersion
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) :
    actualDyadicDeletedVariance a j k psi = actualDyadicDispersionS1 a j k psi -
      2*(actualDyadicDispersionS2 a j k psi).re + actualDyadicDispersionS3 a j k psi :=
  deletedVariance_eq_dispersion a _ _ _ _ _ _ _

theorem actualDyadicDeletedVariance_nonneg (a : MediumAtom) (j k : ℕ)
    (psi : ℝ → ℝ) (hpsi : ∀ t : ℝ, 0 ≤ psi t) :
    0 ≤ actualDyadicDeletedVariance a j k psi :=
  deletedVariance_nonneg a _ _ _ _ _ _ _ (fun q _ => hpsi _) (fun m _ => hpsi _)

/-- The actual ana:variance Cauchy entrance. The multiplier keeps the
original beta second moment, and the entire dyadic d carrier is inside
the single signed sum on the left. -/
theorem actualDyadicDeletedSignedBlock_norm_sq_le_variance
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    (hQ1 : 1 ≤ a.Q1) (hV : 1 ≤ a.V)
    (hgamma : ∀ q ∈ factorCarrier a.Q1, ‖a.gamma1 q‖ ≤ 1)
    (hcoprime : ∀ q ∈ factorCarrier a.Q1,
      a.gamma1 q ≠ 0 → Nat.Coprime q a.residue.natAbs)
    (hpsi : ∀ t : ℝ, 0 ≤ psi t)
    (hpsi1 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → psi t = 1) :
    ‖actualDyadicDeletedSignedBlock a j k‖^2 ≤
      (((factorCarrier a.Q1).card : ℝ) * ((dyadicCarrier j).card : ℝ) *
        (∑ m ∈ a.betaCarrier, ‖a.beta m‖^2)) *
          actualDyadicDeletedVariance a j k psi := by
  unfold actualDyadicDeletedSignedBlock actualDyadicDeletedVariance actualDispersionLambda
  exact deletedSignedBlock_norm_sq_le_smoothedVariance a _ _ _ _ _ _ psi
    hQ1 hV hgamma hcoprime hpsi hpsi1

end
end ImbalancedChen.Part3.M001
