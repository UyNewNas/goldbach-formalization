import ImbalancedChen.Part3PrimeProductChartTransfer
import ImbalancedChen.P4BLabelledPairDictionary
import Mathlib.Tactic

/-!
# Actual rank-two chart identity and signed residual budget

SOURCE ONLY until independently compiled and kernel-audited.

The finite carrier is exactly Finset.range (N+1), because every tuple
with genuine P4B weight W b N T nonzero has product <= N.
This is not a substitute smooth weight. The chart identity retains
the genuine, common Q and signed rho, the exact coprime mean and the
diagonal product.

The input hMass is a pointwise equality of actual complete-product
coefficients, not a proved analytic decomposition. It is the explicit
unclosed physical chart identity that P3.6 must supply. The hE and
hChart bounds are likewise honest inputs to the finite budget; no
P3.5/PP estimate is manufactured by this file.
-/

namespace ImbalancedChen.P3BActualRankTwoChart

noncomputable section

open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4BLabelledPairDictionary

/-- Actual ordered-pair geometry itself licenses the physical product
carrier without an enlarged product cutoff or a separate support axiom. -/
theorem actual_W_product_mem_range
    (b : ℝ) (N : ℕ) (T : ℝ) (t : Fin 2 → Fin (N + 1))
    (hW : W b N T t ≠ 0) :
    labelledProduct t ∈ Finset.range (N + 1) := by
  have hgeometry : geometry b N T t := by
    by_contra h
    have hz : W b N T t = 0 := by simp [W, h]
    exact hW hz
  have hprod : labelledProduct t ≤ N := by
    simpa only [labelledProduct_eq_pairProduct] using hgeometry.2.2.2
  exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hprod)

/-- The actual labelled rank-two prime-product coefficient at a given
complete product is EXACTLY the indicator of the physical ordered source.
This uses the existing ordered-prime-factor dictionary, so a prime square
has multiplicity one; no unproved sieve estimate is used. -/
theorem actual_rankTwo_productMass_eq_source_indicator
    (b : ℝ) (N : ℕ) (T : ℝ) (m : ℕ) :
    labelledPrimeProductMass 2 N (W b N T) m =
      (if m ∈ realHalfProductSource b N T then (1 : ℂ) else 0) := by
  classical
  have hreal :
      (∑ t ∈ labelledPrimeTuples 2 N,
        if labelledProduct t = m then W b N T t else (0 : ℝ)) =
        if m ∈ realHalfProductSource b N T then (1 : ℝ) else 0 := by
    calc
      (∑ t ∈ labelledPrimeTuples 2 N,
          if labelledProduct t = m then W b N T t else (0 : ℝ)) =
          ∑ t ∈ labelledPrimeTuples 2 N,
            W b N T t *
              (if labelledProduct t = m then (1 : ℝ) else 0) := by
                apply Finset.sum_congr rfl
                intro t _
                split_ifs <;> simp
      _ = ∑ u ∈ realHalfProductSource b N T,
            if u = m then (1 : ℝ) else 0 :=
          sum_labelled_W_eq_source b N T
            (fun u => if u = m then (1 : ℝ) else 0)
      _ = _ := by simp
  have hcast := congrArg (fun x : ℝ => (x : ℂ)) hreal
  simpa only [labelledPrimeProductMass, finiteProductMass,
    Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one] using hcast

/-- Exact signed physical distribution of the genuine W decomposes into
the residual complete-product mass plus signed charts. The only unproved
input is the explicit coefficient identity hMass on the physical carrier. -/
theorem realPhysicalDistributionError_eq_actual_chart_sum
    {ι : Type*} (J : Finset ι) (b : ℝ) (N : ℕ) (T : ℝ)
    (Q : Finset ℕ) (rho : ℕ → ℝ)
    (s : ι → ℂ) (c : ι → ℕ → ℂ) (e : ℕ → ℂ)
    (hMass : ∀ m ∈ Finset.range (N + 1),
      labelledPrimeProductMass 2 N (W b N T) m =
        e m + ∑ j ∈ J, s j * c j m) :
    (realPhysicalDistributionError b N T Q rho : ℂ) =
      finiteProductSignedError (Finset.range (N + 1)) Q N
        (fun q => (rho q : ℂ)) e +
        ∑ j ∈ J, s j *
          finiteProductSignedError (Finset.range (N + 1)) Q N
            (fun q => (rho q : ℂ)) (c j) := by
  have hsupport : ∀ t ∈ labelledPrimeTuples 2 N,
      W b N T t ≠ 0 → labelledProduct t ∈ Finset.range (N + 1) := by
    intro t _ hW
    exact actual_W_product_mem_range b N T t hW
  calc
    (realPhysicalDistributionError b N T Q rho : ℂ) =
        (primeProductSignedError 2 N N Q rho (W b N T) : ℂ) := by
      exact (congrArg (fun x : ℝ => (x : ℂ))
        (primeProductSignedError_eq_realPhysicalDistributionError b N T Q rho)).symm
    _ = _ :=
      primeProductSignedError_eq_sum_chartErrors J 2 N N Q
        (Finset.range (N + 1)) rho (W b N T) s c e hsupport hMass

/-- Reduce the physical chart identity to an entirely arithmetic identity
for the indicator of the original ordered half-product source. This is
the explicit output needed from a genuine chart compiler; it does not
assume that a different smooth source has identical coefficients. -/
theorem realPhysicalDistributionError_eq_actual_chart_sum_of_source_mass
    {ι : Type*} (J : Finset ι) (b : ℝ) (N : ℕ) (T : ℝ)
    (Q : Finset ℕ) (rho : ℕ → ℝ)
    (s : ι → ℂ) (c : ι → ℕ → ℂ) (e : ℕ → ℂ)
    (hSourceMass : ∀ m ∈ Finset.range (N + 1),
      (if m ∈ realHalfProductSource b N T then (1 : ℂ) else 0) =
        e m + ∑ j ∈ J, s j * c j m) :
    (realPhysicalDistributionError b N T Q rho : ℂ) =
      finiteProductSignedError (Finset.range (N + 1)) Q N
        (fun q => (rho q : ℂ)) e +
        ∑ j ∈ J, s j *
          finiteProductSignedError (Finset.range (N + 1)) Q N
            (fun q => (rho q : ℂ)) (c j) := by
  apply realPhysicalDistributionError_eq_actual_chart_sum
    J b N T Q rho s c e
  intro m hm
  rw [actual_rankTwo_productMass_eq_source_indicator]
  exact hSourceMass m hm

/-- A sign-safe actual source budget. The residual and chart contributions
are bounded after retaining the same signed modulus weights. -/
theorem abs_realPhysicalDistributionError_le_actual_chart_budget
    {ι : Type*} (J : Finset ι) (b : ℝ) (N : ℕ) (T : ℝ)
    (Q : Finset ℕ) (rho : ℕ → ℝ)
    (s : ι → ℂ) (c : ι → ℕ → ℂ) (e : ℕ → ℂ)
    (E : ℝ) (D : ι → ℝ)
    (hMass : ∀ m ∈ Finset.range (N + 1),
      labelledPrimeProductMass 2 N (W b N T) m =
        e m + ∑ j ∈ J, s j * c j m)
    (hE : ‖finiteProductSignedError (Finset.range (N + 1)) Q N
        (fun q => (rho q : ℂ)) e‖ ≤ E)
    (hChart : ∀ j ∈ J,
      ‖finiteProductSignedError (Finset.range (N + 1)) Q N
        (fun q => (rho q : ℂ)) (c j)‖ ≤ D j) :
    |realPhysicalDistributionError b N T Q rho| ≤
      E + ∑ j ∈ J, ‖s j‖ * D j := by
  have heq := realPhysicalDistributionError_eq_actual_chart_sum
    J b N T Q rho s c e hMass
  calc
    |realPhysicalDistributionError b N T Q rho| =
        ‖(realPhysicalDistributionError b N T Q rho : ℂ)‖ := by
          simp only [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖finiteProductSignedError (Finset.range (N + 1)) Q N
            (fun q => (rho q : ℂ)) e +
          ∑ j ∈ J, s j *
            finiteProductSignedError (Finset.range (N + 1)) Q N
              (fun q => (rho q : ℂ)) (c j)‖ := by rw [heq]
    _ ≤ ‖finiteProductSignedError (Finset.range (N + 1)) Q N
            (fun q => (rho q : ℂ)) e‖ +
          ‖∑ j ∈ J, s j *
            finiteProductSignedError (Finset.range (N + 1)) Q N
              (fun q => (rho q : ℂ)) (c j)‖ := norm_add_le _ _
    _ ≤ ‖finiteProductSignedError (Finset.range (N + 1)) Q N
            (fun q => (rho q : ℂ)) e‖ +
          ∑ j ∈ J, ‖s j *
            finiteProductSignedError (Finset.range (N + 1)) Q N
              (fun q => (rho q : ℂ)) (c j)‖ :=
        add_le_add_right (norm_sum_le _ _) _
    _ ≤ E + ∑ j ∈ J, ‖s j‖ * D j := by
      apply add_le_add hE
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hChart j hj) (norm_nonneg _)


/-- The same true signed physical error with its residual term paid
explicitly by the existing complete-product kernel bound, rather than
postulating a new residual norm estimate. The physical chart mass and
the genuinely analytic chart bounds remain visible inputs.

Both the progression indicator and the primitive coprime mean appear in
the residual kernel; neither the diagonal m=N nor a zero modulus is
silently discarded. -/
theorem abs_realPhysicalDistributionError_le_actual_chart_explicitResidual
    {ι : Type*} (J : Finset ι) (b : ℝ) (N : ℕ) (T : ℝ)
    (Q : Finset ℕ) (rho : ℕ → ℝ)
    (s : ι → ℂ) (c : ι → ℕ → ℂ) (e : ℕ → ℂ)
    (D : ι → ℝ)
    (hMass : ∀ m ∈ Finset.range (N + 1),
      labelledPrimeProductMass 2 N (W b N T) m =
        e m + ∑ j ∈ J, s j * c j m)
    (hChart : ∀ j ∈ J,
      ‖finiteProductSignedError (Finset.range (N + 1)) Q N
        (fun q => (rho q : ℂ)) (c j)‖ ≤ D j) :
    |realPhysicalDistributionError b N T Q rho| ≤
      (∑ m ∈ Finset.range (N + 1), ‖e m‖ *
        ∑ q ∈ Q, ‖(rho q : ℂ)‖ *
          ((if m ≡ N [MOD q] then (1 : ℝ) else 0) +
            (if m.Coprime q then (1 : ℝ) / q.totient else 0))) +
        ∑ j ∈ J, ‖s j‖ * D j := by
  exact abs_realPhysicalDistributionError_le_actual_chart_budget
    J b N T Q rho s c e
    (∑ m ∈ Finset.range (N + 1), ‖e m‖ *
      ∑ q ∈ Q, ‖(rho q : ℂ)‖ *
        ((if m ≡ N [MOD q] then (1 : ℝ) else 0) +
          (if m.Coprime q then (1 : ℝ) / q.totient else 0)))
    D hMass
    (finiteProductSignedError_norm_le_residual
      (Finset.range (N + 1)) Q N (fun q => (rho q : ℂ)) e)
    hChart

end

end ImbalancedChen.P3BActualRankTwoChart
