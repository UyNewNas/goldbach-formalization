import ImbalancedChen.P3BActualSmoothReciprocalFourier
import ImbalancedChen.P3BActualSmoothBlockOrders
import ImbalancedChen.P3BBoundedDivisorFibres
import ImbalancedChen.PrimeProductsMellinExactMeanInsertion

/-!
# Exact Fourier insertion into the actual signed block error

The smooth weight, including both original group denominators, is
inverted before the arithmetic sum. Every Fourier mode keeps the
complete-product carrier, target and primitive coprime mean.
-/

namespace ImbalancedChen.P3BActualSmoothFourierInsertion

noncomputable section
open scoped BigOperators FourierTransform InnerProductSpace Pointwise
open MeasureTheory Set Part3
open P5Z.LiteralHeathBrownOccurrenceWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily
open P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff P3BActualSmoothBlockOrders
open P3BActualSmoothReciprocalLogChart P3BActualSmoothReciprocalFourier
open P3BBoundedDivisorFibres
open PrimeProducts.MellinInsertion20261028

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

def modePoint {N : ℕ} (j : Fin 2 → ℕ) (t : Fin 2 → Fin (N + 1)) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (fun i => Real.log (((t i).val : ℝ) / (2 : ℝ)^j i))

def modePhase {N : ℕ} (j : Fin 2 → ℕ) (t : Fin 2 → Fin (N + 1)) (xi : Plane) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * ⟪xi, modePoint j t⟫_ℝ) : ℂ) * Complex.I)

private theorem modePhase_norm {N : ℕ} (j : Fin 2 → ℕ) (t : Fin 2 → Fin (N + 1)) (xi : Plane) :
    ‖modePhase j t xi‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem continuous_modePhase {N : ℕ} (j : Fin 2 → ℕ) (t : Fin 2 → Fin (N + 1)) :
    Continuous (modePhase j t) := by
  unfold modePhase
  fun_prop

def modeFrequency (xi : Plane) (i : Fin 2) : ℝ := 2 * Real.pi * xi i

theorem modeFrequency_abs_le (xi : Plane) (i : Fin 2) :
    |modeFrequency xi i| ≤ 2 * Real.pi * ‖xi‖ := by
  have hPi : 0 ≤ 2 * Real.pi := by positivity
  rw [modeFrequency, abs_mul, abs_of_nonneg hPi]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le xi i) hPi

def centerPhase (j : Fin 2 → ℕ) (xi : Plane) : ℂ :=
  Complex.exp (↑(-(modeFrequency xi 0 * Real.log ((2 : ℝ)^j 0) +
    modeFrequency xi 1 * Real.log ((2 : ℝ)^j 1))) * Complex.I)

private theorem natMellin_eq_exp {n : ℕ} (hn : 0 < n) (v : ℝ) :
    (n : ℂ)^(Complex.I * (v : ℂ)) =
      Complex.exp (↑(v * Real.log (n : ℝ)) * Complex.I) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast]
    exact (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [Complex.cpow_def_of_ne_zero hne, hlog]
  congr 1
  push_cast
  ring

/-- The exact inverse Fourier phase has one Mellin frequency per
original group, with a single scalar for the two chart centers. -/
theorem modePhase_eq_center_mul_mellin {N : ℕ} (j : Fin 2 → ℕ)
    (t : Fin 2 → Fin (N + 1)) (ht : ∀ i, 0 < (t i).val) (xi : Plane) :
    modePhase j t xi = centerPhase j xi *
      (((t 0).val : ℂ)^(Complex.I * (modeFrequency xi 0 : ℂ)) *
        ((t 1).val : ℂ)^(Complex.I * (modeFrequency xi 1 : ℂ))) := by
  have hCoord (i : Fin 2) :
      modePoint j t i = Real.log (((t i).val : ℝ) / (2 : ℝ)^j i) := rfl
  have hInner : ⟪xi, modePoint j t⟫_ℝ =
      modePoint j t 0 * xi 0 + modePoint j t 1 * xi 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    rfl
  rw [modePhase, centerPhase, natMellin_eq_exp (ht 0), natMellin_eq_exp (ht 1),
    ← Complex.exp_add, ← Complex.exp_add, hInner, hCoord 0, hCoord 1,
    Real.log_div (by exact_mod_cast (ht 0).ne') (by positivity),
    Real.log_div (by exact_mod_cast (ht 1).ne') (by positivity)]
  congr 1
  simp only [modeFrequency]
  push_cast
  ring

/-- The long or medium selected factor and its complementary product
carry exactly the same frequency from their original group. -/
theorem modePhase_at_factorPairs (N : ℕ) (j : Fin 2 → ℕ)
    {d₀ d₁ : ℕ × ℕ} (h₀ : d₀ ∈ factorPairBank N) (h₁ : d₁ ∈ factorPairBank N)
    (xi : Plane) :
    modePhase j ![groupProduct N d₀, groupProduct N d₁] xi = centerPhase j xi *
      (((d₀.1 : ℂ)^(Complex.I * (modeFrequency xi 0 : ℂ)) *
         (d₀.2 : ℂ)^(Complex.I * (modeFrequency xi 0 : ℂ))) *
        ((d₁.1 : ℂ)^(Complex.I * (modeFrequency xi 1 : ℂ)) *
         (d₁.2 : ℂ)^(Complex.I * (modeFrequency xi 1 : ℂ)))) := by
  have hp {d : ℕ × ℕ} (hd : d ∈ factorPairBank N) : 0 < (groupProduct N d).val := by
    obtain ⟨hLeft, hRight⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hd).1
    rw [groupProduct_val hd]
    exact Nat.mul_pos (Finset.mem_Icc.mp hLeft).1 (Finset.mem_Icc.mp hRight).1
  rw [modePhase_eq_center_mul_mellin j _ (by
    intro i
    fin_cases i
    · exact hp h₀
    · exact hp h₁)]
  change centerPhase j xi *
    (((groupProduct N d₀).val : ℂ)^(Complex.I * (modeFrequency xi 0 : ℂ)) *
      ((groupProduct N d₁).val : ℂ)^(Complex.I * (modeFrequency xi 1 : ℂ))) = _
  rw [groupProduct_val h₀, groupProduct_val h₁, Nat.cast_mul, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow, Complex.natCast_mul_natCast_cpow]

def orderScalar (order : Fin 3) : ℂ :=
  (((-1 : ℝ)^order.val * (Nat.choose 3 (order.val + 1) : ℝ) : ℝ) : ℂ)

def blockPairArithmeticWeight (K N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (t : Fin 2 → Fin (N + 1)) : ℂ :=
  let z := chartRoughness K j
  let y (i : Fin 2) := (2 * (2 : ℝ)^j i)^(1 / 3 : ℝ)
  (orderScalar (order 0) * blockCoefficient z (y 0) (order 0).val (t 0).val pair.1) *
    (orderScalar (order 1) * blockCoefficient z (y 1) (order 1).val (t 1).val pair.2)

private theorem blockPairWeight_eq_profile_arithmetic
    (K : ℕ) (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (t : Fin 2 → Fin (N + 1)) :
    blockPairWeight K b kappa width N j order pair t =
      (↑(chartWeight b kappa width N j t / (Real.log (t 0).val * Real.log (t 1).val)) : ℂ) *
        blockPairArithmeticWeight K N j order pair t := by
  let z := chartRoughness K j
  let y (i : Fin 2) := (2 * (2 : ℝ)^j i)^(1 / 3 : ℝ)
  let C₀ := orderScalar (order 0) * blockCoefficient z (y 0) (order 0).val (t 0).val pair.1
  let C₁ := orderScalar (order 1) * blockCoefficient z (y 1) (order 1).val (t 1).val pair.2
  change (chartWeight b kappa width N j t : ℂ) *
      ((C₀ / (Real.log (t 0).val : ℂ)) * (C₁ / (Real.log (t 1).val : ℂ))) = _ * (C₀ * C₁)
  rw [div_mul_div_comm, Complex.ofReal_div, Complex.ofReal_mul]
  simp only [div_eq_mul_inv]
  ring

private theorem blockCoefficient_zero_coordinate (z y : ℝ) (order : ℕ) (row : List Block) :
    blockCoefficient z y order 0 row = 0 := by
  unfold blockCoefficient
  apply Finset.sum_eq_zero
  intro ps hps
  obtain ⟨_, hprod, hpos⟩ := factorTuples_spec _ _ _ hps
  exact False.elim ((List.prod_pos hpos).ne' hprod)

def modeBlockMass (K N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (xi : Plane) : ℕ → ℂ :=
  finiteProductMass Finset.univ labelledProduct
    (fun t => blockPairArithmeticWeight K N j order pair t * modePhase j t xi)

/-- The same signed discrepancy is the Fourier integral of its actual
fixed kernel applied to the separated phase weights. -/
theorem finiteProductSignedError_blockPair_eq_fourier_integral
    (K : ℕ) (b kappa width : ℝ) (hwidth : 0 < width)
    (N : ℕ) (hN : 2 ≤ N) (j : Fin 2 → ℕ)
    (hj : ∀ i, 2 ≤ Real.log ((2 : ℝ)^j i))
    (order : Fin 2 → Fin 3) (pair : List Block × List Block)
    (B Q : Finset ℕ) (rho : ℕ → ℂ) :
    finiteProductSignedError B Q N rho (blockPairMass K b kappa width N j order pair) =
      ∫ xi, 𝓕 (euclideanProfile b kappa width N j) xi *
        finiteProductSignedError B Q N rho (modeBlockMass K N j order pair xi) := by
  classical
  let f := euclideanProfile b kappa width N j
  let A := 𝓕 f
  let W (xi : Plane) (t : Fin 2 → Fin (N + 1)) :=
    blockPairArithmeticWeight K N j order pair t * modePhase j t xi
  let M (xi : Plane) := modeBlockMass K N j order pair xi
  obtain ⟨_, _, hL1⟩ := exists_euclideanProfile_fourier_L1_bound b kappa width hwidth
  have hA : Integrable A := (hL1 N hN j hj).1
  have hPoint (t : Fin 2 → Fin (N + 1)) :
      blockPairWeight K b kappa width N j order pair t = ∫ xi, A xi * W xi t := by
    rw [blockPairWeight_eq_profile_arithmetic]
    by_cases ht : ∀ i, 0 < (t i).val
    · have heq : f (modePoint j t) =
          (↑(chartWeight b kappa width N j t / (Real.log (t 0).val * Real.log (t 1).val)) : ℂ) := by
        simp only [f, euclideanProfile, modePoint, ContinuousLinearEquiv.apply_symm_apply]
        rw [centeredReciprocalLogChart_eq_chartWeight_div_logs b kappa width N j t ht hj]
      have hInv := congrFun (fourierInv_euclideanProfile_eq b kappa width hwidth N hN j hj)
        (modePoint j t)
      change 𝓕⁻ A (modePoint j t) = f (modePoint j t) at hInv
      rw [← heq, ← hInv, Real.fourierInv_eq', ← integral_mul_const]
      congr 1
      funext xi
      simp only [W, modePhase, smul_eq_mul]
      ring
    · obtain ⟨i, hi⟩ := not_forall.mp ht
      have hz : (t i).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hi)
      have ha : blockPairArithmeticWeight K N j order pair t = 0 := by
        fin_cases i
        · change (t 0).val = 0 at hz
          simp [blockPairArithmeticWeight, hz, blockCoefficient_zero_coordinate]
        · change (t 1).val = 0 at hz
          simp [blockPairArithmeticWeight, hz, blockCoefficient_zero_coordinate]
      simp [W, ha]
  have hIntPoint (t : Fin 2 → Fin (N + 1)) : Integrable (fun xi => A xi * W xi t) := by
    apply (hA.norm.mul_const ‖blockPairArithmeticWeight K N j order pair t‖).mono'
    · exact hA.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul (continuous_modePhase j t).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun xi => by
        simp only [W, norm_mul, modePhase_norm, mul_one, le_rfl]
  have hGate (m : ℕ) (t : Fin 2 → Fin (N + 1)) :
      Integrable (fun xi => if labelledProduct t = m then A xi * W xi t else 0) := by
    by_cases h : labelledProduct t = m
    · simpa only [if_pos h] using hIntPoint t
    · simp only [if_neg h]
      exact integrable_zero Plane ℂ volume
  have hMass (m : ℕ) (xi : Plane) :
      A xi * M xi m =
        ∑ t : Fin 2 → Fin (N + 1), if labelledProduct t = m then A xi * W xi t else 0 := by
    simp only [M, modeBlockMass, finiteProductMass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : labelledProduct t = m <;> simp only [h, if_true, if_false, W, mul_zero]
  have hMassIntegrable (m : ℕ) : Integrable (fun xi => A xi * M xi m) := by
    simp_rw [hMass]
    exact integrable_finsetSum _ (fun t _ => hGate m t)
  have hMassRep (m : ℕ) :
      blockPairMass K b kappa width N j order pair m = ∫ xi, A xi * M xi m := by
    simp_rw [hMass]
    rw [integral_finsetSum _ (fun t _ => hGate m t)]
    unfold blockPairMass finiteProductMass
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : labelledProduct t = m
    · simpa only [if_pos h] using hPoint t
    · simp only [if_neg h, integral_zero]
  let P := Q ×ˢ B
  let c (p : ℕ × ℕ) := rho p.1 * finiteProductKernel p.1 N p.2
  have hFunc (v : ℕ → ℂ) :
      finiteProductSignedError B Q N rho v = functional P c (fun p => v p.2) := by
    simp only [finiteProductSignedError, functional, P, c, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro m _
    ring
  change _ = ∫ xi, A xi * finiteProductSignedError B Q N rho (M xi)
  rw [hFunc, show (fun p : ℕ × ℕ => blockPairMass K b kappa width N j order pair p.2) =
    (fun p : ℕ × ℕ => ∫ xi, A xi * M xi p.2) from funext (fun p => hMassRep p.2)]
  rw [functional_integral P c (fun xi p => A xi * M xi p.2)
    (fun p _ => hMassIntegrable p.2)]
  simp_rw [functional_mul, ← hFunc]

/-- Low-frequency bounds and an all-frequency arithmetic envelope
transfer through the actual signed kernel with two uniform Fourier costs. -/
theorem exists_signedBlock_fourier_truncation_bound
    (r K : ℕ) (b kappa width : ℝ) (hwidth : 0 < width) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ N : ℕ, 2 ≤ N → ∀ (j : Fin 2 → ℕ),
      (∀ i, 2 ≤ Real.log ((2 : ℝ)^j i)) →
      ∀ (order : Fin 2 → Fin 3) (pair : List Block × List Block)
        (B Q : Finset ℕ) (rho : ℕ → ℂ) (H L M : ℝ), 1 ≤ H → 0 ≤ L → 0 ≤ M →
      (∀ xi : Plane, ‖xi‖ ≤ H →
        ‖finiteProductSignedError B Q N rho (modeBlockMass K N j order pair xi)‖ ≤ L) →
      (∀ xi : Plane,
        ‖finiteProductSignedError B Q N rho (modeBlockMass K N j order pair xi)‖ ≤ M) →
      ‖finiteProductSignedError B Q N rho (blockPairMass K b kappa width N j order pair)‖ ≤
        C₁ * L + (C₂ / H^r) * M := by
  obtain ⟨C₁, hC₁, hL1⟩ := exists_euclideanProfile_fourier_L1_bound b kappa width hwidth
  obtain ⟨C₂, hC₂, hTail⟩ := exists_euclideanProfile_fourier_tail_bound r b kappa width hwidth
  refine ⟨C₁, C₂, hC₁, hC₂, fun N hN j hj order pair B Q rho H L M hH hL hM low all => ?_⟩
  let A := 𝓕 (euclideanProfile b kappa width N j)
  let E (xi : Plane) := finiteProductSignedError B Q N rho (modeBlockMass K N j order pair xi)
  let S := {xi : Plane | ‖xi‖ ≤ H}
  let g₁ (xi : Plane) := ‖A xi‖ * L
  let g₂ (xi : Plane) := ‖A xi‖ * M
  have hS : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
  have hSc : Sᶜ = {xi : Plane | H < ‖xi‖} := by
    ext xi
    simp [S, not_le]
  obtain ⟨hA, hAi⟩ := hL1 N hN j hj
  have hg₁ : Integrable g₁ := hA.norm.mul_const L
  have hg₂ : Integrable g₂ := hA.norm.mul_const M
  have hDom : Integrable (S.indicator g₁ + Sᶜ.indicator g₂) :=
    (hg₁.indicator hS).add (hg₂.indicator hS.compl)
  have hBound (xi : Plane) : ‖A xi * E xi‖ ≤ S.indicator g₁ xi + Sᶜ.indicator g₂ xi := by
    rw [norm_mul]
    by_cases hs : xi ∈ S
    · have hsc : xi ∉ Sᶜ := by simpa only [mem_compl_iff, not_not] using hs
      rw [indicator_of_mem hs, indicator_of_notMem hsc, add_zero]
      exact mul_le_mul_of_nonneg_left (low xi hs) (norm_nonneg _)
    · have hsc : xi ∈ Sᶜ := hs
      rw [indicator_of_notMem hs, indicator_of_mem hsc, zero_add]
      exact mul_le_mul_of_nonneg_left (all xi) (norm_nonneg _)
  have hLow : (∫ xi in S, ‖A xi‖) ≤ C₁ :=
    (setIntegral_le_integral hA.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans hAi
  have hHigh : (∫ xi in Sᶜ, ‖A xi‖) ≤ C₂ / H^r := by
    rw [hSc]
    exact hTail N hN j hj H hH
  rw [finiteProductSignedError_blockPair_eq_fourier_integral K b kappa width hwidth
    N hN j hj order pair B Q rho]
  change ‖∫ xi, A xi * E xi‖ ≤ _
  calc
    _ ≤ ∫ xi, ‖A xi * E xi‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ xi, (S.indicator g₁ + Sᶜ.indicator g₂) xi :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hDom
        (Filter.Eventually.of_forall hBound)
    _ = (∫ xi in S, ‖A xi‖) * L + (∫ xi in Sᶜ, ‖A xi‖) * M := by
      change (∫ xi, S.indicator g₁ xi + Sᶜ.indicator g₂ xi) = _
      rw [integral_add (hg₁.indicator hS) (hg₂.indicator hS.compl),
        integral_indicator hS, integral_indicator hS.compl]
      simp only [g₁, g₂, integral_mul_const]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hLow hL) (mul_le_mul_of_nonneg_right hHigh hM)

/-- Absolute fibre mass for the original arithmetic weights. -/
def blockPairAbsoluteMass (K N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (m : ℕ) : ℝ :=
  ∑ t : Fin 2 → Fin (N + 1),
    if labelledProduct t = m then ‖blockPairArithmeticWeight K N j order pair t‖ else 0

/-- The all-frequency envelope retains the original physical carrier
and the original count-minus-mean kernel under absolute values. -/
def blockPairAbsoluteKernelMass (K N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (B Q : Finset ℕ) (rho : ℕ → ℂ) : ℝ :=
  ∑ q ∈ Q, ‖rho q‖ *
    ∑ m ∈ B, blockPairAbsoluteMass K N j order pair m * ‖finiteProductKernel q N m‖

theorem norm_modeBlockMass_le_absoluteMass
    (K N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
    (xi : Plane) (m : ℕ) :
    ‖modeBlockMass K N j order pair xi m‖ ≤ blockPairAbsoluteMass K N j order pair m := by
  classical
  unfold modeBlockMass finiteProductMass blockPairAbsoluteMass
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  by_cases ht : labelledProduct t = m <;>
    simp only [ht, if_true, if_false, norm_mul, modePhase_norm, mul_one, norm_zero, le_rfl]

theorem norm_modeBlockError_le_absoluteKernelMass
    (K N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
    (B Q : Finset ℕ) (rho : ℕ → ℂ) (xi : Plane) :
    ‖finiteProductSignedError B Q N rho (modeBlockMass K N j order pair xi)‖ ≤
      blockPairAbsoluteKernelMass K N j order pair B Q rho := by
  classical
  unfold finiteProductSignedError blockPairAbsoluteKernelMass
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_modeBlockMass_le_absoluteMass K N j order pair xi m) (norm_nonneg _)

end
end ImbalancedChen.P3BActualSmoothFourierInsertion
