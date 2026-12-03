import ImbalancedChen.ActualUpperCountingInputs
import ImbalancedChen.Part3LabelledHeathBrown
import ImbalancedChen.Part3ProperPowerActualPair

/-!
# Actual smooth rank-two Heath–Brown chart decomposition

The dyadic partition acts on the two original labelled primes. All
orders and the single global proper-power residual use the same attached
moduli, signed coefficient and exact coprime mean. The complete-product
carrier includes the part of the smooth outer shell above `N`.
-/

namespace ImbalancedChen.P3BActualSmoothChartPartition

noncomputable section
open scoped BigOperators
open Part3 Part3.ProperPowerActualPair Part3.ProperPowerChartSum P4B

/-- Smooth dyadic cutoff equal to one on `(-∞,1]` and zero on `[2,∞)`. -/
def dyadicCutoff (s : ℝ) : ℝ := smoothGateUpperStep 1 (1 - s)

private theorem dyadicCutoff_lo (s : ℝ) (hs : s ≤ 1) : dyadicCutoff s = 1 :=
  smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hs)

private theorem dyadicCutoff_hi (s : ℝ) (hs : 2 ≤ s) : dyadicCutoff s = 0 :=
  smoothGateUpperStep_eq_zero (by norm_num) (by linarith)

/-- A chart uses the original smooth outer weight and two dyadic windows. -/
def chartWeight (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ)
    (t : Fin 2 → Fin (N + 1)) : ℝ :=
  smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width t *
    originalDyadicChartWeight dyadicCutoff 0 j t

/-- The nonzero dyadic window places each original variable below the
corresponding Heath–Brown cutoff scale. This holds on integer tuples. -/
theorem chartWeight_coordinate_lt_twice_scale
    {b kappa width : ℝ} {N : ℕ} {j : Fin 2 → ℕ} {t : Fin 2 → Fin (N + 1)}
    (ht : chartWeight b kappa width N j t ≠ 0) (i : Fin 2) :
    ((t i).val : ℝ) < 2 * (2 : ℝ) ^ j i := by
  unfold chartWeight at ht
  have hprod := (mul_ne_zero_iff.mp ht).2
  unfold originalDyadicChartWeight at hprod
  have hw := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  have hwin : originalDyadicWindow dyadicCutoff (j i : ℤ) ((t i).val : ℝ) ≠ 0 := by
    simpa only [zero_add] using hw
  have h := (originalDyadicWindow_support dyadicCutoff (j i : ℤ) ((t i).val : ℝ)
    dyadicCutoff_lo dyadicCutoff_hi hwin).2
  rw [zpow_natCast] at h
  exact (div_lt_iff₀ (by positivity)).mp h

/-- The original dyadic partition preserves the signed prime discrepancy
before expanding the Heath–Brown terms. -/
theorem primeProductSignedError_eq_sum_actual_smooth_charts_for_moduli
    {b kappa width : ℝ} {N : ℕ} (hwidth : 0 < width)
    (Q : Finset ℕ) (rho : ℕ → ℝ) :
    let X : ℝ := Real.exp width * (N : ℝ)
    let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width
    primeProductSignedError 2 N N Q rho V =
      ∑ j ∈ originalChartBank 2 X,
        primeProductSignedError 2 N N Q rho (chartWeight b kappa width N j) := by
  intro X V
  have hX : (N : ℝ) ≤ X := by
    change (N : ℝ) ≤ Real.exp width * (N : ℝ)
    have hExp : (1 : ℝ) ≤ Real.exp width := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hwidth.le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (Nat.cast_nonneg N)
  apply primeProductSignedError_eq_sum_originalDyadicCharts
    2 N N Q rho V dyadicCutoff 0 (originalChartHeight X) dyadicCutoff_lo dyadicCutoff_hi
  · intro t ht _htV i
    have hpos : (0 : ℝ) < ((t i).val : ℝ) := primeTuplePoint_mem_positivePrimeOrthant ht i
    have hOneNat : 1 ≤ (t i).val := Nat.succ_le_iff.mpr (by exact_mod_cast hpos)
    have hOne : (1 : ℝ) ≤ ((t i).val : ℝ) := by exact_mod_cast hOneNat
    norm_num only [zero_sub, zpow_neg_one, div_inv_eq_mul]
    linarith
  · intro t _ht _htV i
    have hExponent : (0 : ℤ) - 1 + (originalChartHeight X : ℤ) =
        ((Nat.log 2 (Nat.ceil X) + 1 : ℕ) : ℤ) := by
      unfold originalChartHeight
      omega
    rw [hExponent, zpow_natCast]
    apply (div_le_one (by positivity)).mpr
    have htN : ((t i).val : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_of_lt_succ (t i).isLt)
    have hLog : (Nat.ceil X : ℝ) < (2 : ℝ) ^ (Nat.log 2 (Nat.ceil X) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (Nat.ceil X)
    exact ((htN.trans hX).trans (Nat.le_ceil X)).trans hLog.le

theorem primeProductSignedError_eq_sum_actual_smooth_charts
    {b kappa nu r epsilon width : ℝ} {N : ℕ} (_hN : 2 ≤ N) (hwidth : 0 < width)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ) :
    let X : ℝ := Real.exp width * (N : ℝ)
    let Q := attachedUpperModuli nu r epsilon retain cap N
    let rho := attachedUpperCoefficient nu r epsilon retain cap N
    let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width
    primeProductSignedError 2 N N Q rho V =
      ∑ j ∈ originalChartBank 2 X,
        primeProductSignedError 2 N N Q rho (chartWeight b kappa width N j) :=
  primeProductSignedError_eq_sum_actual_smooth_charts_for_moduli hwidth _ _

/-- The actual smooth rank-two discrepancy is the sum of the nine order
choices on every original dyadic chart, minus one proper-power residual on
the whole carrier. The dot product against the attached signed coefficient
uses the unchanged physical primitive kernel throughout. -/
theorem primeProductSignedError_eq_actual_smooth_heathBrown_charts
    {b kappa nu r epsilon width : ℝ} {N : ℕ} (hN : 2 ≤ N) (hwidth : 0 < width)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ) :
    let X : ℝ := Real.exp width * (N : ℝ)
    let B := Finset.Icc 1 (Nat.ceil X)
    let Q := attachedUpperModuli nu r epsilon retain cap N
    let rho := attachedUpperCoefficient nu r epsilon retain cap N
    let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width
    (primeProductSignedError 2 N N Q rho V : ℂ) =
      (∑ j ∈ originalChartBank 2 X,
        ∑ order : Fin 2 → Fin 3,
          finiteProductSignedError B Q N (fun q => (rho q : ℂ))
            (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
              (chartWeight b kappa width N j) order)) -
      finiteProductSignedError B Q N (fun q => (rho q : ℂ))
        (labelledProperPowerResidual 2 N V) := by
  intro X B Q rho V
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hPrime : primeProductSignedError 2 N N Q rho V =
      ∑ j ∈ originalChartBank 2 X,
        primeProductSignedError 2 N N Q rho (chartWeight b kappa width N j) :=
    primeProductSignedError_eq_sum_actual_smooth_charts hN hwidth retain cap
  have hOrder (j : Fin 2 → ℕ) :
      (primeProductSignedError 2 N N Q rho (chartWeight b kappa width N j) : ℂ) =
        (∑ order : Fin 2 → Fin 3,
          finiteProductSignedError B Q N (fun q => (rho q : ℂ))
            (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
              (chartWeight b kappa width N j) order)) -
        finiteProductSignedError B Q N (fun q => (rho q : ℂ))
          (labelledProperPowerResidual 2 N (chartWeight b kappa width N j)) := by
    apply primeProductSignedError_eq_heathBrownOrders_sub_properPower
    · intro t ht hwt
      unfold chartWeight at hwt
      exact smoothPair_prime_support hN hwidth t ht (mul_ne_zero_iff.mp hwt).1
    · intro i
      positivity
    · intro t ht i
      exact (chartWeight_coordinate_lt_twice_scale ht i).le
  have hEffective (t : Fin 2 → Fin (N + 1))
      (ht : V t * labelledVonMangoldtWeight t ≠ 0) : (labelledProduct t : ℝ) ≤ X := by
    have hProd : labelledProduct t ≠ 0 := by
      intro hz
      apply ht
      rw [labelledVonMangoldtWeight_eq_zero_of_product_eq_zero t hz, mul_zero]
    have hPos : primeTuplePoint N t ∈ positivePrimeOrthant := by
      intro i
      change (0 : ℝ) < ((t i).val : ℝ)
      exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mp hProd i (Finset.mem_univ i))
    have hProfile : smoothPrimeVariableProfile b N (manuscriptHalfProductCutoff kappa N)
        width (primeTuplePoint N t) ≠ 0 := by
      simpa only [V, ← smoothPhysicalPairOuterRamp_eq_primeVariableProfile] using
        (mul_ne_zero_iff.mp ht).1
    have hSupport := smoothPrimeVariableProfile_nonzero_product_lt_exp_mul_N
      hNreal hwidth hPos hProfile
    simpa only [X, labelledProduct, Fin.prod_univ_two, Nat.cast_mul, primeTuplePoint]
      using hSupport.le
  have hResidual := labelledProperPowerResidual_signedError_eq_sum_originalCharts
    2 N N B Q (fun q => (rho q : ℂ)) V dyadicCutoff X dyadicCutoff_lo dyadicCutoff_hi hEffective
  rw [hPrime, Complex.ofReal_sum]
  simp only [hOrder, Finset.sum_sub_distrib]
  congr 1
  exact hResidual.symm

end
end ImbalancedChen.P3BActualSmoothChartPartition
