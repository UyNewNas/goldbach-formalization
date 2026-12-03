import ImbalancedChen.P3BActualSmoothRoughCutoff

/-!
# Actual smooth charts with the original roughness projection

Each chart uses its own fixed roughness cutoff before expanding either
Heath–Brown group. The resulting proper-power residuals retain the same
chartwise masks. All terms use the original signed kernel on the same
complete-product carrier.
-/

namespace ImbalancedChen.P3BActualSmoothProjectedCharts

noncomputable section
open Filter
open scoped BigOperators
open Part3 Part3.ProperPowerActualPair Part3.ProperPowerChartSum P4B
open P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff

/-- The actual roughness mask is attached before expanding a labelled
original chart. -/
def projectedChartWeight (K : ℕ) (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ)
    (t : Fin 2 → Fin (N + 1)) : ℝ :=
  chartWeight b kappa width N j t * roughMask K j t

/-- The actual signed prime error is the sum of the nine projected
Heath–Brown orders on each original chart, minus the corresponding sum of
masked proper powers. The same moduli, signed coefficient and
target are used in every term. -/
theorem eventually_primeProductSignedError_eq_projected_heathBrown_charts_for_moduli
    (K : ℕ) {b kappa width a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℝ),
      let X : ℝ := Real.exp width * (N : ℝ)
      let B := Finset.Icc 1 (Nat.ceil X)
      let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width
      (primeProductSignedError 2 N N Q rho V : ℂ) =
        (∑ j ∈ originalChartBank 2 X,
          ∑ order : Fin 2 → Fin 3,
            finiteProductSignedError B Q N (fun q => (rho q : ℂ))
              (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
                (projectedChartWeight K b kappa width N j) order)) -
        ∑ j ∈ originalChartBank 2 X,
          finiteProductSignedError B Q N (fun q => (rho q : ℂ))
            (labelledProperPowerResidual 2 N (projectedChartWeight K b kappa width N j)) := by
  have hPreserve := eventually_roughMask_preserves_actual_smooth_primeChart_for_moduli K hb ha hwidth hgap
  filter_upwards [hPreserve, eventually_ge_atTop (2 : ℕ)] with N hPreserveN hN
  intro Q rho X B V
  have hPrime := primeProductSignedError_eq_sum_actual_smooth_charts_for_moduli
    (b := b) (kappa := kappa) (N := N) hwidth Q rho
  change primeProductSignedError 2 N N Q rho V =
    ∑ j ∈ originalChartBank 2 X,
      primeProductSignedError 2 N N Q rho (chartWeight b kappa width N j) at hPrime
  have hOrder (j : Fin 2 → ℕ) :
      (primeProductSignedError 2 N N Q rho (chartWeight b kappa width N j) : ℂ) =
        (∑ order : Fin 2 → Fin 3,
          finiteProductSignedError B Q N (fun q => (rho q : ℂ))
            (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
              (projectedChartWeight K b kappa width N j) order)) -
        finiteProductSignedError B Q N (fun q => (rho q : ℂ))
          (labelledProperPowerResidual 2 N (projectedChartWeight K b kappa width N j)) := by
    have hMask : primeProductSignedError 2 N N Q rho (projectedChartWeight K b kappa width N j) =
        primeProductSignedError 2 N N Q rho (chartWeight b kappa width N j) := hPreserveN j Q rho
    have hNonzero (t : Fin 2 → Fin (N + 1))
        (ht : projectedChartWeight K b kappa width N j t ≠ 0) :
        chartWeight b kappa width N j t ≠ 0 := by
      unfold projectedChartWeight at ht
      exact (mul_ne_zero_iff.mp ht).1
    rw [← hMask]
    apply primeProductSignedError_eq_heathBrownOrders_sub_properPower
    · intro t ht hProjected
      have hChart := hNonzero t hProjected
      unfold chartWeight at hChart
      exact smoothPair_prime_support hN hwidth t ht (mul_ne_zero_iff.mp hChart).1
    · intro i
      positivity
    · intro t ht i
      exact (chartWeight_coordinate_lt_twice_scale (hNonzero t ht) i).le
  rw [hPrime, Complex.ofReal_sum]
  simp only [hOrder, Finset.sum_sub_distrib]

theorem eventually_primeProductSignedError_eq_projected_heathBrown_charts
    (K : ℕ) {b kappa nu r epsilon width a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ) :
    ∀ᶠ N : ℕ in atTop,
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
                (projectedChartWeight K b kappa width N j) order)) -
        ∑ j ∈ originalChartBank 2 X,
          finiteProductSignedError B Q N (fun q => (rho q : ℂ))
            (labelledProperPowerResidual 2 N (projectedChartWeight K b kappa width N j)) := by
  filter_upwards [eventually_primeProductSignedError_eq_projected_heathBrown_charts_for_moduli
    K hb ha hwidth hgap] with N hN
  intro X B Q rho V
  exact hN Q rho

end
end ImbalancedChen.P3BActualSmoothProjectedCharts
