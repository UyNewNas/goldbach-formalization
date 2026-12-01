import ImbalancedChen.P3BActualSmoothProperPower

/-!
# Quantitative aggregation of the actual smooth Heath–Brown charts

The signed discrepancy is bounded by a uniform estimate on the original
chart orders and the one global proper-power residual. The chart-order
estimate is an explicit analytic input.
-/

namespace ImbalancedChen.P3BActualSmoothChartBudget

noncomputable section
open Filter
open scoped BigOperators
open Part3 Part3.ProperPowerChartSum P4B
open P3BActualSmoothChartPartition P3BActualSmoothProperPower

/-- Two original dyadic prime labels cost two logarithms, and their
Heath–Brown orders give a factor of nine. The supplied chart-order
bound is uniform on both finite index sets before the sum is taken. -/
theorem eventually_actual_smooth_signedPP_logCube_of_chartOrders
    {b kappa nu r epsilon width a K theta C : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    (hK : 0 < K) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1) (hC : 0 ≤ C)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ)
    (hActive : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ q ∈ attachedUpperModuli nu r epsilon retain cap N,
        attachedUpperCoefficient nu r epsilon retain cap N q ≠ 0 →
          (q : ℝ) ≤ K * (N : ℝ) ^ theta)
    (hCells : ∀ᶠ N : ℕ in atTop, Even N →
      let X : ℝ := Real.exp width * (N : ℝ)
      let B := Finset.Icc 1 (Nat.ceil X)
      let Q := attachedUpperModuli nu r epsilon retain cap N
      let rho := attachedUpperCoefficient nu r epsilon retain cap N
      ∀ j ∈ originalChartBank 2 X, ∀ order : Fin 2 → Fin 3,
        ‖finiteProductSignedError B Q N (fun q => (rho q : ℂ))
            (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
              (chartWeight b kappa width N j) order)‖ ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ (5 : ℕ)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ N : ℕ in atTop, Even N →
      |primeProductSignedError 2 N N
        (attachedUpperModuli nu r epsilon retain cap N)
        (attachedUpperCoefficient nu r epsilon retain cap N)
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width)| ≤
          C' * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) := by
  let M : ℝ := (2 / Real.log 2 + 2) ^ (2 : ℕ)
  have hM : 0 ≤ M := sq_nonneg _
  have hNineC : 0 ≤ 9 * C := mul_nonneg (by norm_num) hC
  refine ⟨M * (9 * C) + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hM hNineC) zero_lt_one, ?_⟩
  have hProper := eventually_actual_smooth_properPower_logAccuracy
    hb ha hwidth hgap hK htheta0 htheta1 retain cap hActive ((3 : ℕ) : ℝ) 1 zero_lt_one
  have hScale : ∀ᶠ N : ℕ in atTop, Real.exp width + 1 ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp width + 1))
  filter_upwards [hProper, hCells, hScale, eventually_one_le_nat_log,
    eventually_ge_atTop (2 : ℕ)] with N hProperN hCellsN hScaleN hLogN hN
  intro hEven
  let X : ℝ := Real.exp width * (N : ℝ)
  let B := Finset.Icc 1 (Nat.ceil X)
  let Q := attachedUpperModuli nu r epsilon retain cap N
  let rho := attachedUpperCoefficient nu r epsilon retain cap N
  let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width
  let J := originalChartBank 2 X
  let cell (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) : ℂ :=
    finiteProductSignedError B Q N (fun q => (rho q : ℂ))
      (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
        (chartWeight b kappa width N j) order)
  let residual := finiteProductSignedError B Q N (fun q => (rho q : ℂ))
    (labelledProperPowerResidual 2 N V)
  let E : ℝ := C * (N : ℝ) / Real.log (N : ℝ) ^ (5 : ℕ)
  have hOrdersCard : Fintype.card (Fin 2 → Fin 3) = 9 := by
    norm_num [Fintype.card_fun]
  have hOrders (j : Fin 2 → ℕ) (hj : j ∈ J) :
      ‖∑ order : Fin 2 → Fin 3, cell j order‖ ≤ 9 * E := by
    calc
      _ ≤ ∑ order : Fin 2 → Fin 3, ‖cell j order‖ := norm_sum_le _ _
      _ ≤ ∑ _order : Fin 2 → Fin 3, E :=
        Finset.sum_le_sum fun order _ => hCellsN hEven j hj order
      _ = 9 * E := by
        simp only [Finset.sum_const, Finset.card_univ, hOrdersCard, nsmul_eq_mul, Nat.cast_ofNat]
  have hSum : ‖∑ j ∈ J, ∑ order : Fin 2 → Fin 3, cell j order‖ ≤
      (J.card : ℝ) * (9 * E) := by
    calc
      _ ≤ ∑ j ∈ J, ‖∑ order : Fin 2 → Fin 3, cell j order‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ J, 9 * E := Finset.sum_le_sum hOrders
      _ = (J.card : ℝ) * (9 * E) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hLogPos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hLogN
  have hE : 0 ≤ E :=
    div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hLogPos.le _)
  have hCard : (J.card : ℝ) ≤ M * Real.log (N : ℝ) ^ (2 : ℕ) :=
    originalChartBank_card_le_log 2 (C := Real.exp width) (N := N)
      (Real.exp_pos width) (by omega) hScaleN hLogN
  have hResidual : ‖residual‖ ≤ (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) := by
    simpa only [one_mul, Real.rpow_natCast] using hProperN hEven
  have hIdentity := primeProductSignedError_eq_actual_smooth_heathBrown_charts
    (b := b) (kappa := kappa) (nu := nu) (r := r) (epsilon := epsilon)
    (width := width) hN hwidth retain cap
  change (primeProductSignedError 2 N N Q rho V : ℂ) =
    (∑ j ∈ J, ∑ order : Fin 2 → Fin 3, cell j order) - residual at hIdentity
  change |primeProductSignedError 2 N N Q rho V| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hIdentity]
  calc
    _ ≤ ‖∑ j ∈ J, ∑ order : Fin 2 → Fin 3, cell j order‖ + ‖residual‖ := norm_sub_le _ _
    _ ≤ M * Real.log (N : ℝ) ^ (2 : ℕ) * (9 * E) +
        (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) :=
      add_le_add (hSum.trans (mul_le_mul_of_nonneg_right hCard (mul_nonneg (by norm_num) hE)))
        hResidual
    _ = (M * (9 * C) + 1) * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) := by
      dsimp only [E]
      field_simp [hLogPos.ne']

end
end ImbalancedChen.P3BActualSmoothChartBudget
