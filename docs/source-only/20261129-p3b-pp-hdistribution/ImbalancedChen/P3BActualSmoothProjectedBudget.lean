import ImbalancedChen.P3BActualSmoothProjectedCharts

/-!
# Bounds for the actual projected charts

The roughness projection costs nothing in the proper-power payment.
The remaining input is a signed bound on each projected order, uniform
over the original dyadic charts.
-/

namespace ImbalancedChen.P3BActualSmoothProjectedBudget

noncomputable section
open Filter
open scoped BigOperators
open Part3 Part3.ProperPowerActualPair Part3.ProperPowerChartSum P4B
open P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff P3BActualSmoothProjectedCharts

/-- The original proper-power bound is uniform in the chart, including
its chart-dependent roughness mask. -/
theorem eventually_projectedChart_properPower_logAccuracy
    (kStar : ℕ) {b kappa nu r epsilon width a K theta : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    (hK : 0 < K) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ)
    (hActive : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ q ∈ attachedUpperModuli nu r epsilon retain cap N,
        attachedUpperCoefficient nu r epsilon retain cap N q ≠ 0 →
          (q : ℝ) ≤ K * (N : ℝ) ^ theta)
    (A error : ℝ) (hError : 0 < error) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ j : Fin 2 → ℕ,
      ‖finiteProductSignedError (Finset.Icc 1 (Nat.ceil (Real.exp width * (N : ℝ))))
        (attachedUpperModuli nu r epsilon retain cap N) N
        (fun q => (attachedUpperCoefficient nu r epsilon retain cap N q : ℂ))
        (labelledProperPowerResidual 2 N (projectedChartWeight kStar b kappa width N j))‖ ≤
        error * (N : ℝ) / Real.log (N : ℝ) ^ A := by
  classical
  have hBase := ProperPowerLogSaving.eventually_labelledProperPowerResidual_originalChart_logAccuracy
    (M := 1) (C := Real.exp width) (c := 1) (K := K) (Cρ := 1) (a := a) (θ := theta)
    2 0 0 zero_lt_one (Real.exp_pos width) zero_lt_one hK zero_lt_one ha htheta0 htheta1
    A error hError
  filter_upwards [hBase, hActive, eventually_ge_atTop (2 : ℕ)] with N hBaseN hActiveN hN
  intro hEven j
  let B := Finset.Icc 1 (Nat.ceil (Real.exp width * (N : ℝ)))
  let Q := attachedUpperModuli nu r epsilon retain cap N
  let rho := attachedUpperCoefficient nu r epsilon retain cap N
  let Qactive := Q.filter fun q => rho q ≠ 0
  let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width
  let mass := labelledProperPowerResidual 2 N (projectedChartWeight kStar b kappa width N j)
  have hSame : finiteProductSignedError B Qactive N (fun q => (rho q : ℂ)) mass =
      finiteProductSignedError B Q N (fun q => (rho q : ℂ)) mass := by
    unfold finiteProductSignedError
    dsimp only [Qactive]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hzero : rho q = 0 := by
      by_contra hnonzero
      exact hnot (Finset.mem_filter.mpr ⟨hq, hnonzero⟩)
    simp only [hzero, Complex.ofReal_zero, zero_mul]
  have hWeight (t : Fin 2 → Fin (N + 1)) : |V t * roughMask kStar j t| ≤
      (1 : ℝ) * (Real.log (N : ℝ)) ^ (0 : ℕ) := by
    have hBounds := smoothPhysicalPairOuterRamp_bounds
      b N (manuscriptHalfProductCutoff kappa N) width t
    have hAbs : |V t| ≤ 1 := by
      simpa only [V, abs_of_nonneg hBounds.1] using hBounds.2
    unfold roughMask
    split
    · simpa only [mul_one, pow_zero] using hAbs
    · simp
  have hGeometry (t : Fin 2 → Fin (N + 1))
      (ht : (V t * roughMask kStar j t) * labelledVonMangoldtWeight t ≠ 0) :
      (∀ i, (1 : ℝ) * (N : ℝ) ^ a ≤ ((t i).val : ℝ)) ∧
        (labelledProduct t : ℝ) ≤ Real.exp width * (N : ℝ) := by
    apply smoothPair_effective_geometry hb ha hN hwidth hgap t
    exact mul_ne_zero
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1 (mul_ne_zero_iff.mp ht).2
  have hPay := hBaseN N B Qactive (fun q => (rho q : ℂ))
    (fun t => V t * roughMask kStar j t) dyadicCutoff 0 j (fun _ h => h)
    (by
      intro q hq
      change q ∈ Q.filter (fun q => rho q ≠ 0) at hq
      obtain ⟨hqQ, hqActive⟩ := Finset.mem_filter.mp hq
      have hSquarefree : Squarefree q :=
        actualSmallRoughModuli_squarefree (retain N) N (cap N) _ _ hqQ
      exact ⟨Nat.pos_of_ne_zero hSquarefree.ne_zero, hActiveN hEven q hqQ hqActive⟩)
    (by
      intro q _
      have hRho : |rho q| ≤ 1 :=
        actualSmallRoughRho_abs_le_one (retain N) N (cap N) _ _ _ q
      simpa only [Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one] using hRho)
    (fun s hs => smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hs))
    (fun s hs => smoothGateUpperStep_eq_zero (by norm_num) (by linarith))
    (fun s => smoothGateUpperStep_bounds 1 (1 - s)) hWeight hGeometry
  have heq :
      (fun t => (V t * roughMask kStar j t) * originalDyadicChartWeight dyadicCutoff 0 j t) =
        projectedChartWeight kStar b kappa width N j := by
    funext t
    unfold projectedChartWeight chartWeight
    dsimp only [V]
    ring
  rw [heq] at hPay
  change ‖finiteProductSignedError B Q N (fun q => (rho q : ℂ)) mass‖ ≤ _
  rw [← hSame]
  exact hPay

/-- A uniform fifth-logarithm saving on the literal projected orders
delivers the third-logarithm saving on the actual smooth signed error. -/
theorem eventually_actual_smooth_signedPP_logCube_of_projectedOrders
    (kStar : ℕ) {b kappa nu r epsilon width a K theta C : ℝ}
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
              (projectedChartWeight kStar b kappa width N j) order)‖ ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ (5 : ℕ)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ N : ℕ in atTop, Even N →
      |primeProductSignedError 2 N N
        (attachedUpperModuli nu r epsilon retain cap N)
        (attachedUpperCoefficient nu r epsilon retain cap N)
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width)| ≤
          C' * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) := by
  let M : ℝ := (2 / Real.log 2 + 2) ^ (2 : ℕ)
  have hM : 0 < M := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [M]
    positivity
  have hC' : 0 < 9 * C + 1 := by linarith
  refine ⟨M * (9 * C + 1), mul_pos hM hC', ?_⟩
  have hIdentity := eventually_primeProductSignedError_eq_projected_heathBrown_charts
    kStar (nu := nu) (r := r) (epsilon := epsilon) hb ha hwidth hgap retain cap
  have hProper := eventually_projectedChart_properPower_logAccuracy kStar
    hb ha hwidth hgap hK htheta0 htheta1 retain cap hActive ((5 : ℕ) : ℝ) 1 zero_lt_one
  have hScale : ∀ᶠ N : ℕ in atTop, Real.exp width + 1 ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp width + 1))
  filter_upwards [hIdentity, hProper, hCells, hScale, eventually_one_le_nat_log,
    eventually_ge_atTop (1 : ℕ)] with N hIdentityN hProperN hCellsN hScaleN hLogN hN
  intro hEven
  let X : ℝ := Real.exp width * (N : ℝ)
  let B := Finset.Icc 1 (Nat.ceil X)
  let Q := attachedUpperModuli nu r epsilon retain cap N
  let rho := attachedUpperCoefficient nu r epsilon retain cap N
  let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width
  let J := originalChartBank 2 X
  let L := Real.log (N : ℝ)
  let cell (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) : ℂ :=
    finiteProductSignedError B Q N (fun q => (rho q : ℂ))
      (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
        (projectedChartWeight kStar b kappa width N j) order)
  let residual (j : Fin 2 → ℕ) :=
    finiteProductSignedError B Q N (fun q => (rho q : ℂ))
      (labelledProperPowerResidual 2 N (projectedChartWeight kStar b kappa width N j))
  have hLogPos : 0 < L := zero_lt_one.trans_le hLogN
  have hOrdersCard : Fintype.card (Fin 2 → Fin 3) = 9 := by norm_num [Fintype.card_fun]
  have hChart (j : Fin 2 → ℕ) (hj : j ∈ J) :
      ‖(∑ order : Fin 2 → Fin 3, cell j order) - residual j‖ ≤
        (9 * C + 1) * (N : ℝ) / L ^ (5 : ℕ) := by
    have hOrders : ‖∑ order : Fin 2 → Fin 3, cell j order‖ ≤
        9 * (C * (N : ℝ) / L ^ (5 : ℕ)) := by
      calc
        _ ≤ ∑ order : Fin 2 → Fin 3, ‖cell j order‖ := norm_sum_le _ _
        _ ≤ ∑ _order : Fin 2 → Fin 3, C * (N : ℝ) / L ^ (5 : ℕ) :=
          Finset.sum_le_sum fun order _ => hCellsN hEven j hj order
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, hOrdersCard, nsmul_eq_mul, Nat.cast_ofNat]
    have hRest : ‖residual j‖ ≤ (N : ℝ) / L ^ (5 : ℕ) := by
      simpa only [L, one_mul, Real.rpow_natCast] using hProperN hEven j
    calc
      _ ≤ ‖∑ order : Fin 2 → Fin 3, cell j order‖ + ‖residual j‖ := norm_sub_le _ _
      _ ≤ 9 * (C * (N : ℝ) / L ^ (5 : ℕ)) + (N : ℝ) / L ^ (5 : ℕ) :=
        add_le_add hOrders hRest
      _ = _ := by ring
  have hCard : (J.card : ℝ) ≤ M * L ^ (2 : ℕ) :=
    originalChartBank_card_le_log 2 (Real.exp_pos width) hN hScaleN hLogN
  change (primeProductSignedError 2 N N Q rho V : ℂ) =
    (∑ j ∈ J, ∑ order : Fin 2 → Fin 3, cell j order) - ∑ j ∈ J, residual j at hIdentityN
  change |primeProductSignedError 2 N N Q rho V| ≤ M * (9 * C + 1) * (N : ℝ) / L ^ (3 : ℕ)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hIdentityN, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ J, ‖(∑ order : Fin 2 → Fin 3, cell j order) - residual j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, (9 * C + 1) * (N : ℝ) / L ^ (5 : ℕ) := Finset.sum_le_sum hChart
    _ = (J.card : ℝ) * ((9 * C + 1) * (N : ℝ) / L ^ (5 : ℕ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M * L ^ (2 : ℕ)) * ((9 * C + 1) * (N : ℝ) / L ^ (5 : ℕ)) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by field_simp [hLogPos.ne']

end
end ImbalancedChen.P3BActualSmoothProjectedBudget
