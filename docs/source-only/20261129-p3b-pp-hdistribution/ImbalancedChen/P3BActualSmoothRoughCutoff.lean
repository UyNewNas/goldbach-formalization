import ImbalancedChen.P3BActualSmoothChartPartition
import ImbalancedChen.Part3RoughAuxiliarySWChartBudget
import ImbalancedChen.Part3RoughSlotCharacterLift

/-!
# The original roughness cutoff on actual smooth rank-two charts

The cutoff is fixed by the two original dyadic labels, before selecting
any Heath–Brown order or arithmetic slot. On the prime side the roughness
projection leaves the actual weight and signed kernel unchanged.
-/

namespace ImbalancedChen.P3BActualSmoothRoughCutoff

noncomputable section
open Filter
open scoped BigOperators
open Part3 P4B P3BActualSmoothChartPartition
open Part3.RoughSlotCharacterLift20261026b

/-- The product of the two doubled original dyadic scales. -/
def chartXplus (j : Fin 2 → ℕ) : ℝ :=
  (2 * (2 : ℝ) ^ j 0) * (2 * (2 : ℝ) ^ j 1)

/-- The literal manuscript cutoff. Set `K = 2` for the rank-two family. -/
def chartRoughness (K : ℕ) (j : Fin 2 → ℕ) : ℝ := roughChartCutoff K (chartXplus j)

private theorem nonzero_chart_coordinate_bounds
    {b kappa width : ℝ} {N : ℕ} {j : Fin 2 → ℕ} {t : Fin 2 → Fin (N + 1)}
    (hChart : chartWeight b kappa width N j t ≠ 0) (i : Fin 2) :
    ((t i).val : ℝ) < 2 * (2 : ℝ) ^ j i ∧ (2 : ℝ) ^ j i < 2 * ((t i).val : ℝ) := by
  have hUpper := chartWeight_coordinate_lt_twice_scale hChart i
  unfold chartWeight at hChart
  have hProd := (mul_ne_zero_iff.mp hChart).2
  unfold originalDyadicChartWeight at hProd
  have hWindow := Finset.prod_ne_zero_iff.mp hProd i (Finset.mem_univ i)
  have hWindow' : originalDyadicWindow dyadicCutoff (j i : ℤ) ((t i).val : ℝ) ≠ 0 := by
    simpa only [zero_add] using hWindow
  have hRatio := (originalDyadicWindow_support dyadicCutoff (j i : ℤ) ((t i).val : ℝ)
    (fun s hs => smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hs))
    (fun s hs => smoothGateUpperStep_eq_zero (by norm_num) (by linarith)) hWindow').1
  rw [zpow_natCast] at hRatio
  have hLower := (lt_div_iff₀ (by positivity)).mp hRatio
  exact ⟨hUpper, by linarith only [hLower]⟩

/-- A single threshold precedes both chart labels, both prime coordinates,
and every later use of the projected Heath–Brown expansion. -/
theorem eventually_chartRoughness_lt_active_prime_coordinates
    (K : ℕ) {b kappa width a : ℝ} (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin 2 → ℕ, ∀ t ∈ labelledPrimeTuples 2 N,
      chartWeight b kappa width N j t ≠ 0 →
        ∀ i : Fin 2, chartRoughness K j < ((t i).val : ℝ) := by
  let D : ℝ := 1 + 2 / a
  let C : ℝ := (2 : ℝ) ^ (6 * K + 2) * 16 * Real.exp width
  have hDOne : 1 ≤ D := by
    dsimp only [D]
    linarith only [div_pos (by norm_num : (0 : ℝ) < 2) ha]
  have hD : 2 / a ≤ D := by dsimp only [D]; linarith
  have hLowerScale : ∀ᶠ N : ℕ in atTop, Real.exp (Real.exp D) ≤ (N : ℝ) ^ a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (Real.exp (Real.exp D)))
  have hUpperScale : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using
      (eventually_const_mul_rpow_le_rpow C
        (alpha := 1) (beta := ((2 : ℕ) : ℝ)) (by norm_num))
  filter_upwards [hLowerScale, hUpperScale, eventually_ge_atTop (2 : ℕ)] with N hLowN hHighN hN
  intro j t ht hChart i
  let v := (2 : ℝ) ^ (6 * K + 2) * chartXplus j
  let p := primeTuplePoint N t
  let R (k : Fin 2) : ℝ := (2 : ℝ) ^ j k
  have hp : p ∈ positivePrimeOrthant := primeTuplePoint_mem_positivePrimeOrthant ht
  have hWin (k : Fin 2) : p k < 2 * R k ∧ R k < 2 * p k :=
    nonzero_chart_coordinate_bounds hChart k
  have hV : smoothPrimeVariableProfile b N (manuscriptHalfProductCutoff kappa N) width p ≠ 0 := by
    unfold chartWeight at hChart
    simpa only [p, ← smoothPhysicalPairOuterRamp_eq_primeVariableProfile] using
      (mul_ne_zero_iff.mp hChart).1
  have hPrime := smoothPrimeVariableProfile_nonzero_above_rpow hb ha hN hwidth hgap hp hV
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hProduct := smoothPrimeVariableProfile_nonzero_product_lt_exp_mul_N hNreal hwidth hp hV
  have hXplus : chartXplus j = (2 * R 0) * (2 * R 1) := rfl
  have hRPos (k : Fin 2) : 0 < R k := by dsimp only [R]; positivity
  have hR : 1 ≤ 2 * R 1 := by
    have hOne : 1 ≤ R 1 := by
      dsimp only [R]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith only [hOne]
  have hLower : (N : ℝ) ^ a ≤ v := by
    calc
      _ ≤ 2 * R 0 := ((hPrime 0).trans (hWin 0).1).le
      _ ≤ (2 * R 0) * (2 * R 1) := le_mul_of_one_le_right
        (mul_nonneg (by norm_num) (hRPos 0).le) hR
      _ ≤ v := by
        dsimp only [v]
        rw [hXplus]
        exact le_mul_of_one_le_left (by dsimp only [R]; positivity) (one_le_pow₀ (by norm_num))
  have hUpper : v ≤ C * (N : ℝ) := by
    have hCoord (k : Fin 2) : 2 * R k ≤ 4 * p k := by linarith only [(hWin k).2]
    have hRect : chartXplus j ≤ 16 * (p 0 * p 1) := by
      rw [hXplus]
      calc
        _ ≤ (4 * p 0) * (4 * p 1) :=
          mul_le_mul (hCoord 0) (hCoord 1) (mul_nonneg (by norm_num) (hRPos 1).le)
            (mul_nonneg (by norm_num) (hp 0).le)
        _ = _ := by ring
    calc
      v ≤ (2 : ℝ) ^ (6 * K + 2) * (16 * (p 0 * p 1)) :=
        mul_le_mul_of_nonneg_left hRect (by positivity)
      _ ≤ (2 : ℝ) ^ (6 * K + 2) * (16 * (Real.exp width * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProduct.le (by norm_num))
          (by positivity)
      _ = C * (N : ℝ) := by dsimp only [C]; ring
  have hvLarge := hLowN.trans hLower
  have hvPos : 0 < v := (Real.exp_pos _).trans_le hvLarge
  have hvOne : 1 ≤ v := (Real.one_lt_exp_iff.mpr (Real.exp_pos D)).le.trans hvLarge
  have hLog : Real.exp D ≤ Real.log v := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp D)) hvLarge
  have hLogLog : D ≤ Real.log (Real.log v) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos D) hLog
  let L := Real.log (Real.log v)
  have hLOne : 1 ≤ L := hDOne.trans hLogLog
  have hLPos : 0 < L := zero_lt_one.trans_le hLOne
  have hLCube : L ≤ L ^ (3 : ℕ) := by
    calc
      L = 1 * L := by rw [one_mul]
      _ ≤ L ^ (2 : ℕ) * L := mul_le_mul_of_nonneg_right (one_le_pow₀ hLOne) hLPos.le
      _ = L ^ (3 : ℕ) := (pow_succ L 2).symm
  have hDen : 2 ≤ a * L ^ (3 : ℕ) := by
    simpa only [mul_comm] using (div_le_iff₀ ha).mp (hD.trans (hLogLog.trans hLCube))
  have hExponent : 1 / L ^ (3 : ℕ) ≤ a / 2 := by
    apply (div_le_iff₀ (pow_pos hLPos 3)).mpr
    nlinarith only [hDen]
  change v ^ (1 / L ^ (3 : ℕ)) < p i
  calc
    _ ≤ v ^ (a / 2) := Real.rpow_le_rpow_of_exponent_le hvOne hExponent
    _ ≤ ((N : ℝ) ^ (2 : ℕ)) ^ (a / 2) :=
      Real.rpow_le_rpow hvPos.le (hUpper.trans hHighN) (by positivity)
    _ = (N : ℝ) ^ a := by
      rw [← Real.rpow_natCast (N : ℝ) (2 : ℕ), ← Real.rpow_mul (Nat.cast_nonneg N)]
      congr 1
      rw [Nat.cast_ofNat]
      ring
    _ < p i := hPrime i

/-- The real indicator of the same original small-prime product used by
the rough integer atlas. -/
def roughMask {N : ℕ} (K : ℕ) (j : Fin 2 → ℕ) (t : Fin 2 → Fin (N + 1)) : ℝ :=
  if (labelledProduct t).Coprime (smallProduct (chartRoughness K j)) then 1 else 0

/-- Inserting this auxiliary mask on an actual prime chart is exact for
the same moduli, signed coefficient, and physical residue. -/
theorem eventually_roughMask_preserves_actual_smooth_primeChart_for_moduli
    (K : ℕ) {b kappa width a : ℝ} (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ),
      primeProductSignedError 2 N N Q rho
          (fun t => chartWeight b kappa width N j t * roughMask K j t) =
        primeProductSignedError 2 N N Q rho (chartWeight b kappa width N j) := by
  filter_upwards [eventually_chartRoughness_lt_active_prime_coordinates K hb ha hwidth hgap]
    with N hRough
  intro j Q rho
  have hZ : 0 ≤ chartRoughness K j := by
    unfold chartRoughness roughChartCutoff chartXplus
    positivity
  have hWeights (t) (ht : t ∈ labelledPrimeTuples 2 N) :
      chartWeight b kappa width N j t * roughMask K j t = chartWeight b kappa width N j t := by
    by_cases hZero : chartWeight b kappa width N j t = 0
    · simp only [hZero, zero_mul]
    have hPrimes : ∀ i : Fin 2, Nat.Prime (t i).val := (Finset.mem_filter.mp ht).2
    have hSlots (i : Fin 2) : ((t i).val).Coprime (smallProduct (chartRoughness K j)) := by
      apply (rough_predicate_iff_coprime hZ (t i).val).mp
      intro p hp hdvd
      have he : p = (t i).val := (Nat.dvd_prime_two_le (hPrimes i) hp.two_le).mp hdvd
      simpa only [he] using hRough j t ht hZero i
    have hCoprime : (labelledProduct t).Coprime (smallProduct (chartRoughness K j)) := by
      rw [labelledProduct, Fin.prod_univ_two, Nat.coprime_mul_iff_left]
      exact ⟨hSlots 0, hSlots 1⟩
    simp only [roughMask, if_pos hCoprime, mul_one]
  unfold primeProductSignedError
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  change (chartWeight b kappa width N j t * roughMask K j t) * _ =
    chartWeight b kappa width N j t * _
  rw [hWeights t ht]

theorem eventually_roughMask_preserves_actual_smooth_primeChart
    (K : ℕ) {b kappa nu r epsilon width a : ℝ} (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin 2 → ℕ,
      let Q := attachedUpperModuli nu r epsilon retain cap N
      let rho := attachedUpperCoefficient nu r epsilon retain cap N
      primeProductSignedError 2 N N Q rho
          (fun t => chartWeight b kappa width N j t * roughMask K j t) =
        primeProductSignedError 2 N N Q rho (chartWeight b kappa width N j) := by
  filter_upwards [eventually_roughMask_preserves_actual_smooth_primeChart_for_moduli
    K hb ha hwidth hgap] with N hN
  intro j Q rho
  exact hN j Q rho

end
end ImbalancedChen.P3BActualSmoothRoughCutoff
