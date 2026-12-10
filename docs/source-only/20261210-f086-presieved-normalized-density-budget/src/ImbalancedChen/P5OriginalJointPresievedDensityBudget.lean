import ImbalancedChen.P5OriginalJointCommonBetaEndpointBudget
import ImbalancedChen.P5ZU1011OriginalSixteenJointNearCapModulusConvolution
import ImbalancedChen.ActualPrimeBoxMass

/-! F086 S1. Choose the SAME actual common beta parameter for count/HB
and density. Pay the original rowwise comparison by the actual four-prime
reciprocal-totient box mass. Use the historical native row formula and exact pushforward directly,
not an equality of the two coefficients. This is a one-sided main-term
comparison; it does not control the signed PP error or its wall reserve. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedDensityBudget

noncomputable section
open Classical Filter Topology
open scoped BigOperators
open U11Integral U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenJointNearCapCompiler
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011OriginalFifteenJointNativeRows U1011OriginalSixteenArithmeticEligibility
open P5U1011JointOverlap
open OriginalCommonBetaActualParameters OriginalJointPresievedCompiler
open OriginalJointCommonBetaEndpointBudget OriginalAllSixteenPresievedEndpointGates

theorem exists_actual_presieved_normalized_density_upper
    (n : ℕ) (eta : ℚ) (heta : 0 < eta) (nu reserve : ℝ)
    (hnu : 0 < nu) (hr : 0 < reserve) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < epsilonBudget n eta nu ∧
      nu * epsilon < endpointTau n eta / 2 ∧
      ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
        jointDensity n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
          ((N : ℝ) ^ (nu * epsilon)) E * Real.log (N : ℝ) / singularSeries N ≤
          physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) *
            Real.log (N : ℝ) / singularSeries N + reserve := by
  let L : ℝ := ∏ i : Fin 4, Real.log ((59 / 250 : ℝ) / (417 / 5000 : ℝ))
  let M : ℝ := |L| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hLM : L < M := by dsimp [M]; linarith only [le_abs_self L]
  have hmass : ∀ᶠ N : ℕ in atTop,
      actualPrimeBoxMass N (fun _ : Fin 4 => (417 / 5000 : ℝ))
        (fun _ => (59 / 250 : ℝ)) < M :=
    (tendsto_actualPrimeBoxMass (fun _ : Fin 4 => (417 / 5000 : ℝ))
      (fun _ => (59 / 250 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)).eventually
        (gt_mem_nhds hLM)
  obtain ⟨epsilon,he,hbudget,hEnd,N0,hN0,hmodel⟩ :=
    exists_original_joint_common_beta_model_with_endpoint_budget n eta heta nu (reserve/M)
      hnu (div_pos hr hM)
  refine ⟨epsilon,he,hbudget,hEnd,?_⟩
  filter_upwards [eventually_ge_atTop N0, hmass] with N hN hmassN
  intro hEven E
  have h1 : 1 < N := by omega
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast h1)
  have hS : 0 < singularSeries N := singularSeries_pos N
  have hD := (hmodel N hN hEven E).2.2.1
  dsimp only at hD
  have hslots (t : Four) (ht : t ∈ ordinaryTuples n N E) :
      slots t ∈ actualPrimeBoxTuples N (fun _ : Fin 4 => (417 / 5000 : ℝ))
        (fun _ => (59 / 250 : ℝ)) := by
    have hs := (Finset.mem_filter.mp ht).1
    apply (mem_actualPrimeBoxTuples_log_iff h1 _ _ (slots t)).mpr
    refine ⟨?_, ?_⟩
    · intro i
      have hc := (mem_chenAdditivePrimeCarrier.mp (slots_carrier hs i)).2
      exact ⟨hc.1, hc.1.coprime_iff_not_dvd.mp hc.2⟩
    · simpa only [coordinates, U1011OriginalFifteenNativeGridCells.cube,
        U1011OriginalFifteenNativeGridCells.lower,
        U1011OriginalFifteenNativeGridCells.upper, Rat.cast_div, Rat.cast_ofNat] using
        joint_coordinates_cube h1 hs
  have hrow (t : Four) (ht : t ∈ ordinaryTuples n N E) :
      (∑ d ∈ support n N eta t, coefficient n N eta t d *
        (1 / (Nat.totient (fullPrefix t * d) : ℝ))) =
      (1 / (Nat.totient (fullPrefix t) : ℝ)) *
        actualSmallRosserPlusDensity N (Nat.ceil (Z n N eta t))
          (Z n N eta t) (D n N eta t) := by
    have hs := (Finset.mem_filter.mp ht).1
    have hz : Z n N eta t ≤ (slots t 3 : ℝ) := (compiled_legality h1 heta ht).2.2.1
    have hb := fullPrefix_coprime_lowered_sieve hs hz
    simp only [actualSmallRosserPlusDensity, reciprocalTotientDensity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd : d ∣ sieveProduct N (Nat.ceil (Z n N eta t)) := by
      have hd' := (Nat.mem_divisors.mp hd).1
      rwa [currentChen_actualSmallPrimeProduct_eq_sieveProduct N _ _ (Nat.le_ceil _)] at hd'
    have hcop := chenQuotient_allowed_coprime hb hdvd
    change coefficient n N eta t d * (1 / (Nat.totient (fullPrefix t * d) : ℝ)) =
      (1 / (Nat.totient (fullPrefix t) : ℝ)) *
        (coefficient n N eta t d / (Nat.totient d : ℝ))
    rw [Nat.totient_mul hcop, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  have hnative : (∑ t ∈ ordinaryTuples n N E,
      (1 / (Nat.totient (fullPrefix t) : ℝ)) *
        actualSmallRosserPlusDensity N (Nat.ceil (Z n N eta t))
          (Z n N eta t) (D n N eta t)) =
      physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) := by
    have hp := exact_pushforward n N eta E (fun q => 1 / (Nat.totient q : ℝ))
    have heq : (∑ q ∈ modulusSupport n N eta E, sigma n N eta E q *
        (1 / (Nat.totient q : ℝ))) =
        physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) := by
      simp only [physicalDensitySum, div_eq_mul_inv, one_mul]
    rw [heq] at hp
    rw [hp]
    apply Finset.sum_congr rfl
    intro t ht
    exact (hrow t ht).symm
  have hharm : (∑ t ∈ ordinaryTuples n N E, 1 / (Nat.totient (fullPrefix t) : ℝ)) ≤
      actualPrimeBoxMass N (fun _ : Fin 4 => (417 / 5000 : ℝ))
        (fun _ => (59 / 250 : ℝ)) := by
    let T := ordinaryTuples n N E
    let wt : (Fin 4 → ℕ) → ℝ := fun p => ∏ i, 1 / ((p i : ℝ) - 1)
    have hsub : T.image slots ⊆ actualPrimeBoxTuples N
        (fun _ : Fin 4 => (417 / 5000 : ℝ)) (fun _ => (59 / 250 : ℝ)) := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      exact hslots t ht
    have hinj : Function.Injective slots := by
      intro t u hu
      rcases t with ⟨⟨a,b⟩,⟨c,d⟩⟩
      rcases u with ⟨⟨a',b'⟩,⟨c',d'⟩⟩
      have h0 := congrFun hu (0 : Fin 4)
      have h1' := congrFun hu (1 : Fin 4)
      have h2 := congrFun hu (2 : Fin 4)
      have h3 := congrFun hu (3 : Fin 4)
      simp [slots] at h0 h1' h2 h3
      simp [h0,h1',h2,h3]
    calc
      _ = ∑ t ∈ T, wt (slots t) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact actualPrimeBoxTuple_reciprocalTotient (hslots t ht)
          (slots_strictAnti (Finset.mem_filter.mp ht).1).injective
      _ = ∑ p ∈ T.image slots, wt p := by
        rw [Finset.sum_image (fun x hx y hy h => hinj h)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp _ => actualPrimeBoxWeight_nonneg hp)
  rw [hnative] at hD
  let H := ∑ t ∈ ordinaryTuples n N E, 1 / (Nat.totient (fullPrefix t) : ℝ)
  change jointDensity n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
    ((N : ℝ) ^ (nu * epsilon)) E ≤
      physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) +
        ((reserve/M)*singularSeries N/Real.log (N : ℝ))*H at hD
  have hmul := mul_le_mul_of_nonneg_right hD (div_nonneg hlog.le hS.le)
  have hpay : (reserve/M)*H ≤ reserve := by
    have hb : H ≤ M := hharm.trans hmassN.le
    calc
      _ ≤ (reserve/M)*M := mul_le_mul_of_nonneg_left hb (div_nonneg hr.le hM.le)
      _ = reserve := by field_simp
  have hnorm :
      ((reserve/M)*singularSeries N/Real.log (N : ℝ))*H *
        (Real.log (N : ℝ)/singularSeries N) = (reserve/M)*H := by
    field_simp [hlog.ne', hS.ne']
  rw [add_mul, hnorm] at hmul
  simpa only [mul_div_assoc] using hmul.trans (add_le_add_left hpay _)

end
end ImbalancedChen.P5Z.OriginalJointPresievedDensityBudget
