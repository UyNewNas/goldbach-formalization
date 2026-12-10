import ImbalancedChen.P5OriginalJointCommonBetaEndpointBudget
import ImbalancedChen.P5ZU1011SameRhoDensityErrorZero

/-! F086 S1. Choose the SAME actual common beta parameter for count/HB
and density. Pay the original rowwise comparison by the actual four-prime
reciprocal-totient box mass. Reuse the native normalized density supplier,
not an equality of the two coefficients. This is a one-sided main-term
comparison; it does not control the signed PP error or its wall reserve. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedDensityBudget

noncomputable section
open Classical Filter Topology
open scoped BigOperators
open U11Integral U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenJointNearCapCompiler
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011SameRhoNativePrimeBoxDensity U1011SameRhoDensityErrorZero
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
          normalizedPhysicalDensity n N eta E + reserve := by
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
  have hfilter : ordinaryTuples n N E =
      (P5U1011JointOverlap.jointSelector N E).filter (ordinaryKeep n N) := rfl
  have hnative : (∑ t ∈ ordinaryTuples n N E,
      (1 / (Nat.totient (fullPrefix t) : ℝ)) *
        actualSmallRosserPlusDensity N (Nat.ceil (Z n N eta t))
          (Z n N eta t) (D n N eta t)) =
      physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) := by
    rw [physicalDensity_eq_actual_native_harmonic h1 heta E,
      JointNearCapPrimeReserve.jointMass, ← Finset.sum_filter, ← hfilter]
    apply Finset.sum_congr rfl
    intro t ht
    rw [ownerDensity_at_native_tuple]
    ring
  have hharm : (∑ t ∈ ordinaryTuples n N E, 1 / (Nat.totient (fullPrefix t) : ℝ)) ≤
      actualPrimeBoxMass N (fun _ : Fin 4 => (417 / 5000 : ℝ))
        (fun _ => (59 / 250 : ℝ)) := by
    have hsum : (∑ t ∈ ordinaryTuples n N E, 1 / (Nat.totient (fullPrefix t) : ℝ)) =
      JointNearCapPrimeReserve.jointMass N E (ordinaryKeep n N) (fun _ => 1) := by
      rw [hfilter, JointNearCapPrimeReserve.jointMass, Finset.sum_filter]
    rw [hsum, JointNearCapPrimeReserve.jointMass_eq_box h1]
    change (∑ q ∈ BufferedPrimeErrorPayment.tuples N,
      if JointNearCapPrimeReserve.jointKept N E (ordinaryKeep n N) q then
        BufferedPrimeErrorPayment.weight q * 1 else 0) ≤
      ∑ q ∈ BufferedPrimeErrorPayment.tuples N, BufferedPrimeErrorPayment.weight q
    apply Finset.sum_le_sum
    intro q hq
    have hw : 0 ≤ BufferedPrimeErrorPayment.weight q := actualPrimeBoxWeight_nonneg hq
    split_ifs <;> simp_all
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
  unfold normalizedPhysicalDensity
  simpa only [mul_div_assoc] using hmul.trans (add_le_add_left hpay _)

end
end ImbalancedChen.P5Z.OriginalJointPresievedDensityBudget
