import ImbalancedChen.P3BActualSmoothReciprocalLogChart

/-!
# Uniform jets with the two actual group denominators

The inverse base logarithms vary in a fixed compact interval. Bound the
joint multiplier jets on the product of this interval and the centered
box, then restrict to each parameter slice. Away from the box all
derivatives of the actual profile vanish.
-/

namespace ImbalancedChen.P3BActualSmoothReciprocalLogJets

noncomputable section
open scoped BigOperators ContDiff Pointwise
open Filter Set Part3 P4B P3BActualSmoothChartPartition
open P3BActualSmoothChartEuler P3BActualSmoothReciprocalLogChart

private abbrev Coordinates := Fin 2 → ℝ

private def parameterBox : Set Coordinates := Icc 0 (fun _ => (1 / 2 : ℝ))

private def jointMultiplier (p : Coordinates × Coordinates) : ℝ :=
  (p.1 0 * safeReciprocal (1 + p.1 0 * p.2 0)) *
    (p.1 1 * safeReciprocal (1 + p.1 1 * p.2 1))

private theorem contDiff_jointMultiplier : ContDiff ℝ ∞ jointMultiplier := by
  have h (i : Fin 2) : ContDiff ℝ ∞
      (fun p : Coordinates × Coordinates => p.1 i * safeReciprocal (1 + p.1 i * p.2 i)) := by
    have h₁ : ContDiff ℝ ∞ (fun p : Coordinates × Coordinates => p.1 i) :=
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    have h₂ : ContDiff ℝ ∞ (fun p : Coordinates × Coordinates => p.2 i) :=
      (contDiff_apply ℝ ℝ i).comp contDiff_snd
    exact h₁.mul (contDiff_safeReciprocal.comp (contDiff_const.add (h₁.mul h₂)))
  exact (h 0).mul (h 1)

private theorem norm_multiplier_slice_jet_le (k : ℕ) (theta z : Coordinates) :
    ‖iteratedFDeriv ℝ k (fun w => jointMultiplier (theta, w)) z‖ ≤
      ‖iteratedFDeriv ℝ k jointMultiplier (theta, z)‖ := by
  let L := ContinuousLinearMap.inr ℝ Coordinates Coordinates
  let f (p : Coordinates × Coordinates) := jointMultiplier ((theta, 0) + p)
  have hf : ContDiff ℝ ∞ f :=
    contDiff_jointMultiplier.comp (contDiff_const.add contDiff_id)
  have heq : (fun w => jointMultiplier (theta, w)) = f ∘ L := by
    funext w
    simp [f, L]
  have hLn : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Coordinates Coordinates
  rw [heq, L.iteratedFDeriv_comp_right hf z
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))]
  change ‖(iteratedFDeriv ℝ k (fun p => jointMultiplier ((theta, 0) + p))
    (L z)).compContinuousLinearMap (fun _ => L)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  have hPoint : (theta, (0 : Coordinates)) + L z = (theta, z) := by simp [L]
  rw [hPoint]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k jointMultiplier (theta, z)‖ * ∏ _ : Fin k, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ _ := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k) (norm_nonneg L) hLn)
          (norm_nonneg (iteratedFDeriv ℝ k jointMultiplier (theta, z)))

private theorem exists_slice_jet_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ theta ∈ parameterBox, ∀ z ∈ centeredBox,
      ‖iteratedFDeriv ℝ k (fun w => jointMultiplier (theta, w)) z‖ ≤ C := by
  have hc : Continuous (iteratedFDeriv ℝ k jointMultiplier) :=
    contDiff_jointMultiplier.continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  have hK : IsCompact (parameterBox ×ˢ centeredBox) := isCompact_Icc.prod isCompact_centeredBox
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun theta htheta z hz => ?_⟩
  exact (norm_multiplier_slice_jet_le k theta z).trans
    ((hC (theta, z) ⟨htheta, hz⟩).trans (le_max_left _ _))

/-- At every fixed order and positive width the jet constant precedes
the target, large dyadic indices, and logarithmic evaluation point. -/
theorem exists_centeredReciprocalLogChart_mixed_budget
    (k : ℕ) (b kappa width : ℝ) (hwidth : 0 < width) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (j : Fin 2 → ℕ),
      (∀ i, 2 ≤ Real.log ((2 : ℝ) ^ j i)) → ∀ z : Coordinates,
      ‖iteratedFDeriv ℝ k (centeredReciprocalLogChart b kappa width N j) z‖ ≤ C := by
  classical
  choose C hC hChart using fun m => exists_centeredChart_mixed_budget m b kappa width hwidth
  choose D hD hMultiplier using exists_slice_jet_bound
  let C' := ∑ m ∈ Finset.range (k + 1), C m
  let D' := ∑ m ∈ Finset.range (k + 1), D m
  have hC' : 0 ≤ C' := Finset.sum_nonneg fun m _ => hC m
  have hD' : 0 ≤ D' := Finset.sum_nonneg fun m _ => hD m
  refine ⟨C' * D' * 2^k, by positivity, fun N hN j hj z => ?_⟩
  by_cases hz : z ∈ centeredBox
  · let theta : Coordinates := fun i => (Real.log ((2 : ℝ) ^ j i))⁻¹
    have htheta : theta ∈ parameterBox := by
      refine ⟨fun i => inv_nonneg.mpr (by linarith [hj i]), fun i => ?_⟩
      change (Real.log ((2 : ℝ) ^ j i))⁻¹ ≤ 1 / 2
      have hpos : 0 < Real.log ((2 : ℝ) ^ j i) := by linarith [hj i]
      simpa only [one_div] using (inv_le_inv₀ hpos (by norm_num)).mpr (hj i)
    let g (w : Coordinates) := jointMultiplier (theta, w)
    have hg : ContDiff ℝ ∞ g := contDiff_jointMultiplier.comp (contDiff_const.prodMk contDiff_id)
    have hf : ContDiff ℝ ∞ (centeredChart b kappa width N j) :=
      contDiff_centeredChart b kappa width N j
    have hleft (m : ℕ) (hm : m ≤ k) :
        ‖iteratedFDeriv ℝ m (centeredChart b kappa width N j) z‖ ≤ C' * (1 : ℝ)^m := by
      simp only [one_pow, mul_one]
      exact (hChart m N hN j z).trans
        (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm)))
    have hright (m : ℕ) (hm : m ≤ k) :
        ‖iteratedFDeriv ℝ m g z‖ ≤ D' * (1 : ℝ)^m := by
      simp only [one_pow, mul_one]
      exact (hMultiplier m theta htheta z hz).trans
        (Finset.single_le_sum (fun a _ => hD a) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm)))
    change ‖iteratedFDeriv ℝ k (fun w => centeredChart b kappa width N j w * g w) z‖ ≤ _
    simpa only [mul_one] using
      norm_iteratedFDeriv_two_product_le k (centeredChart b kappa width N j) g hf hg
        z 1 C' D' zero_le_one hC' hD' hleft hright
  · have hz' : z ∉ tsupport (iteratedFDeriv ℝ k (centeredReciprocalLogChart b kappa width N j)) :=
      fun h => hz (tsupport_centeredReciprocalLogChart_subset_centeredBox b kappa width N j
        (tsupport_iteratedFDeriv_subset k h))
    rw [image_eq_zero_of_notMem_tsupport hz', norm_zero]
    positivity

/-- The exact reciprocal plateau holds uniformly on all nonzero integer
chart weights, with the same fixed physical roughness gap. -/
theorem eventually_active_chart_logScale_ge_two
    {b kappa width a : ℝ} (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (t : Fin 2 → Fin (N + 1)),
      chartWeight b kappa width N j t ≠ 0 →
        (∀ i, 0 < (t i).val) ∧ (∀ i, 2 ≤ Real.log ((2 : ℝ) ^ j i)) := by
  have hScale : ∀ᶠ N : ℕ in atTop, (2 : ℝ) * Real.exp 2 ≤ (N : ℝ) ^ a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 * Real.exp 2))
  filter_upwards [hScale, eventually_ge_atTop (2 : ℕ)] with N hAll hN
  intro j t ht
  have hp (i : Fin 2) : 0 < (t i).val := by
    by_contra! h
    have hZero : (t i).val = 0 := Nat.eq_zero_of_le_zero h
    have hWindowProd := (mul_ne_zero_iff.mp ht).2
    unfold originalDyadicChartWeight at hWindowProd
    have hWindow := Finset.prod_ne_zero_iff.mp hWindowProd i (Finset.mem_univ i)
    simp [originalDyadicWindow, hZero] at hWindow
  have hOrth : primeTuplePoint N t ∈ positivePrimeOrthant := by
    intro i
    change (0 : ℝ) < ((t i).val : ℝ)
    exact_mod_cast hp i
  have hProfile : smoothPrimeVariableProfile b N (manuscriptHalfProductCutoff kappa N)
      width (primeTuplePoint N t) ≠ 0 := by
    simpa only [← smoothPhysicalPairOuterRamp_eq_primeVariableProfile] using
      (mul_ne_zero_iff.mp ht).1
  have hRough := smoothPrimeVariableProfile_nonzero_above_rpow hb ha hN hwidth hgap hOrth hProfile
  refine ⟨hp, fun i => ?_⟩
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  have hUpper := chartWeight_coordinate_lt_twice_scale ht i
  have hLower : (N : ℝ)^a < ((t i).val : ℝ) := hRough i
  linarith only [hAll, hLower, hUpper]

end
end ImbalancedChen.P3BActualSmoothReciprocalLogJets
