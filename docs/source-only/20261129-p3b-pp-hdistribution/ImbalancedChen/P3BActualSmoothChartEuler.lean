import ImbalancedChen.P3BActualSmoothChartPartition
import ImbalancedChen.P4BSmoothPrimeMixedEulerBudget

/-!
# Uniform Euler derivatives for the actual smooth chart weights

Center each logarithmic coordinate at its own dyadic scale. The window
product then becomes a single compactly supported smooth function for
every chart. Its native Fréchet jets are bounded uniformly, and the
actual physical profile supplies the other factor.
-/

namespace ImbalancedChen.P3BActualSmoothChartEuler

noncomputable section
open scoped BigOperators ContDiff
open Set Part3 P4B P3BActualSmoothChartPartition

/-- The two fixed windows in logarithmic coordinates centered at the
dyadic origin. -/
def logWindows (z : Fin 2 → ℝ) : ℝ :=
  ∏ i, originalDyadicWindow dyadicCutoff 0 (Real.exp (z i))

private theorem cutoff_one (s : ℝ) (hs : s ≤ 1) : dyadicCutoff s = 1 :=
  smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hs)

private theorem cutoff_zero (s : ℝ) (hs : 2 ≤ s) : dyadicCutoff s = 0 :=
  smoothGateUpperStep_eq_zero (by norm_num) (by linarith)

private theorem contDiff_logWindows : ContDiff ℝ ∞ logWindows := by
  have hc : ContDiff ℝ ∞ dyadicCutoff :=
    (contDiff_smoothGateUpperStep 1).comp (contDiff_const.sub contDiff_id)
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun z : Fin 2 → ℝ =>
      originalDyadicWindow dyadicCutoff 0 (Real.exp (z i))) :=
    (originalDyadicWindow_contDiff dyadicCutoff hc 0).comp
      (Real.contDiff_exp.comp (contDiff_apply ℝ ℝ i))
  have heq : logWindows = fun z =>
      originalDyadicWindow dyadicCutoff 0 (Real.exp (z 0)) *
        originalDyadicWindow dyadicCutoff 0 (Real.exp (z 1)) := by
    funext z
    exact Fin.prod_univ_two _
  rw [heq]
  exact (h 0).mul (h 1)

private theorem hasCompactSupport_logWindows : HasCompactSupport logWindows := by
  let lo : Fin 2 → ℝ := fun _ => Real.log (1 / 2)
  let hi : Fin 2 → ℝ := fun _ => Real.log 2
  have hsubset : Function.support logWindows ⊆ Icc lo hi := by
    intro z hz
    change logWindows z ≠ 0 at hz
    unfold logWindows at hz
    have hw (i : Fin 2) := originalDyadicWindow_support dyadicCutoff 0
      (Real.exp (z i)) cutoff_one cutoff_zero
      (Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i))
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h : (1 / 2 : ℝ) < Real.exp (z i) := by
        simpa only [zpow_zero, div_one] using (hw i).1
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h |>.le
    · have h : Real.exp (z i) < 2 := by
        simpa only [zpow_zero, div_one] using (hw i).2
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h |>.le
  exact (isCompact_Icc : IsCompact (Icc lo hi)).of_isClosed_subset isClosed_closure
    (closure_minimal hsubset isClosed_Icc)

private theorem exists_logWindows_jet_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin 2 → ℝ, ‖iteratedFDeriv ℝ k logWindows z‖ ≤ C := by
  have hd := hasCompactSupport_logWindows.iteratedFDeriv (𝕜 := ℝ) k
  have hc := contDiff_logWindows.continuous_iteratedFDeriv
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  obtain ⟨B, hB⟩ := hd.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport (iteratedFDeriv ℝ k logWindows)
  · exact (hB z hz).trans (le_max_left _ _)
  · have hzero := image_eq_zero_of_notMem_tsupport hz
    rw [hzero, norm_zero]
    exact le_max_right _ _

private theorem exists_uniform_bounds_upto
    {ι : Type*} (f : ℕ → ι → ℝ)
    (h : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, f j x ≤ C) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ x, f j x ≤ C := by
  induction k with
  | zero =>
    obtain ⟨C, hC, hh⟩ := h 0
    exact ⟨C, hC, fun j hj => by simpa [Nat.eq_zero_of_le_zero hj] using hh⟩
  | succ k ih =>
    obtain ⟨C, hC, hCk⟩ := ih
    obtain ⟨D, _, hD⟩ := h (k + 1)
    refine ⟨max C D, hC.trans (le_max_left _ _), fun j hj x => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact (hCk j (Nat.lt_succ_iff.mp hlt) x).trans (le_max_left _ _)
    · exact (hD x).trans (le_max_right _ _)

/-- The original chart weight in centered logarithmic coordinates. -/
def centeredChart (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ)
    (z : Fin 2 → ℝ) : ℝ :=
  smoothPrimeEulerChart b N (manuscriptHalfProductCutoff kappa N) width
    (fun i => (2 : ℝ) ^ j i) z * logWindows z

/-- At the exact integer tuple the centered chart recovers the same
weight appearing in each Heath–Brown order of the signed identity. -/
theorem centeredChart_eq_chartWeight
    (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ)
    (t : Fin 2 → Fin (N + 1)) (ht : ∀ i, 0 < (t i).val) :
    centeredChart b kappa width N j
        (fun i => Real.log (((t i).val : ℝ) / (2 : ℝ) ^ j i)) =
      chartWeight b kappa width N j t := by
  have hpos (i : Fin 2) : 0 < ((t i).val : ℝ) / (2 : ℝ)^j i :=
    div_pos (by exact_mod_cast ht i) (by positivity)
  have hpoint : (fun i => (2 : ℝ)^j i *
      Real.exp (Real.log (((t i).val : ℝ) / (2 : ℝ)^j i))) = primeTuplePoint N t := by
    funext i
    rw [Real.exp_log (hpos i)]
    change (2 : ℝ)^j i * (((t i).val : ℝ) / (2 : ℝ)^j i) = ((t i).val : ℝ)
    field_simp
  simp only [centeredChart, smoothPrimeEulerChart, hpoint, chartWeight,
    smoothPhysicalPairOuterRamp_eq_primeVariableProfile]
  congr 1
  unfold logWindows originalDyadicChartWeight
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.exp_log (hpos i)]
  simp only [originalDyadicWindow, zpow_zero, div_one, zero_add, zpow_natCast]
  rw [mul_div_assoc]

/-- All mixed derivatives of the actual chart have one common constant
at fixed width, chosen before the target, chart index, and evaluation
point. -/
theorem exists_centeredChart_mixed_budget
    (k : ℕ) (b kappa width : ℝ) (hwidth : 0 < width) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (j : Fin 2 → ℕ) (z : Fin 2 → ℝ),
      ‖iteratedFDeriv ℝ k (centeredChart b kappa width N j) z‖ ≤ C := by
  let f (N : ℕ) (j : Fin 2 → ℕ) :=
    smoothPrimeEulerChart b N (manuscriptHalfProductCutoff kappa N) width
      (fun i => (2 : ℝ)^j i)
  let F (m : ℕ) (x : {N : ℕ // 2 ≤ N} × (Fin 2 → ℕ) × (Fin 2 → ℝ)) :=
    ‖iteratedFDeriv ℝ m (f x.1 x.2.1) x.2.2‖
  obtain ⟨U, hU, hUbound⟩ := exists_uniform_bounds_upto F (by
    intro m
    obtain ⟨D, hD, hbound⟩ :=
      exists_smoothPrimeEulerChart_all_mixed_budget m b width hwidth
    exact ⟨D, hD, fun x =>
      hbound _ x.1.property _ _ _ (fun _ => by positivity)⟩) k
  obtain ⟨V, hV, hVbound⟩ := exists_uniform_bounds_upto
    (fun m z => ‖iteratedFDeriv ℝ m logWindows z‖) exists_logWindows_jet_bound k
  refine ⟨U * V * 2^k, by positivity, fun N hN j z => ?_⟩
  have hsmooth : ContDiff ℝ ∞ (f N j) := by
    have hpos : (fun i => (2 : ℝ)^j i) ∈ positivePrimeOrthant := fun _ => by positivity
    have hEq : f N j = fun w => smoothPhysicalProfile b N
        (manuscriptHalfProductCutoff kappa N) width
        (primeEulerLogAffine N (fun i => (2 : ℝ)^j i) w) := by
      funext w
      exact smoothPrimeEulerChart_eq_physicalProfile b N _ width hpos w
    rw [hEq]
    apply (contDiff_smoothPhysicalProfile b N _ width).comp
    exact contDiff_const.add (contDiff_id.const_smul _)
  have hf (m : ℕ) (hm : m ≤ k) :
      ‖iteratedFDeriv ℝ m (f N j) z‖ ≤ U * (1 : ℝ)^m := by
    simpa only [one_pow, mul_one] using hUbound m hm (⟨N, hN⟩, j, z)
  have hg (m : ℕ) (hm : m ≤ k) :
      ‖iteratedFDeriv ℝ m logWindows z‖ ≤ V * (1 : ℝ)^m := by
    simpa only [one_pow, mul_one] using hVbound m hm z
  change ‖iteratedFDeriv ℝ k (fun w => f N j w * logWindows w) z‖ ≤ _
  simpa only [mul_one] using
    norm_iteratedFDeriv_two_product_le k (f N j) logWindows hsmooth contDiff_logWindows
      z 1 U V zero_le_one hU hV hf hg

end
end ImbalancedChen.P3BActualSmoothChartEuler
