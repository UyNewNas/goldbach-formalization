import ImbalancedChen.P3BM001ActualCrossPoisson
import ImbalancedChen.P3BM001LiteralLambdaSharp
import ImbalancedChen.Part3E1MediumPhysical

/-!
Specialize the existing Gevrey one-congruence estimate to the original
half-open dyadic Lambda block. The closed dyadic consumer only sees its
active rough labels. Its Fourier window is uniform over this block.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators FourierTransform SchwartzMap

private def crossActiveRough (a : MediumAtom) (j k d : ℕ) : Finset ℕ :=
  if d ∈ dyadicCarrier j then
    (dyadicCarrier k).filter (fun r => actualDispersionLambda a d r ≠ 0)
  else ∅

private theorem cross_mem_activeRough {a : MediumAtom} {j k d r : ℕ}
    (h : r ∈ crossActiveRough a j k d) :
    d ∈ dyadicCarrier j ∧ r ∈ dyadicCarrier k ∧ actualDispersionLambda a d r ≠ 0 := by
  by_cases hd : d ∈ dyadicCarrier j
  · exact ⟨hd, mem_filter.mp (by simpa only [crossActiveRough, if_pos hd] using h)⟩
  · simp only [crossActiveRough, if_neg hd, notMem_empty] at h

private theorem cross_dyadic_subset_factor (j : ℕ) :
    dyadicCarrier j ⊆ factorCarrier ((2 : ℝ)^j) := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := dyadicCarrier_real_bounds hn
  rw [pow_succ] at hhi
  exact mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor (by linarith)⟩

private theorem cross_active_factor_product_le (a : MediumAtom) (d r : ℕ)
    (hQ₂ : 1 ≤ a.Q2) (hQ₃ : 1 ≤ a.Q3) (hactive : actualDispersionLambda a d r ≠ 0) :
    (d : ℝ) * r ≤ 4 * a.Q2 * a.Q3 := by
  obtain ⟨p, hp, w, hw, _, _, _, _, h₂, h₃⟩ :=
    literalLambda_nonzero_factors a _ _ _ _ d r hactive
  have hprod : (w.1 * p.1) * (w.2 * p.2) = d * r := by
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, ← (Nat.mem_divisorsAntidiagonal.mp hw).1]
    ac_rfl
  have hb₂ := (e1FactorCarrier_bounds (zero_le_one.trans hQ₂) h₂).2
  have hb₃ := (e1FactorCarrier_bounds (zero_le_one.trans hQ₃) h₃).2
  calc
    (d : ℝ) * r = ((w.1 * p.1 : ℕ) : ℝ) * ((w.2 * p.2 : ℕ) : ℝ) := by
      exact_mod_cast hprod.symm
    _ ≤ (2 * a.Q2) * (2 * a.Q3) := mul_le_mul hb₂ hb₃ (by positivity) (by positivity)
    _ = _ := by ring

private theorem cross_actualLambda_sharp (a : MediumAtom) (d r : ℕ)
    (hQ₂ : 1 ≤ a.Q2) (hQ₃ : 1 ≤ a.Q3)
    (h₂ : ∀ n ∈ factorCarrier a.Q2, ‖a.gamma2 n‖ ≤ 1)
    (h₃ : ∀ n ∈ factorCarrier a.Q3, ‖a.gamma3 n‖ ≤ 1) :
    ‖actualDispersionLambda a d r‖ ≤ ((d * r).divisors.card : ℝ) := by
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  exact literalLambda_norm_le_tau_product a z _ _ _ _ d r hQ₂ hQ₃
    (fun _ hn => actualSmoothSupport_isSmooth z y a.Q2 hn)
    (fun _ hn => actualSmoothSupport_isSmooth z y a.Q3 hn)
    (fun _ hn => actualRoughSupport_isRough z a.Q2 hn)
    (fun _ hn => actualRoughSupport_isRough z a.Q3 hn) h₂ h₃

private theorem cross_filter_rough_sum (R N : Finset ℕ) (lam : ℕ → ℂ)
    (F : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hF : ∀ n s n' r, lam r = 0 ∨ lam s = 0 → F n s n' r = 0) :
    (∑ n ∈ N, ∑ s ∈ R.filter (fun r => lam r ≠ 0),
      ∑ n' ∈ N, ∑ r ∈ R.filter (fun r => lam r ≠ 0), F n s n' r) =
    ∑ n ∈ N, ∑ s ∈ R, ∑ n' ∈ N, ∑ r ∈ R, F n s n' r := by
  have hfilter {r : ℕ} (hr : r ∈ R) (hnot : r ∉ R.filter (fun r => lam r ≠ 0)) :
      lam r = 0 := by
    by_contra hne
    exact hnot (mem_filter.mpr ⟨hr, hne⟩)
  have hrSum (n s n' : ℕ) :
      (∑ r ∈ R.filter (fun r => lam r ≠ 0), F n s n' r) = ∑ r ∈ R, F n s n' r :=
    sum_subset (filter_subset _ _) (fun r hr hnot => hF n s n' r (Or.inl (hfilter hr hnot)))
  simp_rw [hrSum]
  apply sum_congr rfl
  intro n _
  apply sum_subset (filter_subset _ _)
  intro s hs hnot
  exact sum_eq_zero (fun n' _ => sum_eq_zero (fun r _ =>
    hF n s n' r (Or.inr (hfilter hs hnot))))

private theorem cross_active_sum (a : MediumAtom) (j k : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)
    (hF : ∀ d q n s n' r, actualDispersionLambda a d r = 0 ∨
        actualDispersionLambda a d s = 0 → F d q n s n' r = 0) :
    (∑ d ∈ factorCarrier ((2 : ℝ)^j),
      ∑ q ∈ E1Finite.primitive a.residue (smoothMajorantCarrier a.Q1),
      ∑ n ∈ a.alphaCarrier, ∑ s ∈ crossActiveRough a j k d,
      ∑ n' ∈ a.alphaCarrier, ∑ r ∈ crossActiveRough a j k d, F d q n s n' r) =
    ∑ d ∈ dyadicCarrier j,
      ∑ q ∈ E1Finite.primitive a.residue (smoothMajorantCarrier a.Q1),
      ∑ n ∈ a.alphaCarrier, ∑ s ∈ dyadicCarrier k,
      ∑ n' ∈ a.alphaCarrier, ∑ r ∈ dyadicCarrier k, F d q n s n' r := by
  calc
    _ = ∑ d ∈ dyadicCarrier j,
        ∑ q ∈ E1Finite.primitive a.residue (smoothMajorantCarrier a.Q1),
        ∑ n ∈ a.alphaCarrier, ∑ s ∈ crossActiveRough a j k d,
        ∑ n' ∈ a.alphaCarrier, ∑ r ∈ crossActiveRough a j k d, F d q n s n' r := by
      symm
      apply sum_subset (cross_dyadic_subset_factor j)
      intro d _ hd
      simp only [crossActiveRough, if_neg hd, sum_empty, sum_const_zero]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro q _
      simpa only [crossActiveRough, if_pos hd] using
        cross_filter_rough_sum (dyadicCarrier k) a.alphaCarrier
          (actualDispersionLambda a d) (F d q) (hF d q)

private theorem cross_active_physical_eq (a : MediumAtom) (j k : ℕ) :
    (∑ d ∈ factorCarrier ((2 : ℝ)^j), E1Finite.physicalSameCutoffS2FixedD
      (smoothMajorantCarrier a.Q1) (crossActiveRough a j k d) a.alphaCarrier d a.residue a.V
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) =
    ∑ d ∈ dyadicCarrier j, E1Finite.physicalSameCutoffS2FixedD
      (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha := by
  unfold E1Finite.physicalSameCutoffS2FixedD
  apply cross_active_sum a j k
  intro d q n s n' r h
  rcases h with h | h <;> simp [E1Finite.physicalSameCutoffS2Fibre, h]

private theorem cross_active_zero_eq (a : MediumAtom) (j k : ℕ) :
    (∑ d ∈ factorCarrier ((2 : ℝ)^j), E1Finite.physicalSameCutoffS2ZeroFixedD
      (smoothMajorantCarrier a.Q1) (crossActiveRough a j k d) a.alphaCarrier d a.residue a.V
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) =
    ∑ d ∈ dyadicCarrier j, E1Finite.physicalSameCutoffS2ZeroFixedD
      (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha := by
  unfold E1Finite.physicalSameCutoffS2ZeroFixedD
  apply cross_active_sum a j k
  intro d q n s n' r h
  rcases h with h | h <;> simp [h]

/-- The signed nonzero Gevrey Fourier block of the original S2' has the
manuscript power saving on the actual half-open dyadic carriers. -/
theorem exists_actualCross_nonzero_power_saving {sigma c0 : ℝ}
    (hsigma : 0 < sigma) (hsigmaSmall : sigma < 1 / 100) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ (B : ℕ) (kappa : ℝ) (a : MediumAtom),
      MediumAdmissible B sigma kappa c0 a → X₀ ≤ a.scale → ∀ j k : ℕ,
      ‖∑ d ∈ dyadicCarrier j, E1Finite.sameCutoffFullS2FixedD
        (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
        (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha‖ /
          a.V ≤ C * (a.U ^ 2 / ((2 : ℝ)^j * a.Q1)) * a.scale ^ (-sigma / 2) := by
  obtain ⟨C, hC, X₀, h⟩ := exists_physicalS2_medium_gevreyWindow
    hsigma (by linarith : sigma ≤ 2) hc0 (by norm_num : (0 : ℝ) ≤ 10)
  refine ⟨C, hC, X₀, fun B kappa a hAdm hX j k => ?_⟩
  have hAdm' := hAdm
  obtain ⟨hU, hV, hQ₁, hQ₂, hQ₃, _, _, _, _, _, _, _, _, _, _, _, h₂, h₃⟩ := hAdm'
  have hx : 1 ≤ a.scale := by
    unfold MediumAtom.scale
    exact one_le_mul_of_one_le_of_one_le hU hV
  have hxpos := zero_lt_one.trans_le hx
  let D := (2 : ℝ)^j
  let T := (2 : ℝ)^k
  let H := 10 * Real.log a.scale ^ 5 * (D * a.Q1 * T / a.V)
  let Q := smoothMajorantCarrier a.Q1
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hlog : 0 ≤ Real.log a.scale := Real.log_nonneg hx
  rw [← actualDyadicCrossSum_restored_sub_zero_eq_full hAdm,
    actualDyadicCrossSum_restored_eq_physicalSameCutoffS2,
    ← cross_active_physical_eq a j k, ← cross_active_zero_eq a j k]
  by_cases hocc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k, actualDispersionLambda a d r ≠ 0
  · have hDsmall : D ≤ (a.scale ^ (1 / Real.log (Real.log a.scale)))^2 :=
      (actualBlock_scale_bounds a _ _ j k hQ₂ hQ₃ hocc).1
    have hR d (_hd : d ∈ factorCarrier D) (hR : (crossActiveRough a j k d).Nonempty) :
        1 ≤ T ∧ (d : ℝ) * T ≤ 4 * a.Q2 * a.Q3 ∧
          crossActiveRough a j k d ⊆ factorCarrier T := by
      obtain ⟨r, hr⟩ := hR
      obtain ⟨_, hrk, hrΛ⟩ := cross_mem_activeRough hr
      refine ⟨hT, ?_, fun s hs => cross_dyadic_subset_factor k (cross_mem_activeRough hs).2.1⟩
      exact (mul_le_mul_of_nonneg_left (dyadicCarrier_real_bounds hrk).1 (by positivity)).trans
        (cross_active_factor_product_le a d r hQ₂ hQ₃ hrΛ)
    have hH : 0 ≤ H := by
      dsimp only [H]
      positivity
    exact h B kappa a hAdm hX D hD hDsmall Q (fun _ => T) (fun _ => H)
      (crossActiveRough a j k) (actualDispersionLambda a) hR
      (fun _ _ => ⟨hH, le_rfl, le_rfl⟩)
      (fun d _ r _ => cross_actualLambda_sharp a d r hQ₂ hQ₃
        (fun _ hn => (h₂ _ hn).1) (fun _ hn => (h₃ _ hn).1))
      (fun d _ r _ hr => mediumAdmissible_literalLambda_coprime hAdm _ _ _ _ d r hr)
  · have hEmpty (d : ℕ) : crossActiveRough a j k d = ∅ := by
      ext r
      constructor
      · intro hr
        obtain ⟨hd, hrk, hrΛ⟩ := cross_mem_activeRough hr
        exact (hocc ⟨d, hd, r, hrk, hrΛ⟩).elim
      · simp
    simp only [hEmpty, E1Finite.physicalSameCutoffS2FixedD,
      E1Finite.physicalSameCutoffS2ZeroFixedD, sum_empty, sum_const_zero, sub_self, norm_zero, zero_div]
    positivity

/-- The physical signed retained E1 term, with the external V removed.
The integer window includes both signs and its zero value vanishes by
`retainedS2Mode`. The inverse-residue phase stays inside each actual fibre. -/
def actualDyadicRetainedCrossE1 (a : MediumAtom) (j k : ℕ) : ℂ :=
  let H := 10 * Real.log a.scale ^ 5 *
    ((2 : ℝ)^j * a.Q1 * (2 : ℝ)^k / a.V)
  (∑ d ∈ dyadicCarrier j, E1Finite.retainedS2FixedD
    (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier ⌊H⌋₊ d a.residue a.V
    (⇑(𝓕 GevreyCutoff.cutoffSchwartz : 𝓢(ℝ, ℂ)))
    (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) /
      (a.V : ℂ)

private theorem cross_active_retained_eq (a : MediumAtom) (j k H : ℕ) :
    (∑ d ∈ factorCarrier ((2 : ℝ)^j), E1Finite.retainedS2FixedD
      (smoothMajorantCarrier a.Q1) (crossActiveRough a j k d) a.alphaCarrier H d a.residue a.V
      (⇑(𝓕 GevreyCutoff.cutoffSchwartz : 𝓢(ℝ, ℂ)))
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) =
    ∑ d ∈ dyadicCarrier j, E1Finite.retainedS2FixedD
      (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier H d a.residue a.V
      (⇑(𝓕 GevreyCutoff.cutoffSchwartz : 𝓢(ℝ, ℂ)))
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha := by
  unfold E1Finite.retainedS2FixedD
  apply cross_active_sum a j k
  intro d q n s n' r h
  rcases h with h | h <;> simp [E1Finite.retainedS2Fibre, h]

/-- The manuscript's finite retained E1 has the power saving on the actual
half-open dyadic carriers. The common constant and threshold precede the
atom and both dyadic indices; both frequency signs and the original
Gevrey Fourier profile are retained. -/
theorem exists_actualDyadicRetainedCrossE1_power_saving {sigma c0 : ℝ}
    (hsigma : 0 < sigma) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ (B : ℕ) (kappa : ℝ) (a : MediumAtom),
      MediumAdmissible B sigma kappa c0 a → X₀ ≤ a.scale → ∀ j k : ℕ,
      ‖actualDyadicRetainedCrossE1 a j k‖ ≤
        C * (a.U ^ 2 / ((2 : ℝ)^j * a.Q1)) * a.scale ^ (-sigma / 2) := by
  obtain ⟨C, hC, X₀, h⟩ := exists_retainedS2_medium_gevreyWindow
    hsigma hc0 (by norm_num : (0 : ℝ) ≤ 10)
  refine ⟨C, hC, X₀, fun B kappa a hAdm hX j k => ?_⟩
  have hAdm' := hAdm
  obtain ⟨hU, hV, hQ₁, hQ₂, hQ₃, _, _, _, _, _, _, _, _, _, _, _, h₂, h₃⟩ := hAdm'
  have hx : 1 ≤ a.scale := by
    unfold MediumAtom.scale
    exact one_le_mul_of_one_le_of_one_le hU hV
  have hV₀ : 0 < a.V := zero_lt_one.trans_le hV
  let D := (2 : ℝ)^j
  let R := (2 : ℝ)^k
  let H := 10 * Real.log a.scale ^ 5 * (D * a.Q1 * R / a.V)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hR₀ : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hlog : 0 ≤ Real.log a.scale := Real.log_nonneg hx
  rw [actualDyadicRetainedCrossE1, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hV₀, ← cross_active_retained_eq a j k]
  by_cases hocc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0
  · have hDsmall : D ≤ (a.scale ^ (1 / Real.log (Real.log a.scale)))^2 :=
      (actualBlock_scale_bounds a _ _ j k hQ₂ hQ₃ hocc).1
    have hR d (_hd : d ∈ factorCarrier D) (hRs : (crossActiveRough a j k d).Nonempty) :
        1 ≤ R ∧ (d : ℝ) * R ≤ 4 * a.Q2 * a.Q3 ∧
          crossActiveRough a j k d ⊆ factorCarrier R := by
      obtain ⟨r, hr⟩ := hRs
      obtain ⟨_, hrk, hrΛ⟩ := cross_mem_activeRough hr
      refine ⟨hR₀, ?_, fun s hs => cross_dyadic_subset_factor k (cross_mem_activeRough hs).2.1⟩
      exact (mul_le_mul_of_nonneg_left (dyadicCarrier_real_bounds hrk).1 (by positivity)).trans
        (cross_active_factor_product_le a d r hQ₂ hQ₃ hrΛ)
    have hH : 0 ≤ H := by dsimp only [H]; positivity
    exact h B kappa a hAdm hX D hD hDsmall (smoothMajorantCarrier a.Q1)
      (fun _ => R) (fun _ => H) (crossActiveRough a j k) (actualDispersionLambda a) hR
      (fun _ _ => ⟨hH, le_rfl⟩)
      (fun d _ r _ => cross_actualLambda_sharp a d r hQ₂ hQ₃
        (fun _ hn => (h₂ _ hn).1) (fun _ hn => (h₃ _ hn).1))
      (fun d _ r _ hr => mediumAdmissible_literalLambda_coprime hAdm _ _ _ _ d r hr)
  · have hEmpty (d : ℕ) : crossActiveRough a j k d = ∅ := by
      ext r
      constructor
      · intro hr
        obtain ⟨hd, hrk, hrΛ⟩ := cross_mem_activeRough hr
        exact (hocc ⟨d, hd, r, hrk, hrΛ⟩).elim
      · simp
    simp only [hEmpty, E1Finite.retainedS2FixedD, sum_empty, sum_const_zero, norm_zero, zero_div]
    positivity

/-- An exact finite window on the original carriers. Both its tail and the
complete series use the same Gevrey profile and the same phase. -/
theorem exists_actualCross_retained_tail (K : ℕ) :
    ∃ X₀ : ℝ, ∀ {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom},
      MediumAdmissible B sigma kappa c0 a → X₀ ≤ a.scale → ∀ j k : ℕ,
      ‖(∑ d ∈ dyadicCarrier j, E1Finite.sameCutoffFullS2FixedD
          (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
          (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) -
        (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k‖ ≤
        (((4 : ℝ) * (2 : ℝ)^j * (2 : ℝ)^k)^2 * (8 * a.scale ^ (-(K : ℝ))) *
          ((smoothMajorantCarrier a.Q1).card : ℝ) * (a.alphaCarrier.card : ℝ)^2) *
          ∑ _d ∈ dyadicCarrier j, ((dyadicCarrier k).card : ℝ)^2 := by
  obtain ⟨X₀, hh⟩ := Filter.eventually_atTop.mp
    (E1Finite.physicalSameCutoffS2Block_sub_retained_le K)
  refine ⟨X₀, fun {B sigma kappa c0 a} hAdm hX j k => ?_⟩
  have hAdm' := hAdm
  obtain ⟨hU, hV, hQ₁, hQ₂, hQ₃, _, _, _, _, _, _, _, hα, _, _, _, h₂, h₃⟩ := hAdm'
  have hx : 1 ≤ a.scale := by
    unfold MediumAtom.scale
    exact one_le_mul_of_one_le_of_one_le hU hV
  have hV₀ : 0 < a.V := zero_lt_one.trans_le hV
  let D := (2 : ℝ)^j
  let T := (2 : ℝ)^k
  let H := 10 * Real.log a.scale ^ 5 * (D * a.Q1 * T / a.V)
  let Q := smoothMajorantCarrier a.Q1
  have hlog : 0 ≤ Real.log a.scale := Real.log_nonneg hx
  have hH : 0 ≤ H := by
    dsimp only [H]
    positivity
  have hdHi (d : ℕ) (hd : d ∈ dyadicCarrier j) : (d : ℝ) ≤ 2 * D :=
    (e1FactorCarrier_bounds (by positivity : 0 ≤ D) (cross_dyadic_subset_factor j hd)).2
  have hrHi (r : ℕ) (hr : r ∈ dyadicCarrier k) : (r : ℝ) ≤ 2 * T :=
    (e1FactorCarrier_bounds (by positivity : 0 ≤ T) (cross_dyadic_subset_factor k hr)).2
  have hmesh (d : ℕ) (hd : d ∈ dyadicCarrier j) (q : ℕ) (hq : q ∈ Q)
      (r : ℕ) (hr : r ∈ dyadicCarrier k) :
      Real.log a.scale ^ 5 ≤ a.V / ((q * d * r : ℕ) : ℝ) * H :=
    (E1Finite.sameCutoffMode_medium_mesh hx hV₀ (smoothMajorantCarrier_pos hQ₁ hq)
      (dyadicCarrier_pos hd) (dyadicCarrier_pos hr)
      (smoothMajorantCarrier_bounds hQ₁ hq).2 (hdHi d hd) (hrHi r hr)
      (le_rfl : 10 * Real.log a.scale ^ 5 * (D * a.Q1 * T / a.V) ≤ H)).2
  have hΛ (d : ℕ) (hd : d ∈ dyadicCarrier j) (r : ℕ) (hr : r ∈ dyadicCarrier k) :
      ‖actualDispersionLambda a d r‖ ≤ 4 * D * T := by
    calc
      _ ≤ ((d*r).divisors.card : ℝ) := cross_actualLambda_sharp a d r hQ₂ hQ₃
        (fun _ hn => (h₂ _ hn).1) (fun _ hn => (h₃ _ hn).1)
      _ ≤ ((d*r : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.card_divisors_le_self _)
      _ = (d : ℝ) * r := by push_cast; rfl
      _ ≤ (2 * D) * (2 * T) := mul_le_mul (hdHi d hd) (hrHi r hr) (by positivity) (by positivity)
      _ = _ := by ring
  have hcancel (z : ℂ) : (a.V : ℂ) * (z / (a.V : ℂ)) = z := by
    have hV' : (a.V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV₀.ne'
    field_simp [hV']
  rw [← actualDyadicCrossSum_restored_sub_zero_eq_full hAdm,
    actualDyadicCrossSum_restored_eq_physicalSameCutoffS2,
    actualDyadicRetainedCrossE1, hcancel]
  exact hh a.scale hX Q a.alphaCarrier (dyadicCarrier j) (fun _ => dyadicCarrier k)
    (fun _ => H) a.residue a.V (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1))
    (actualDispersionLambda a) a.alpha (4 * D * T) hV₀ (by positivity)
    (fun _ hq => smoothMajorantCarrier_pos hQ₁ hq)
    (fun _ hd => ⟨dyadicCarrier_pos hd, hH, fun _ hr => dyadicCarrier_pos hr⟩)
    hmesh (fun _ _ => GevreyCutoff.cutoff_mem_Icc _) hΛ hα

end
end ImbalancedChen.Part3.M001
