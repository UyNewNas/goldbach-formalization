import ImbalancedChen.P5U6ManuscriptFeedbackMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Lower quadrature at the actual target and at the residual levels
of the original W2 feedback windows. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Filter MeasureTheory Set Finset
open P2EnhancedLowerPrimeChildCarriers (parentProduct residualLevel physicalPrime)
open P2EnhancedTwentyOneSameQWeighted (Theta Theta_pos)
open scoped Classical BigOperators Topology Pointwise

private def residualBox : Set Point :=
  logPrimeBox (fun _ => (1 / 10 : ℝ)) (fun _ => (9 / 20 : ℝ))

private def targetBox : Set Point :=
  logPrimeBox (fun _ => a / 20) (fun _ => 1)

private def feedbackTest (x : Point) : ℝ := 1 / max (1 / 10) (1 - x 0 - x 1)

private theorem feedbackTest_continuous : Continuous feedbackTest := by
  unfold feedbackTest
  apply continuous_const.div (by fun_prop)
  intro x
  exact ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 10).trans_le (le_max_left _ _))

private theorem feedbackTest_nonneg (x : Point) : 0 ≤ feedbackTest x :=
  one_div_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1 / 10).trans (le_max_left _ _))

private theorem feedbackTest_eq {x : Point} (hx : x ∈ residualBox) :
    feedbackTest x = 1 / (1 - x 0 - x 1) := by
  have hx₀ : x 0 < 9 / 20 := (mem_logPrimeBox.mp hx 0).2
  have hx₁ : x 1 < 9 / 20 := (mem_logPrimeBox.mp hx 1).2
  exact congrArg (fun t : ℝ => 1 / t) (max_eq_right (by linarith only [hx₀, hx₁]))

/-- The logarithmic density is invariant under a positive dilation. -/
private theorem feedback_integral_dilation {l : ℝ} (hl : 0 < l)
    (D : Set Point) (f : Point → ℝ) :
    (∫ x in l • D, f (l⁻¹ • x) * ∏ i, 1 / x i) =
      ∫ x in D, f x * ∏ i, 1 / x i := by
  let g (x : Point) := f (l⁻¹ • x) * ∏ i, 1 / x i
  have hg (x : Point) : g (l • x) = (l ^ 2)⁻¹ * (f x * ∏ i, 1 / x i) := by
    simp only [g, inv_smul_smul₀ hl.ne', Pi.smul_apply, smul_eq_mul, one_div, mul_inv_rev,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
    ring
  have hs := Measure.setIntegral_comp_smul_of_pos (volume : Measure Point) g D hl
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul] at hs
  simp_rw [hg] at hs
  rw [integral_const_mul] at hs
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hl.ne')) hs).symm

private theorem feedback_scaled_box {l : ℝ} (hl : l ∈ Icc a 1) :
    l • residualBox ⊆ targetBox := by
  have hl0 : 0 < l := (by norm_num [a] : (0 : ℝ) < a).trans_le hl.1
  rintro x ⟨y, hy, rfl⟩
  apply mem_logPrimeBox.mpr
  intro i
  obtain ⟨hlo, hhi⟩ := mem_logPrimeBox.mp hy i
  change a / 20 ≤ l * y i ∧ l * y i < 1
  constructor
  · have h := mul_le_mul hl.1 hlo (by norm_num) hl0.le
    linarith only [h, show 0 ≤ a by norm_num [a]]
  · exact (mul_lt_mul_of_pos_left hhi hl0).trans_le
      (by linarith only [mul_le_mul_of_nonneg_right hl.2 (by norm_num : (0 : ℝ) ≤ 9 / 20)])

/-- Compactness gives a uniform lower estimate for a continuous family
with the same residual integral, from the existing fixed-cube limit. -/
private theorem eventually_feedback_continuous_lower (F : ℝ × Point → ℝ)
    (hF : Continuous F) (J : ℝ)
    (hJ : ∀ l ∈ Icc a 1, (∫ x in targetBox, F (l, x) * ∏ i, 1 / x i) = J)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ l ∈ Icc a 1,
      J - epsilon ≤ actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20)
        (fun _ => 1) (fun x => F (l, x)) := by
  let K := Icc a (1 : ℝ)
  let C : Set Point := univ.pi (fun _ => Icc (a / 20) (1 : ℝ))
  let M := (∏ _ : Fin 2, Real.log (1 / (a / 20))) + 1
  have hM : 0 < M := by
    have hprod : 0 ≤ ∏ _ : Fin 2, Real.log (1 / (a / 20)) :=
      Finset.prod_nonneg (fun _ _ => Real.log_nonneg (by norm_num [a]))
    dsimp [M]
    linarith
  let eta := epsilon / (2 * M)
  have heta : 0 < eta := by dsimp only [eta]; positivity
  have hK : IsCompact K := isCompact_Icc
  have hc : IsCompact (K ×ˢ C) := hK.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  obtain ⟨delta, hd, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hF.continuousOn) eta heta
  obtain ⟨net, hnet⟩ := hK.elim_finite_subcover (fun s : K => Metric.ball s.1 delta)
    (fun _ => Metric.isOpen_ball) (by
      intro l hl
      exact mem_iUnion.mpr ⟨⟨l, hl⟩, Metric.mem_ball_self hd⟩)
  let S (N : ℕ) (l : ℝ) :=
    actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20) (fun _ => 1) (fun x => F (l, x))
  have hS : ∀ᶠ N : ℕ in atTop, ∀ s ∈ net, J - epsilon / 2 < S N s.1 := by
    apply (Finset.eventually_all net).mpr
    intro s _
    have hs := tendsto_actualPrimeBoxTestSum_cube (k := 2)
      (by norm_num [a] : 0 < a / 20) (by norm_num [a] : a / 20 < (1 : ℝ))
      (fun x => F (s.1, x)) (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
    change Tendsto (fun N => S N s.1) atTop (𝓝 (∫ x in targetBox, F (s.1, x) * ∏ i, 1 / x i)) at hs
    rw [hJ _ s.2] at hs
    exact hs.eventually (lt_mem_nhds (by linarith : J - epsilon / 2 < J))
  have hmass : ∀ᶠ N : ℕ in atTop,
      actualPrimeBoxMass N (fun _ : Fin 2 => a / 20) (fun _ => 1) < M :=
    (tendsto_actualPrimeBoxMass (fun _ : Fin 2 => a / 20) (fun _ => 1)
      (fun _ => by norm_num [a]) (fun _ => by norm_num [a])).eventually
        (gt_mem_nhds (by dsimp [M]; linarith))
  filter_upwards [eventually_gt_atTop 1, hS, hmass] with N hN hS hmass
  intro l hl
  obtain ⟨s, hs, hsl⟩ := mem_iUnion₂.mp (hnet hl)
  have hn : S N s.1 - S N l ≤ eta * actualPrimeBoxMass N (fun _ : Fin 2 => a / 20) (fun _ => 1) := by
    unfold S actualPrimeBoxTestSum actualPrimeBoxMass
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    let x := actualPrimeTupleLog N p
    have hx : x ∈ C := by
      have hx := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp |>.2
      exact fun i _ => ⟨(mem_logPrimeBox.mp hx i).1, (mem_logPrimeBox.mp hx i).2.le⟩
    have hnear : dist (s.1, x) (l, x) < delta := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
      exact hsl
    have hdiff := hmod (s.1, x) ⟨s.2, hx⟩ (l, x) ⟨hl, hx⟩ hnear
    have hdiff' : F (s.1, x) - F (l, x) ≤ eta := by
      rw [Real.dist_eq] at hdiff
      exact (le_abs_self _).trans hdiff.le
    rw [← mul_sub, mul_comm eta]
    exact mul_le_mul_of_nonneg_left hdiff' (actualPrimeBoxWeight_nonneg hp)
  have hb := mul_le_mul_of_nonneg_left hmass.le heta.le
  have hbudget : eta * M = epsilon / 2 := by dsimp only [eta]; field_simp
  change J - epsilon ≤ S N l
  linarith only [hS s hs, hn, hb, hbudget]

/-- Strict inner affine polygons give lower quadrature on the same N,
uniformly over the physical residual exponent. The strict selectors are
used as a subfamily of the original supported windows. -/
private theorem eventually_feedback_affine_lower {k : ℕ}
    (A : Fin k → Point →L[ℝ] ℝ) (c : Fin k → ℝ) (hA : ∀ j, A j ≠ 0)
    (hG : primeAffineGateRegion A c ⊆ residualBox)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ l ∈ Icc a 1,
      (∫ x in primeAffineGateRegion A c, feedbackTest x * ∏ i, 1 / x i) - epsilon ≤
        actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20) (fun _ => 1)
          (fun x => (primeAffineGateRegion A c).indicator feedbackTest (l⁻¹ • x)) := by
  let G := primeAffineGateRegion A c
  let I := ∫ x in G, feedbackTest x * ∏ i, 1 / x i
  let g (m : ℕ) (x : Point) := feedbackTest x * affinePrimeGateRamp A c false m x
  have hg (m) : Continuous (g m) := feedbackTest_continuous.mul
    (continuous_affinePrimeGateRamp A c false m)
  have hzero (m) {x} (hx : x ∉ G) : g m x = 0 := by
    simp only [g, affinePrimeGateRamp_lower_eq_zero A c m hx, mul_zero]
  have hlim : Tendsto (fun m => ∫ x in residualBox, g m x * ∏ i, 1 / x i) atTop (𝓝 I) := by
    have h := tendsto_integral_affinePrimeGateRamp (by norm_num : (0 : ℝ) < 1 / 10)
      A c hA feedbackTest feedbackTest_continuous.continuousOn false (b := 9 / 20)
    change Tendsto (fun m => ∫ x in residualBox, g m x * ∏ i, 1 / x i) atTop
      (𝓝 (∫ x in residualBox ∩ G, feedbackTest x * ∏ i, 1 / x i)) at h
    rwa [inter_eq_right.mpr hG] at h
  obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds (by linarith : I - epsilon / 2 < I))).exists
  let J := ∫ x in residualBox, g m x * ∏ i, 1 / x i
  let F (p : ℝ × Point) := g m ((max (a / 2) p.1)⁻¹ • p.2)
  have hF : Continuous F := by
    apply (hg m).comp
    have hscale : Continuous (fun y : ℝ × Point => (max (a / 2) y.1)⁻¹) :=
      (continuous_const.max continuous_fst).inv₀ (fun y =>
        ne_of_gt ((by norm_num [a] : (0 : ℝ) < a / 2).trans_le (le_max_left _ y.1)))
    exact hscale.smul continuous_snd
  have hFl {l : ℝ} (hl : l ∈ Icc a 1) (x : Point) : F (l, x) = g m (l⁻¹ • x) := by
    simp only [F, max_eq_right (show a / 2 ≤ l by linarith only [hl.1, show 0 ≤ a by norm_num [a]])]
  have hJ : ∀ l ∈ Icc a 1, (∫ x in targetBox, F (l, x) * ∏ i, 1 / x i) = J := by
    intro l hl
    have hl0 : 0 < l := (by norm_num [a] : (0 : ℝ) < a).trans_le hl.1
    simp_rw [hFl hl]
    change _ = ∫ x in residualBox, g m x * ∏ i, 1 / x i
    rw [← feedback_integral_dilation hl0 residualBox (g m)]
    apply (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_logPrimeBox _ _) (feedback_scaled_box hl) ?_)
    intro x hx
    have hx' : l⁻¹ • x ∉ residualBox := by
      intro hy
      exact hx.2 ⟨l⁻¹ • x, hy, smul_inv_smul₀ hl0.ne' x⟩
    rw [hzero m (fun hy => hx' (hG hy)), zero_mul]
  filter_upwards [eventually_feedback_continuous_lower F hF J hJ (half_pos he)] with N hN
  intro l hl
  have hle : actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20) (fun _ => 1) (fun x => F (l, x)) ≤
      actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20) (fun _ => 1)
        (fun x => G.indicator feedbackTest (l⁻¹ • x)) := by
    unfold actualPrimeBoxTestSum
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (actualPrimeBoxWeight_nonneg hp)
    change F (l, actualPrimeTupleLog N p) ≤ G.indicator feedbackTest (l⁻¹ • actualPrimeTupleLog N p)
    rw [hFl hl]
    by_cases hx : l⁻¹ • actualPrimeTupleLog N p ∈ G
    · rw [indicator_of_mem hx]
      dsimp only [g]
      exact mul_le_of_le_one_right (feedbackTest_nonneg _)
        (affinePrimeGateRamp_bounds A c false m _).2
    · rw [indicator_of_notMem hx, hzero m hx]
  have h := hN l hl
  change I - epsilon ≤ _
  change I - epsilon / 2 < J at hm
  linarith only [h, hle, hm]

/-- The original coprimality, cap and finite label tests hold on the
lower quadrature tuples. The exclusion of primes dividing N is already
part of the actual-target prime box. -/
private theorem feedback_pair_sum_ge_box {N : ℕ} (hN : 1 < N) (he : Even N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (j : Fin 4)
    (G : Set Point) (hG : G ⊆ P2EnhancedSeedActualFeedbackAssembly.supportedPair j)
    (hbox : G ⊆ residualBox) :
    let B := t.1 * t.2 * q
    let U := manuscriptPrimeLevel N t / (B : ℝ)
    let l := Real.log U / Real.log (N : ℝ)
    actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20) (fun _ => 1)
        (fun x => G.indicator feedbackTest (l⁻¹ • x)) ≤
      ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j,
        ordinaryPairWeight U (r.1.val, r.2.val) := by
  intro B U l
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  have hprod : parentProduct old = B := by simp [old, B, parentProduct]; ac_rfl
  have hU : 1 < U := (manuscriptWSeed_comparison_admitted hN ht hq).2.1
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlN := Real.log_pos hNr
  have hlU := Real.log_pos hU
  have hl : 0 < l := div_pos hlU hlN
  have hphys : P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old = l := by
    simp only [P2EnhancedLowerPrimeChildGeometry.physicalLevel, residualLevel, hprod, Q, l, U]
  obtain ⟨hlevel, hL, hchi, halpha⟩ := manuscriptWSeed_feedback_level hN ht hq
  change physicalLevel (currentChenUpsilon6LogCoordinates N t 0)
      (currentChenUpsilon6LogCoordinates N t 1) = _ +
        P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old at hlevel
  change P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old / (11 / 5) <
    physicalPrime N q at hchi
  change 2 ≤ _ / P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old at halpha
  rw [hphys] at hlevel hchi halpha
  let z (p : Fin 2 → ℕ) : Point := l⁻¹ • actualPrimeTupleLog N p
  have hz (p : Fin 2 → ℕ) : pairPointAt U (p 0, p 1) = z p := by
    have h (r : ℕ) : Real.log (r : ℝ) / Real.log U =
        l⁻¹ * (Real.log (r : ℝ) / Real.log (N : ℝ)) := by
      dsimp only [l]
      field_simp [hlU.ne', hlN.ne']
    funext i
    fin_cases i
    · exact h (p 0)
    · exact h (p 1)
  let F := manuscriptWSeedFeedbackPairs N t q j
  let e : (Fin (N + 1) × Fin (N + 1)) ↪ (Fin 2 → ℕ) :=
    ⟨fun r => ![r.1.val, r.2.val], fun _ _ h =>
      Prod.ext (Fin.ext (congrFun h 0)) (Fin.ext (congrFun h 1))⟩
  let P := actualPrimeBoxTuples N (fun _ : Fin 2 => a / 20) (fun _ => 1)
  let A := P.filter (fun p => z p ∈ G)
  let f (p : Fin 2 → ℕ) := ordinaryPairWeight U (p 0, p 1)
  let g (p : Fin 2 → ℕ) := (∏ i, 1 / ((p i : ℝ) - 1)) * feedbackTest (z p)
  have hsub : A ⊆ F.map e := by
    intro p hp
    obtain ⟨hp, hpG⟩ := Finset.mem_filter.mp hp
    have hx := hG hpG
    have hpdata := (mem_actualPrimeBoxTuples_iff.mp hp)
    have hprime (i : Fin 2) : p i < N + 1 := by
      have hh := (hpdata i).2.2.2
      rw [Real.rpow_one] at hh
      exact Nat.lt_succ_of_lt (by exact_mod_cast hh)
    let r : Fin (N + 1) × Fin (N + 1) := (⟨p 0, hprime 0⟩, ⟨p 1, hprime 1⟩)
    have hgeo := P2EnhancedSeedSameQFeedbackGeometry.all_four_pair_sameQ
      hlevel hl hchi halpha j hx
    have hbelow : physicalPrime N (p 0) < physicalPrime N q ∧
        physicalPrime N (p 1) < physicalPrime N q := by
      have h₀ : l * z p 0 = physicalPrime N (p 0) := by
        change l * (l⁻¹ * physicalPrime N (p 0)) = _
        rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
      have h₁ : l * z p 1 = physicalPrime N (p 1) := by
        change l * (l⁻¹ * physicalPrime N (p 1)) = _
        rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
      exact ⟨h₀ ▸ (hgeo.2.2.2.1.trans (hgeo.2.2.2.2.1.trans hgeo.2.2.2.2.2.1)),
        h₁ ▸ (hgeo.2.2.2.2.1.trans hgeo.2.2.2.2.2.1)⟩
    have hcop (i : Fin 2) : (p i).Coprime (N * B) := by
      have hlt : physicalPrime N (p i) < physicalPrime N q := by
        fin_cases i
        · exact hbelow.1
        · exact hbelow.2
      have hqp := (manuscriptWSeed_prefix_prime_coprime hN ht hq 2).1
      change q.Prime at hqp
      have hh := (div_lt_div_iff_of_pos_right hlN).mp hlt
      have hreal := (Real.log_lt_log_iff (Nat.cast_pos.mpr (hpdata i).1.pos)
        (Nat.cast_pos.mpr hqp.pos)).mp hh
      have hlt' : p i < q := by exact_mod_cast hreal
      refine Nat.coprime_mul_iff_right.mpr ⟨(hpdata i).1.coprime_iff_not_dvd.mpr (hpdata i).2.1, ?_⟩
      apply (hpdata i).1.coprime_iff_not_dvd.mpr
      intro hd
      have hB := seed_mark_prime_ge_next hN ht hq
      exact (not_le_of_gt hlt') (hB.2 _ (Nat.mem_primeFactors.mpr ⟨(hpdata i).1, hd, hB.1.ne'⟩))
    refine Finset.mem_map.mpr ⟨r, ?_, ?_⟩
    · apply (mem_manuscriptWSeedFeedbackPairs hN ht hq j r).mpr
      refine ⟨⟨(hpdata 0).1, hcop 0⟩, ⟨(hpdata 1).1, hcop 1⟩, ?_⟩
      change pairPointAt U (p 0, p 1) ∈ _
      rw [hz]
      exact hx
    · funext i
      fin_cases i <;> rfl
  have hwt : ∀ p ∈ A, g p ≤ f p := by
    intro p hp
    obtain ⟨hp, hx⟩ := Finset.mem_filter.mp hp
    have hpdata := mem_actualPrimeBoxTuples_iff.mp hp
    have hp2 (i : Fin 2) : (2 : ℝ) < (p i : ℝ) := by
      have hh : 2 < p i := lt_of_le_of_ne (hpdata i).1.two_le
        (fun h => (hpdata i).2.1 (h ▸ even_iff_two_dvd.mp he))
      exact_mod_cast hh
    have hw (i : Fin 2) : 1 / ((p i : ℝ) - 1) ≤ 1 / ((p i : ℝ) - 2) :=
      one_div_le_one_div_of_le (sub_pos.mpr (hp2 i)) (by linarith)
    have hc := feedbackTest_eq (hbox hx)
    simp only [g, f, ordinaryPairWeight, Fin.prod_univ_two, hz, ← hc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hw 0) (hw 1) (one_div_nonneg.mpr (sub_nonneg.mpr (by linarith only [hp2 1])))
        (one_div_nonneg.mpr (sub_nonneg.mpr (hp2 0).le))) (feedbackTest_nonneg _)
  have hf : ∀ p ∈ F.map e, 0 ≤ f p := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    have h := (mem_manuscriptWSeedFeedbackPairs hN ht hq j r).mp hr
    have hg := (P5OriginalFeedbackDomains.W2PairDomain_geometry
      P2EnhancedSeedSingletonPrimitive.parameters_geometry j h.2.2.1).2
    change 0 ≤ ordinaryPairWeight U (r.1.val, r.2.val)
    unfold ordinaryPairWeight
    apply mul_nonneg (mul_nonneg _ _) (one_div_nonneg.mpr (by linarith only [hg]))
    · apply one_div_nonneg.mpr
      exact sub_nonneg.mpr (by exact_mod_cast h.1.1.two_le)
    · apply one_div_nonneg.mpr
      exact sub_nonneg.mpr (by exact_mod_cast h.2.1.1.two_le)
  have hboxsum : actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20) (fun _ => 1)
      (fun x => G.indicator feedbackTest (l⁻¹ • x)) = ∑ p ∈ A, g p := by
    unfold actualPrimeBoxTestSum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    change (∏ i, 1 / ((p i : ℝ) - 1)) * G.indicator feedbackTest (z p) =
      if z p ∈ G then g p else 0
    by_cases hx : z p ∈ G
    · rw [indicator_of_mem hx, if_pos hx]
    · rw [indicator_of_notMem hx, if_neg hx, mul_zero]
  rw [hboxsum]
  calc
    _ ≤ ∑ p ∈ A, f p := Finset.sum_le_sum hwt
    _ ≤ ∑ p ∈ F.map e, f p := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => hf p hp)
    _ = _ := by rw [Finset.sum_map]; rfl

open P2EnhancedSeedActualFeedbackAssembly (supportedPair pairCoefficient)
open P2EnhancedSeedSingletonPrimitive (a0 S)

private def xCoord : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 0
private def yCoord : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 1

private def feedbackPairForms (j : Fin 4) : Fin 5 → Point →L[ℝ] ℝ :=
  ![![-xCoord, xCoord - yCoord, yCoord, (2 : ℝ) • xCoord + yCoord, -xCoord - yCoord],
    ![-xCoord, xCoord, -yCoord, yCoord, xCoord - yCoord],
    ![-xCoord, xCoord - yCoord, yCoord, -(16 / 5 : ℝ) • xCoord - yCoord, xCoord],
    ![-xCoord, xCoord, -yCoord, yCoord, -(16 / 5 : ℝ) • xCoord - yCoord]] j

private def feedbackPairBounds (j : Fin 4) : Fin 5 → ℝ :=
  ![![-(50 / 227), 0, 10 / 29, 1, -(117 / 227)],
    ![-(50 / 227), 100 / 353, -(10 / 29), 25 / 61, 0],
    ![-(50 / 227), 0, 100 / 353, -1, 100 / 353],
    ![-(50 / 227), 100 / 353, -(100 / 353), 10 / 29, -1]] j

private theorem feedbackPairForms_ne (j : Fin 4) (i : Fin 5) : feedbackPairForms j i ≠ 0 := by
  intro h
  have h' := congrArg (fun f : Point →L[ℝ] ℝ => f ![1, 2]) h
  fin_cases j <;> fin_cases i <;> norm_num [feedbackPairForms, xCoord, yCoord] at h'

private theorem feedbackPair5_iff (x : Point) :
    x ∈ supportedPair 0 ↔ (50 / 227 : ℝ) < x 0 ∧ x 0 < x 1 ∧ x 1 < 10 / 29 ∧
      x 1 + 2 * x 0 < 1 ∧ 117 / 227 ≤ x 0 + x 1 := by
  change (x ∈ P2EnhancedSeedD5PlusGeometry.D5plus ∧ P2EnhancedSeedPairD6Primitive.fixedProfile x ≤ S) ↔ _
  rw [P2EnhancedSeedD5PlusGeometry.D5plus_dictionary, P2EnhancedSeedD5PlusGeometry.support_iff]
  simp only [a0, P2EnhancedSeedD5PlusGeometry.cap, P2EnhancedSeedD5PlusGeometry.supportSum]
  tauto

private theorem feedbackPair6_iff (x : Point) :
    x ∈ supportedPair 1 ↔ (50 / 227 : ℝ) < x 0 ∧ x 0 < 100 / 353 ∧
      10 / 29 < x 1 ∧ x 1 < 25 / 61 := by
  rw [P2EnhancedSeedActualFeedbackAssembly.D6_support_exact, P2EnhancedSeedPairD6Primitive.D6_dictionary]
  rfl

private theorem feedbackPair7_iff (x : Point) :
    x ∈ supportedPair 2 ↔ (50 / 227 : ℝ) < x 0 ∧ x 0 < x 1 ∧ x 1 < 100 / 353 ∧
      1 - (16 / 5) * x 0 ≤ x 1 := by
  have h : x ∈ supportedPair 2 ↔ x ∈ P2EnhancedSeedPairD7Domain.supportedD7 := by
    change (x ∈ P2EnhancedSeedPairD7Domain.D7 ∧ P2EnhancedSeedPairD7Domain.profile x ≤ S) ↔
      (x ∈ P2EnhancedSeedPairD7Domain.D7 ∧ P2EnhancedSeedPairD7Domain.profile x ∈ Icc 1 S)
    exact ⟨fun hx => ⟨hx.1, (P2EnhancedSeedPairD7Domain.D7_actual_profile_gt_one hx.1).le, hx.2⟩,
      fun hx => ⟨hx.1, hx.2.2⟩⟩
  rw [h, P2EnhancedSeedPairD7Domain.support_dictionary]
  rfl

private theorem feedbackPair8_iff (x : Point) :
    x ∈ supportedPair 3 ↔ (50 / 227 : ℝ) < x 0 ∧ x 0 < 100 / 353 ∧
      100 / 353 < x 1 ∧ x 1 < 10 / 29 ∧ 1 - (16 / 5) * x 0 ≤ x 1 := by
  change (x ∈ P2EnhancedSeedPairD8Geometry.D8 ∧ P2EnhancedSeedPairD8Geometry.profile x ≤ S) ↔ _
  have h : (x ∈ P2EnhancedSeedPairD8Geometry.D8 ∧ P2EnhancedSeedPairD8Geometry.profile x ≤ S) ↔
      x ∈ P2EnhancedSeedPairD8Geometry.support := by
    constructor
    · intro hx
      exact (P2EnhancedSeedPairD8Geometry.support_iff_profile hx.1).mpr
        ⟨(P2EnhancedSeedPairD8Geometry.D8_profile_range hx.1).1.le, hx.2⟩
    · intro hx
      exact ⟨hx.1, ((P2EnhancedSeedPairD8Geometry.support_iff_profile hx.1).mp hx).2⟩
  rw [h]
  change (x ∈ P2EnhancedSeedPairD8Geometry.D8 ∧ 1 - (16 / 5) * x 0 ≤ x 1) ↔ _
  rw [P2EnhancedSeedPairD8Geometry.D8_dictionary]
  tauto

private theorem feedbackPairRegion_subset (j : Fin 4) :
    primeAffineGateRegion (feedbackPairForms j) (feedbackPairBounds j) ⊆ supportedPair j := by
  intro x hx
  fin_cases j
  · apply (feedbackPair5_iff x).mpr
    norm_num [primeAffineGateRegion, Fin.forall_fin_succ, feedbackPairForms, feedbackPairBounds,
      xCoord, yCoord] at hx
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hx
    exact ⟨by linarith only [h₀], by linarith only [h₁], by linarith only [h₂],
      by linarith only [h₃], by linarith only [h₄]⟩
  · apply (feedbackPair6_iff x).mpr
    norm_num [primeAffineGateRegion, Fin.forall_fin_succ, feedbackPairForms, feedbackPairBounds,
      xCoord, yCoord] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  · apply (feedbackPair7_iff x).mpr
    norm_num [primeAffineGateRegion, Fin.forall_fin_succ, feedbackPairForms, feedbackPairBounds,
      xCoord, yCoord] at hx
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hx
    exact ⟨by linarith only [h₀], by linarith only [h₁], by linarith only [h₂],
      by linarith only [h₃]⟩
  · apply (feedbackPair8_iff x).mpr
    norm_num [primeAffineGateRegion, Fin.forall_fin_succ, feedbackPairForms, feedbackPairBounds,
      xCoord, yCoord] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, by linarith only [hx.2.2.2.2]⟩

private theorem feedbackPairRegion_ae (j : Fin 4) :
    primeAffineGateRegion (feedbackPairForms j) (feedbackPairBounds j) =ᵐ[volume] supportedPair j := by
  filter_upwards [ae_primeAffineGate_no_wall (feedbackPairForms j) (feedbackPairBounds j)
    (feedbackPairForms_ne j)] with x hwall
  apply propext
  refine ⟨fun hx => feedbackPairRegion_subset j hx, fun hx i => lt_of_le_of_ne ?_ (hwall i)⟩
  fin_cases j
  · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := (feedbackPair5_iff x).mp hx
    fin_cases i <;> norm_num [feedbackPairForms, feedbackPairBounds, xCoord, yCoord] <;>
      linarith only [h₀, h₁, h₂, h₃, h₄]
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := (feedbackPair6_iff x).mp hx
    fin_cases i <;> norm_num [feedbackPairForms, feedbackPairBounds, xCoord, yCoord] <;>
      linarith only [h₀, h₁, h₂, h₃]
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := (feedbackPair7_iff x).mp hx
    fin_cases i <;> norm_num [feedbackPairForms, feedbackPairBounds, xCoord, yCoord] <;>
      linarith only [h₀, h₁, h₂, h₃]
  · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := (feedbackPair8_iff x).mp hx
    fin_cases i <;> norm_num [feedbackPairForms, feedbackPairBounds, xCoord, yCoord] <;>
      linarith only [h₀, h₁, h₂, h₃, h₄]

private theorem feedbackPairRegion_box (j : Fin 4) :
    primeAffineGateRegion (feedbackPairForms j) (feedbackPairBounds j) ⊆ residualBox := by
  intro x hx
  have hd := feedbackPairRegion_subset j hx
  have h : (1 / 10 : ℝ) ≤ x 0 ∧ x 0 < 9 / 20 ∧ 1 / 10 ≤ x 1 ∧ x 1 < 9 / 20 := by
    fin_cases j
    · obtain ⟨h₀, h₁, h₂, _, _⟩ := (feedbackPair5_iff x).mp hd
      exact ⟨by linarith only [h₀], by linarith only [h₁, h₂], by linarith only [h₀, h₁],
        by linarith only [h₂]⟩
    · obtain ⟨h₀, h₁, h₂, h₃⟩ := (feedbackPair6_iff x).mp hd
      exact ⟨by linarith only [h₀], by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩
    · obtain ⟨h₀, h₁, h₂, _⟩ := (feedbackPair7_iff x).mp hd
      exact ⟨by linarith only [h₀], by linarith only [h₁, h₂], by linarith only [h₀, h₁],
        by linarith only [h₂]⟩
    · obtain ⟨h₀, h₁, h₂, h₃, _⟩ := (feedbackPair8_iff x).mp hd
      exact ⟨by linarith only [h₀], by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩
  apply mem_logPrimeBox.mpr
  intro i
  fin_cases i
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.2.2.1, h.2.2.2⟩

/-- All four original pair feedback coefficients are supported by the
actual five-prime moduli at a common target threshold. -/
theorem eventually_manuscriptWSeed_pair_feedback_mass_ge
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 4,
      let B := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      (pairCoefficient j - epsilon) * Theta N Q {B} (fun _ => 1) ≤
        ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j,
          Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) := by
  let G (j : Fin 4) := primeAffineGateRegion (feedbackPairForms j) (feedbackPairBounds j)
  have hI (j : Fin 4) : (∫ x in G j, feedbackTest x * ∏ i, 1 / x i) = pairCoefficient j := by
    rw [pairCoefficient, ← setIntegral_congr_set (feedbackPairRegion_ae j)]
    apply setIntegral_congr_fun (measurableSet_primeAffineGateRegion _ _)
    intro x hx
    change feedbackTest x * (∏ i, 1 / x i) = P2EnhancedSeedPairD6Primitive.pairKernel x
    rw [feedbackTest_eq (feedbackPairRegion_box j hx)]
    simp only [P2EnhancedSeedPairD6Primitive.pairKernel, Fin.prod_univ_two,
      div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  have hquad : ∀ᶠ N : ℕ in atTop, ∀ j : Fin 4, ∀ l ∈ Icc a 1,
      pairCoefficient j - epsilon ≤
        actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20) (fun _ => 1)
          (fun x => (G j).indicator feedbackTest (l⁻¹ • x)) := by
    apply eventually_all.mpr
    intro j
    have h := eventually_feedback_affine_lower (feedbackPairForms j) (feedbackPairBounds j)
      (feedbackPairForms_ne j) (feedbackPairRegion_box j) hepsilon
    change ∀ᶠ N : ℕ in atTop, ∀ l ∈ Icc a 1,
      (∫ x in G j, feedbackTest x * ∏ i, 1 / x i) - epsilon ≤
        actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20) (fun _ => 1)
          (fun x => (G j).indicator feedbackTest (l⁻¹ • x)) at h
    rwa [hI j] at h
  filter_upwards [eventually_ge_atTop (4 : ℕ), hquad] with N hN hquad
  intro he E t ht q hq j
  have hN' : 1 < N := by omega
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let U := Q / (B : ℝ)
  let l := Real.log U / Real.log (N : ℝ)
  obtain ⟨hB, hU, hQN, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN' ht hq
  have hl : l ∈ Icc a 1 := by
    constructor
    · have h := (manuscriptWSeed_feedback_level hN' ht hq).2.1
      have hprod : parentProduct [t.2, t.1, q] = B := by simp [B, parentProduct]; ac_rfl
      change a < P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q [t.2, t.1, q] at h
      rw [P2EnhancedLowerPrimeChildGeometry.physicalLevel, residualLevel, hprod] at h
      exact h.le
    · have hNr : (1 : ℝ) < N := by exact_mod_cast hN'
      have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by exact hB)
      have hQ0 : (0 : ℝ) ≤ Q := by
        have h := (lt_div_iff₀ (Nat.cast_pos.mpr hB)).mp hU
        exact (Nat.cast_nonneg B).trans (by simpa only [one_mul] using h.le)
      have hqu : U ≤ (N : ℝ) := (div_le_self hQ0 hb).trans hQN
      exact (div_le_one (Real.log_pos hNr)).mpr
        (Real.log_le_log (zero_lt_one.trans hU) hqu)
  have hquad := hquad j l hl
  have hfinite := feedback_pair_sum_ge_box hN' he ht hq j (G j)
    (feedbackPairRegion_subset j) (feedbackPairRegion_box j)
  have htheta : 0 ≤ Theta N Q {B} (fun _ => 1) :=
    (Theta_pos hN Q {B} (fun _ => 1) (fun d hd => (mem_singleton.mp hd).symm ▸ hB)
      (fun _ _ => zero_le_one) (fun d hd => (mem_singleton.mp hd).symm ▸ hU)
      ⟨B, mem_singleton_self B, zero_lt_one⟩).le
  change _ ≤ ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j, _
  rw [manuscriptWSeed_pair_feedback_mass N he t q j]
  rw [mul_comm (pairCoefficient j - epsilon)]
  exact mul_le_mul_of_nonneg_left (hquad.trans hfinite) htheta


end

end ImbalancedChen.P5U6CausalLevelGeometry
