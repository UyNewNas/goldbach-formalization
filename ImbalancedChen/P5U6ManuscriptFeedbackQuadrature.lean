import ImbalancedChen.P5U6ManuscriptFeedbackMass
import ImbalancedChen.P2SeedFeedbackOriginalNumerical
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
  logPrimeBox (fun _ => (1 / 10 : ℝ)) (fun _ => (23 / 50 : ℝ))

private def targetBox (amin : ℝ) : Set Point :=
  logPrimeBox (fun _ => amin / 20) (fun _ => 1)

private def feedbackTest (x : Point) : ℝ := 1 / max (1 / 20) (1 - x 0 - x 1)

private theorem feedbackTest_continuous : Continuous feedbackTest := by
  unfold feedbackTest
  apply continuous_const.div (by fun_prop)
  intro x
  exact ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 20).trans_le (le_max_left _ _))

private theorem feedbackTest_nonneg (x : Point) : 0 ≤ feedbackTest x :=
  one_div_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1 / 20).trans (le_max_left _ _))

private theorem feedbackTest_eq {x : Point} (hx : x ∈ residualBox) :
    feedbackTest x = 1 / (1 - x 0 - x 1) := by
  have hx₀ : x 0 < 23 / 50 := (mem_logPrimeBox.mp hx 0).2
  have hx₁ : x 1 < 23 / 50 := (mem_logPrimeBox.mp hx 1).2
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

private theorem feedback_scaled_box {amin l : ℝ} (ha : 0 < amin) (hl : l ∈ Icc amin 1) :
    l • residualBox ⊆ targetBox amin := by
  have hl0 : 0 < l := ha.trans_le hl.1
  rintro x ⟨y, hy, rfl⟩
  apply mem_logPrimeBox.mpr
  intro i
  obtain ⟨hlo, hhi⟩ := mem_logPrimeBox.mp hy i
  change amin / 20 ≤ l * y i ∧ l * y i < 1
  constructor
  · have h := mul_le_mul hl.1 hlo (by norm_num) hl0.le
    linarith only [h, ha.le]
  · exact (mul_lt_mul_of_pos_left hhi hl0).trans_le
      (by linarith only [mul_le_mul_of_nonneg_right hl.2 (by norm_num : (0 : ℝ) ≤ 23 / 50)])

/-- Compactness gives amin uniform lower estimate for amin continuous family
with the same residual integral, from the existing fixed-cube limit. -/
private theorem eventually_feedback_continuous_lower {amin : ℝ} (ha : 0 < amin) (ha1 : amin ≤ 1) (F : ℝ × Point → ℝ)
    (hF : Continuous F) (J : ℝ)
    (hJ : ∀ l ∈ Icc amin 1, (∫ x in targetBox amin, F (l, x) * ∏ i, 1 / x i) = J)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ l ∈ Icc amin 1,
      J - epsilon ≤ actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20)
        (fun _ => 1) (fun x => F (l, x)) := by
  let K := Icc amin (1 : ℝ)
  let C : Set Point := univ.pi (fun _ => Icc (amin / 20) (1 : ℝ))
  let M := (∏ _ : Fin 2, Real.log (1 / (amin / 20))) + 1
  have hM : 0 < M := by
    have hprod : 0 ≤ ∏ _ : Fin 2, Real.log (1 / (amin / 20)) :=
      Finset.prod_nonneg (fun _ _ => Real.log_nonneg (by
        apply (one_le_div (show 0 < amin / 20 by positivity)).mpr
        linarith only [ha1]))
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
    actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1) (fun x => F (l, x))
  have hS : ∀ᶠ N : ℕ in atTop, ∀ s ∈ net, J - epsilon / 2 < S N s.1 := by
    apply (Finset.eventually_all net).mpr
    intro s _
    have hs := tendsto_actualPrimeBoxTestSum_cube (k := 2)
      (by positivity : 0 < amin / 20) (by linarith only [ha1] : amin / 20 < (1 : ℝ))
      (fun x => F (s.1, x)) (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
    change Tendsto (fun N => S N s.1) atTop (𝓝 (∫ x in targetBox amin, F (s.1, x) * ∏ i, 1 / x i)) at hs
    rw [hJ _ s.2] at hs
    exact hs.eventually (lt_mem_nhds (by linarith : J - epsilon / 2 < J))
  have hmass : ∀ᶠ N : ℕ in atTop,
      actualPrimeBoxMass N (fun _ : Fin 2 => amin / 20) (fun _ => 1) < M :=
    (tendsto_actualPrimeBoxMass (fun _ : Fin 2 => amin / 20) (fun _ => 1)
      (fun _ => by positivity) (fun _ => by linarith only [ha1])).eventually
        (gt_mem_nhds (by dsimp [M]; linarith))
  filter_upwards [eventually_gt_atTop 1, hS, hmass] with N hN hS hmass
  intro l hl
  obtain ⟨s, hs, hsl⟩ := mem_iUnion₂.mp (hnet hl)
  have hn : S N s.1 - S N l ≤ eta * actualPrimeBoxMass N (fun _ : Fin 2 => amin / 20) (fun _ => 1) := by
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
used as amin subfamily of the original supported windows. -/
private theorem eventually_feedback_affine_lower {amin : ℝ} (ha : 0 < amin) (ha1 : amin ≤ 1) {k : ℕ}
    (A : Fin k → Point →L[ℝ] ℝ) (c : Fin k → ℝ) (hA : ∀ j, A j ≠ 0)
    (hG : primeAffineGateRegion A c ⊆ residualBox)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ l ∈ Icc amin 1,
      (∫ x in primeAffineGateRegion A c, feedbackTest x * ∏ i, 1 / x i) - epsilon ≤
        actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1)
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
      A c hA feedbackTest feedbackTest_continuous.continuousOn false (b := 23 / 50)
    change Tendsto (fun m => ∫ x in residualBox, g m x * ∏ i, 1 / x i) atTop
      (𝓝 (∫ x in residualBox ∩ G, feedbackTest x * ∏ i, 1 / x i)) at h
    rwa [inter_eq_right.mpr hG] at h
  obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds (by linarith : I - epsilon / 2 < I))).exists
  let J := ∫ x in residualBox, g m x * ∏ i, 1 / x i
  let F (p : ℝ × Point) := g m ((max (amin / 2) p.1)⁻¹ • p.2)
  have hF : Continuous F := by
    apply (hg m).comp
    have hscale : Continuous (fun y : ℝ × Point => (max (amin / 2) y.1)⁻¹) :=
      (continuous_const.max continuous_fst).inv₀ (fun y =>
        ne_of_gt ((half_pos ha).trans_le (le_max_left _ y.1)))
    exact hscale.smul continuous_snd
  have hFl {l : ℝ} (hl : l ∈ Icc amin 1) (x : Point) : F (l, x) = g m (l⁻¹ • x) := by
    simp only [F, max_eq_right (show amin / 2 ≤ l by linarith only [hl.1, ha.le])]
  have hJ : ∀ l ∈ Icc amin 1, (∫ x in targetBox amin, F (l, x) * ∏ i, 1 / x i) = J := by
    intro l hl
    have hl0 : 0 < l := ha.trans_le hl.1
    simp_rw [hFl hl]
    change _ = ∫ x in residualBox, g m x * ∏ i, 1 / x i
    rw [← feedback_integral_dilation hl0 residualBox (g m)]
    apply (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_logPrimeBox _ _) (feedback_scaled_box ha hl) ?_)
    intro x hx
    have hx' : l⁻¹ • x ∉ residualBox := by
      intro hy
      exact hx.2 ⟨l⁻¹ • x, hy, smul_inv_smul₀ hl0.ne' x⟩
    rw [hzero m (fun hy => hx' (hG hy)), zero_mul]
  filter_upwards [eventually_feedback_continuous_lower ha ha1 F hF J hJ (half_pos he)] with N hN
  intro l hl
  have hle : actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1) (fun x => F (l, x)) ≤
      actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1)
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
private theorem feedback_sum_ge_box_of_floor {N B : ℕ} {Q amin : ℝ}
    (hN : 1 < N) (he : Even N) (hU : 1 < Q / (B : ℝ))
    (hfloor : ∀ p : ℕ, p.Prime → p ∣ B →
      (Real.log (Q / (B : ℝ)) / Real.log (N : ℝ)) / (11 / 5) ≤ physicalPrime N p)
    (G : Set Point) (hbox : G ⊆ residualBox) (htop : ∀ x ∈ G, ∀ i, x i < 5 / 11)
    (hne : ∀ x ∈ G, x 0 ≠ x 1)
    (F : Finset (Fin (N + 1) × Fin (N + 1)))
    (hcarrier : ∀ r : Fin (N + 1) × Fin (N + 1),
      (r.1.val.Prime ∧ r.1.val.Coprime (N * B)) →
      (r.2.val.Prime ∧ r.2.val.Coprime (N * B)) →
      r.2.val.Coprime r.1.val →
      pairPointAt (Q / (B : ℝ))
        (r.1.val, r.2.val) ∈ G → r ∈ F)
    (hweight : ∀ r ∈ F, 0 ≤ ordinaryPairWeight
      (Q / (B : ℝ)) (r.1.val, r.2.val)) :
    let U := Q / (B : ℝ)
    let l := Real.log U / Real.log (N : ℝ)
    actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1)
        (fun x => G.indicator feedbackTest (l⁻¹ • x)) ≤
      ∑ r ∈ F, ordinaryPairWeight U (r.1.val, r.2.val) := by
  intro U l
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlN := Real.log_pos hNr
  have hlU := Real.log_pos hU
  have hl : 0 < l := div_pos hlU hlN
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
  let e : (Fin (N + 1) × Fin (N + 1)) ↪ (Fin 2 → ℕ) :=
    ⟨fun r => ![r.1.val, r.2.val], fun _ _ h =>
      Prod.ext (Fin.ext (congrFun h 0)) (Fin.ext (congrFun h 1))⟩
  let P := actualPrimeBoxTuples N (fun _ : Fin 2 => amin / 20) (fun _ => 1)
  let A := P.filter (fun p => z p ∈ G)
  let f (p : Fin 2 → ℕ) := ordinaryPairWeight U (p 0, p 1)
  let g (p : Fin 2 → ℕ) := (∏ i, 1 / ((p i : ℝ) - 1)) * feedbackTest (z p)
  have hsub : A ⊆ F.map e := by
    intro p hp
    obtain ⟨hp, hpG⟩ := Finset.mem_filter.mp hp
    have hpdata := (mem_actualPrimeBoxTuples_iff.mp hp)
    have hprime (i : Fin 2) : p i < N + 1 := by
      have hh := (hpdata i).2.2.2
      rw [Real.rpow_one] at hh
      exact Nat.lt_succ_of_lt (by exact_mod_cast hh)
    let r : Fin (N + 1) × Fin (N + 1) := (⟨p 0, hprime 0⟩, ⟨p 1, hprime 1⟩)
    have hbelow (i : Fin 2) : physicalPrime N (p i) < l / (11 / 5) := by
      have h₀ : l * z p i = physicalPrime N (p i) := by
        change l * (l⁻¹ * physicalPrime N (p i)) = _
        rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
      have hhi := mul_lt_mul_of_pos_left (htop _ hpG i) hl
      rw [h₀] at hhi
      linarith only [hhi]
    have hcop (i : Fin 2) : (p i).Coprime (N * B) := by
      refine Nat.coprime_mul_iff_right.mpr ⟨(hpdata i).1.coprime_iff_not_dvd.mpr (hpdata i).2.1, ?_⟩
      apply (hpdata i).1.coprime_iff_not_dvd.mpr
      intro hd
      exact (not_le_of_gt (hbelow i)) (hfloor _ (hpdata i).1 hd)
    have hcop₂ : (p 1).Coprime (p 0) := by
      apply (hpdata 1).1.coprime_iff_not_dvd.mpr
      intro hd
      have hh := ((Nat.dvd_prime (hpdata 0).1).mp hd).resolve_left (hpdata 1).1.ne_one
      apply hne _ hpG
      rw [← hz]
      change Real.log (p 0 : ℝ) / Real.log U = Real.log (p 1 : ℝ) / Real.log U
      rw [hh]
    refine Finset.mem_map.mpr ⟨r, ?_, ?_⟩
    · apply hcarrier r ⟨(hpdata 0).1, hcop 0⟩ ⟨(hpdata 1).1, hcop 1⟩ hcop₂
      change pairPointAt U (p 0, p 1) ∈ G
      rwa [hz]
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
    exact hweight r hr
  have hboxsum : actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1)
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

private theorem manuscript_feedback_prime_floor {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    ∀ p : ℕ, p.Prime → p ∣ t.1 * t.2 * q →
      (Real.log (manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)) /
        Real.log (N : ℝ)) / (11 / 5) ≤ physicalPrime N p := by
  intro p hp hd
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  have hprod : parentProduct old = B := by simp [old, B, parentProduct]; ac_rfl
  have hchi := (manuscriptWSeed_feedback_level hN ht hq).2.2.1
  change P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old / (11 / 5) <
    physicalPrime N q at hchi
  rw [P2EnhancedLowerPrimeChildGeometry.physicalLevel, residualLevel, hprod] at hchi
  have hB := seed_mark_prime_ge_next hN ht hq
  have hqp := (manuscriptWSeed_prefix_prime_coprime hN ht hq 2).1
  change q.Prime at hqp
  have hpq := hB.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, hB.1.ne'⟩)
  exact hchi.le.trans (div_le_div_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr hqp.pos) (by exact_mod_cast hpq))
    (Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)).le)

private theorem feedback_sum_ge_box {N : ℕ} (hN : 1 < N) (he : Even N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    (G : Set Point) (hbox : G ⊆ residualBox) (htop : ∀ x ∈ G, ∀ i, x i < 5 / 11)
    (hne : ∀ x ∈ G, x 0 ≠ x 1)
    (F : Finset (Fin (N + 1) × Fin (N + 1)))
    (hcarrier : ∀ r : Fin (N + 1) × Fin (N + 1),
      (r.1.val.Prime ∧ r.1.val.Coprime (N * (t.1 * t.2 * q))) →
      (r.2.val.Prime ∧ r.2.val.Coprime (N * (t.1 * t.2 * q))) →
      r.2.val.Coprime r.1.val →
      pairPointAt (manuscriptPrimeLevel N t / (t.1 * t.2 * q : ℕ))
        (r.1.val, r.2.val) ∈ G → r ∈ F)
    (hweight : ∀ r ∈ F, 0 ≤ ordinaryPairWeight
      (manuscriptPrimeLevel N t / (t.1 * t.2 * q : ℕ)) (r.1.val, r.2.val)) :
    let B := t.1 * t.2 * q
    let U := manuscriptPrimeLevel N t / (B : ℝ)
    let l := Real.log U / Real.log (N : ℝ)
    actualPrimeBoxTestSum N (fun _ : Fin 2 => a / 20) (fun _ => 1)
        (fun x => G.indicator feedbackTest (l⁻¹ • x)) ≤
      ∑ r ∈ F, ordinaryPairWeight U (r.1.val, r.2.val) := by
  intro B U l
  exact feedback_sum_ge_box_of_floor (amin := a) hN he
    (manuscriptWSeed_comparison_admitted hN ht hq).2.1
    (manuscript_feedback_prime_floor hN ht hq)
    G hbox htop hne F hcarrier hweight

private theorem feedback_weight_nonneg {U : ℝ} {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hrest : 0 ≤ 1 - pairPointAt U (p, r) 0 - pairPointAt U (p, r) 1) :
    0 ≤ ordinaryPairWeight U (p, r) := by
  unfold ordinaryPairWeight
  exact mul_nonneg (mul_nonneg
    (one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.two_le)))
    (one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hr.two_le))))
    (one_div_nonneg.mpr hrest)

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

private theorem feedbackPairRegion_bounds {j : Fin 4} {x : Point}
    (hx : x ∈ primeAffineGateRegion (feedbackPairForms j) (feedbackPairBounds j)) :
    (1 / 10 : ℝ) ≤ x 0 ∧ x 0 < 9 / 20 ∧ 1 / 10 ≤ x 1 ∧ x 1 < 9 / 20 := by
  have hd := feedbackPairRegion_subset j hx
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
private theorem feedbackPairRegion_box (j : Fin 4) :
    primeAffineGateRegion (feedbackPairForms j) (feedbackPairBounds j) ⊆ residualBox := by
  intro x hx
  have h := feedbackPairRegion_bounds hx
  apply mem_logPrimeBox.mpr
  intro i
  fin_cases i
  · exact ⟨h.1, h.2.1.trans (by norm_num)⟩
  · exact ⟨h.2.2.1, h.2.2.2.trans (by norm_num)⟩

private theorem feedback_parent_bounds {N : ℕ} (hN : 4 ≤ N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    Real.log (Q / B) / Real.log (N : ℝ) ∈ Icc a 1 ∧
      0 ≤ Theta N Q {B} (fun _ => 1) := by
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let U := Q / (B : ℝ)
  let l := Real.log U / Real.log (N : ℝ)

  have hN' : 1 < N := by omega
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
  have htheta : 0 ≤ Theta N Q {B} (fun _ => 1) :=
    (Theta_pos hN Q {B} (fun _ => 1) (fun d hd => (mem_singleton.mp hd).symm ▸ hB)
      (fun _ _ => zero_le_one) (fun d hd => (mem_singleton.mp hd).symm ▸ hU)
      ⟨B, mem_singleton_self B, zero_lt_one⟩).le
  exact ⟨hl, htheta⟩

set_option maxHeartbeats 1000000 in
/-- The original four pair integrals on an actual common-Q prefix.
The same prime-box estimate applies to both the three- and four-prefix rows. -/
theorem eventually_pair_feedback_mass_ge_of_residual_floor
    {amin : ℝ} (ha : 0 < amin) (ha1 : amin ≤ 1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (B : ℕ) (Q : ℝ), 0 < B →
      1 < Q / (B : ℝ) → Real.log (Q / B) / Real.log (N : ℝ) ∈ Icc amin 1 →
      (∀ p : ℕ, p.Prime → p ∣ B →
        (Real.log (Q / B) / Real.log (N : ℝ)) / (11 / 5) ≤ physicalPrime N p) →
      ∀ (j : Fin 4) (F : Finset (Fin (N + 1) × Fin (N + 1))),
      (∀ r, r ∈ F ↔
        (r.1.val.Prime ∧ r.1.val.Coprime (N * B)) ∧
        (r.2.val.Prime ∧ r.2.val.Coprime (N * B)) ∧
        pairPointAt (Q / B) (r.1.val, r.2.val) ∈
          P2EnhancedSeedActualFeedbackAssembly.supportedPair j) →
      (pairCoefficient j - epsilon) * Theta N Q {B} (fun _ => 1) ≤
        ∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) := by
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
  have hquad : ∀ᶠ N : ℕ in atTop, ∀ j : Fin 4, ∀ l ∈ Icc amin 1,
      pairCoefficient j - epsilon ≤
        actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1)
          (fun x => (G j).indicator feedbackTest (l⁻¹ • x)) := by
    apply eventually_all.mpr
    intro j
    have h := eventually_feedback_affine_lower ha ha1 (feedbackPairForms j) (feedbackPairBounds j)
      (feedbackPairForms_ne j) (feedbackPairRegion_box j) hepsilon
    change ∀ᶠ N : ℕ in atTop, ∀ l ∈ Icc amin 1,
      (∫ x in G j, feedbackTest x * ∏ i, 1 / x i) - epsilon ≤
        actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1)
          (fun x => (G j).indicator feedbackTest (l⁻¹ • x)) at h
    rwa [hI j] at h
  filter_upwards [eventually_ge_atTop (4 : ℕ), hquad] with N hN hquad
  intro he B Q hB hU hl hfloor j F hmem
  have hN' : 1 < N := by omega
  have htheta : 0 ≤ Theta N Q {B} (fun _ => 1) :=
    (Theta_pos hN Q {B} (fun _ => 1) (fun d hd => (mem_singleton.mp hd).symm ▸ hB)
      (fun _ _ => zero_le_one) (fun d hd => (mem_singleton.mp hd).symm ▸ hU)
      ⟨B, mem_singleton_self B, zero_lt_one⟩).le
  have hquad := hquad j _ hl
  have hdistinct : ∀ x ∈ G j, x 0 ≠ x 1 := by
    intro x hx
    have h := (feedbackPairRegion_subset j hx).1
    have hs := P5OriginalFeedbackDomains.W2PairDomain_gates
      P2EnhancedSeedSingletonPrimitive.parameters_geometry j h
    exact ne_of_lt hs.2.1
  have htop (x : Point) (hx : x ∈ G j) (i : Fin 2) : x i < (5 / 11 : ℝ) := by
    have h := feedbackPairRegion_bounds hx
    fin_cases i
    · exact h.2.1.trans (by norm_num)
    · exact h.2.2.2.trans (by norm_num)
  have hfinite := feedback_sum_ge_box_of_floor (amin := amin) hN' he hU hfloor (G j)
    (feedbackPairRegion_box j) htop hdistinct F
    (fun r hp hr _ hx => (hmem r).mpr ⟨hp, hr, feedbackPairRegion_subset j hx⟩)
    (fun r hr => by
      have h := (hmem r).mp hr
      have hg := (P5OriginalFeedbackDomains.W2PairDomain_geometry
        P2EnhancedSeedSingletonPrimitive.parameters_geometry j h.2.2.1).2
      exact feedback_weight_nonneg h.1.1 h.2.1.1 (by linarith only [hg]))
  have hmass :
      (∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) =
        Theta N Q {B} (fun _ => 1) *
          ∑ r ∈ F, ordinaryPairWeight (Q / B) (r.1.val, r.2.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have h := (hmem r).mp hr
    have ho := (P5OriginalFeedbackDomains.W2PairDomain_gates
      P2EnhancedSeedSingletonPrimitive.parameters_geometry j h.2.2.1).2.1
    change Real.log (r.1.val : ℝ) / Real.log (Q / B) <
      Real.log (r.2.val : ℝ) / Real.log (Q / B) at ho
    have hord : r.1.val < r.2.val := by
      exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr h.1.1.pos)
        (Nat.cast_pos.mpr h.2.1.1.pos)).mp
        ((div_lt_div_iff_of_pos_right (Real.log_pos hU)).mp ho)
    have hc : r.2.val.Coprime r.1.val := h.2.1.1.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt hord) (Nat.le_of_dvd h.1.1.pos hd))
    have hcr : r.2.val.Coprime (N * (B * r.1.val)) := by
      rw [← mul_assoc]
      exact Nat.coprime_mul_iff_right.mpr ⟨h.2.1.2, hc⟩
    exact feedbackTheta_eq_of_coprime
      (N := N) (B := B) (Q := Q) (p := (r.1.val, r.2.val))
      hN' he hB hU h.1.1 h.2.1.1 h.1.2 hcr
  rw [hmass, mul_comm (pairCoefficient j - epsilon)]
  exact mul_le_mul_of_nonneg_left (hquad.trans hfinite) htheta

/-- The original initial residual-floor instance. -/
theorem eventually_pair_feedback_mass_ge_of_carrier
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (B : ℕ) (Q : ℝ), 0 < B →
      1 < Q / (B : ℝ) → Real.log (Q / B) / Real.log (N : ℝ) ∈ Icc a 1 →
      (∀ p : ℕ, p.Prime → p ∣ B →
        (Real.log (Q / B) / Real.log (N : ℝ)) / (11 / 5) ≤ physicalPrime N p) →
      ∀ (j : Fin 4) (F : Finset (Fin (N + 1) × Fin (N + 1))),
      (∀ r, r ∈ F ↔
        (r.1.val.Prime ∧ r.1.val.Coprime (N * B)) ∧
        (r.2.val.Prime ∧ r.2.val.Coprime (N * B)) ∧
        pairPointAt (Q / B) (r.1.val, r.2.val) ∈
          P2EnhancedSeedActualFeedbackAssembly.supportedPair j) →
      (pairCoefficient j - epsilon) * Theta N Q {B} (fun _ => 1) ≤
        ∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) :=
  eventually_pair_feedback_mass_ge_of_residual_floor (amin := a) (by norm_num [a]) (by norm_num [a]) hepsilon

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
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_pair_feedback_mass_ge_of_carrier hepsilon]
    with N hN hmass
  intro he E t ht q hq j
  have hN' : 1 < N := by omega
  obtain ⟨hB, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN' ht hq
  obtain ⟨hl, _⟩ := feedback_parent_bounds hN ht hq
  exact hmass he _ _ hB hU hl (manuscript_feedback_prime_floor hN' ht hq)
    j _ (fun r => mem_manuscriptWSeedFeedbackPairs hN' ht hq j r)


open P2EnhancedSeedSingletonPrimitive (uStar cap profile s0 singletonLogKernel)
open P2EnhancedSeedActualFeedbackAssembly (singletonCoefficient)

private def singletonForms : Fin 4 → Point →L[ℝ] ℝ :=
  ![-xCoord, xCoord, -xCoord - (16 / 5 : ℝ) • yCoord, yCoord]

private def singletonBounds (j : Fin 3) : Fin 4 → ℝ := ![-uStar, cap j, -1, a0]

private def singletonRegion (j : Fin 3) : Set Point :=
  primeAffineGateRegion singletonForms (singletonBounds j)

private theorem singletonForms_ne (i : Fin 4) : singletonForms i ≠ 0 := by
  intro h
  have h' := congrArg (fun f : Point →L[ℝ] ℝ => f ![1, 2]) h
  fin_cases i <;> norm_num [singletonForms, xCoord, yCoord] at h'

private theorem singletonRegion_iff (j : Fin 3) (x : Point) :
    x ∈ singletonRegion j ↔ x 0 ∈ Ioo uStar (cap j) ∧ x 1 ∈ Ioo ((1 - x 0) / (16 / 5)) a0 := by
  norm_num [singletonRegion, primeAffineGateRegion, Fin.forall_fin_succ,
    singletonForms, singletonBounds, xCoord, yCoord, Set.mem_Ioo]
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 16 / 5)]
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    exact ⟨⟨h₀, h₁⟩, by linarith only [h₂], h₃⟩
  · rintro ⟨⟨h₀, h₁⟩, h₂, h₃⟩
    exact ⟨h₀, h₁, by linarith only [h₂], h₃⟩

private theorem singletonRegion_box (j : Fin 3) : singletonRegion j ⊆ residualBox := by
  intro x hx
  obtain ⟨hu, hv⟩ := (singletonRegion_iff j x).mp hx
  have hcap := (P2EnhancedSeedSingletonPrimitive.literal_bounds j).2.2.2.1
  have h₀ : (1 / 10 : ℝ) ≤ x 0 := by norm_num [uStar] at hu; linarith only [hu.1]
  have h₁ : x 0 < (23 / 50 : ℝ) := (hu.2.trans_le hcap).trans (by norm_num)
  have h₂ : (1 / 10 : ℝ) ≤ x 1 := by
    have hx := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 16 / 5)).mp hv.1
    linarith only [hu.2.trans_le hcap, hx]
  have h₃ : x 1 < (23 / 50 : ℝ) := hv.2.trans (by norm_num [a0])
  apply mem_logPrimeBox.mpr
  intro i
  fin_cases i
  · exact ⟨h₀, h₁⟩
  · exact ⟨h₂, h₃⟩

private theorem singleton_inner_integral {j : Fin 3} {u : ℝ} (hu : u ∈ Ioo uStar (cap j)) :
    (∫ v in Ioo ((1 - u) / (16 / 5)) a0, P2EnhancedSeedPairD6Primitive.pairKernel ![u, v]) =
      singletonLogKernel u := by
  have huHi := hu.2.trans_le (P2EnhancedSeedSingletonPrimitive.literal_bounds j).2.2.2.1
  have hu0 : 0 < u := (by norm_num [uStar] : 0 < uStar).trans hu.1
  have h₁ : 0 < 1 - u := by linarith only [huHi]
  have hl : 0 < (1 - u) / (16 / 5 : ℝ) := div_pos h₁ (by norm_num)
  have hlr : (1 - u) / (16 / 5) ≤ a0 := by
    have h := hu.1
    norm_num [uStar, a0] at h ⊢
    linarith only [h]
  have hr : a0 < 1 - u := by norm_num [a0]; linarith only [huHi]
  have h := P2EnhancedSeedPairD6Primitive.pair_inner_log_integral hu0 hl hlr hr
  simp only [P2EnhancedSeedPairD6Primitive.pairKernel, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h]
  have harg : a0 * (1 - u - (1 - u) / (16 / 5)) /
      ((1 - u) / (16 / 5) * (1 - u - a0)) = S / (profile u - 1) := by
    have hrem : 0 < 1 - u - a0 := sub_pos.mpr hr
    have hprofile : 0 < profile u - 1 := by
      have hh := P2EnhancedSeedSingletonPrimitive.profile_gt_two huHi.le
      linarith only [hh]
    dsimp only [P2EnhancedSeedSingletonPrimitive.S, profile, s0, a0] at hrem hprofile ⊢
    field_simp [h₁.ne', hrem.ne', hprofile.ne']
    ring
  rw [harg, singletonLogKernel]
  ring

/-- The nested physical prime window integrates to the original singleton
logarithm, by the existing pair antiderivative on its actual slice. -/
private theorem singletonRegion_integral (j : Fin 3) :
    (∫ x in singletonRegion j, feedbackTest x * ∏ i, 1 / x i) = singletonCoefficient j := by
  let K := P2EnhancedSeedPairD6Primitive.pairKernel
  have hpoint (x : Point) (hx : x ∈ singletonRegion j) :
      feedbackTest x * (∏ i, 1 / x i) = K x := by
    rw [feedbackTest_eq (singletonRegion_box j hx)]
    simp only [K, P2EnhancedSeedPairD6Primitive.pairKernel, Fin.prod_univ_two, div_eq_mul_inv,
      mul_inv_rev, one_mul]
    ring
  have hG : MeasurableSet (singletonRegion j) := measurableSet_primeAffineGateRegion _ _
  have hK : IntegrableOn K (singletonRegion j) :=
    ((integrableOn_logPrimeBox_test_cube (by norm_num : (0 : ℝ) < 1 / 10) feedbackTest
      feedbackTest_continuous.continuousOn (b := 23 / 50)).mono_set (singletonRegion_box j)).congr_fun hpoint hG
  let F := (singletonRegion j).indicator K
  have hF : Integrable F := hK.integrable_indicator hG
  have htwo : (∫ x : Point, F x) = ∫ u : ℝ, ∫ v : ℝ, F ![u, v] := by
    calc
      _ = ∫ u : ℝ, ∫ v : ℝ, ∫ z : Fin 0 → ℝ, F (Fin.cons u (Fin.cons v z)) :=
        integral_fin_pair F hF
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with u
        apply integral_congr_ae
        filter_upwards [] with v
        rw [integral_fin_zero]
        rfl
  have hFibre (u v : ℝ) : F ![u, v] = (Ioo uStar (cap j)).indicator
      (fun u => (Ioo ((1 - u) / (16 / 5)) a0).indicator (fun v => K ![u, v]) v) u := by
    by_cases hu : u ∈ Ioo uStar (cap j) <;>
      by_cases hv : v ∈ Ioo ((1 - u) / (16 / 5)) a0 <;>
      simp only [F, indicator_apply, singletonRegion_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, hu, hv, and_true, and_false, if_true, if_false]
  calc
    _ = ∫ x in singletonRegion j, K x := setIntegral_congr_fun hG hpoint
    _ = ∫ x : Point, F x := (integral_indicator hG).symm
    _ = ∫ u : ℝ, ∫ v : ℝ, F ![u, v] := htwo
    _ = ∫ u : ℝ, (Ioo uStar (cap j)).indicator singletonLogKernel u := by
      apply integral_congr_ae
      filter_upwards [] with u
      by_cases hu : u ∈ Ioo uStar (cap j)
      · simp_rw [hFibre, indicator_of_mem hu]
        rw [integral_indicator measurableSet_Ioo]
        exact singleton_inner_integral hu
      · simp_rw [hFibre, indicator_of_notMem hu, integral_zero]
    _ = ∫ u in Ioo uStar (cap j), singletonLogKernel u := integral_indicator measurableSet_Ioo
    _ = _ := setIntegral_congr_set Ioo_ae_eq_Icc

set_option maxHeartbeats 1000000 in
/-- The original three nested singleton masses on a common-Q parent carrier.
The same physical integral and endpoint convention serve F084 and F086. -/
theorem eventually_singleton_feedback_mass_ge_of_residual_floor
    {amin : ℝ} (ha : 0 < amin) (ha1 : amin ≤ 1)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (B : ℕ) (Q : ℝ), 0 < B →
      1 < Q / (B : ℝ) → Real.log (Q / B) / Real.log (N : ℝ) ∈ Icc amin 1 →
      (∀ p : ℕ, p.Prime → p ∣ B →
        (Real.log (Q / B) / Real.log (N : ℝ)) / (11 / 5) ≤ physicalPrime N p) →
      ∀ (j : Fin 3) (F : Finset (Fin (N + 1) × Fin (N + 1))),
      (∀ r, r ∈ F ↔
        (r.1.val.Prime ∧ r.1.val.Coprime (N * B)) ∧
        (r.2.val.Prime ∧ r.2.val.Coprime (N * (B * r.1.val))) ∧
        let x := pairPointAt (Q / B) (r.1.val, r.2.val)
        x 0 ∈ Ioo a0 (cap j) ∧ (1 - x 0) / (16 / 5) ≤ x 1 ∧ x 1 < a0) →
      (singletonCoefficient j - epsilon) * Theta N Q {B} (fun _ => 1) ≤
        ∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) := by
  have hquad : ∀ᶠ N : ℕ in atTop, ∀ j : Fin 3, ∀ l ∈ Icc amin 1,
      singletonCoefficient j - epsilon ≤
        actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1)
          (fun x => (singletonRegion j).indicator feedbackTest (l⁻¹ • x)) := by
    apply eventually_all.mpr
    intro j
    have h := eventually_feedback_affine_lower ha ha1 singletonForms (singletonBounds j)
      singletonForms_ne (singletonRegion_box j) hepsilon
    change ∀ᶠ N : ℕ in atTop, ∀ l ∈ Icc amin 1,
      (∫ x in singletonRegion j, feedbackTest x * ∏ i, 1 / x i) - epsilon ≤
        actualPrimeBoxTestSum N (fun _ : Fin 2 => amin / 20) (fun _ => 1)
          (fun x => (singletonRegion j).indicator feedbackTest (l⁻¹ • x)) at h
    rwa [singletonRegion_integral j] at h
  filter_upwards [eventually_ge_atTop (4 : ℕ), hquad] with N hN hquad
  intro he B Q hB hU hl hfloor j F hmem
  have hN' : 1 < N := by omega
  have htheta : 0 ≤ Theta N Q {B} (fun _ => 1) :=
    (Theta_pos hN Q {B} (fun _ => 1) (fun d hd => (mem_singleton.mp hd).symm ▸ hB)
      (fun _ _ => zero_le_one) (fun d hd => (mem_singleton.mp hd).symm ▸ hU)
      ⟨B, mem_singleton_self B, zero_lt_one⟩).le
  have hquad := hquad j _ hl
  have htop (x : Point) (hx : x ∈ singletonRegion j) (i : Fin 2) : x i < (5 / 11 : ℝ) := by
    obtain ⟨hu, hv⟩ := (singletonRegion_iff j x).mp hx
    fin_cases i
    · exact hu.2.trans_le (P2EnhancedSeedSingletonPrimitive.literal_bounds j).2.2.2.1
    · exact hv.2.trans (by norm_num [a0])
  have hdistinct : ∀ x ∈ singletonRegion j, x 0 ≠ x 1 := by
    intro x hx
    obtain ⟨hu, hv⟩ := (singletonRegion_iff j x).mp hx
    exact ne_of_gt (hv.2.trans ((P2EnhancedSeedSingletonPrimitive.literal_bounds j).2.1.trans hu.1))
  have hfinite := feedback_sum_ge_box_of_floor (amin := amin) hN' he hU hfloor
    (singletonRegion j) (singletonRegion_box j) htop hdistinct F
    (fun r hp hr hcop hx => by
      obtain ⟨hu, hv⟩ := (singletonRegion_iff j _).mp hx
      refine (hmem r).mpr
        ⟨hp, ⟨hr.1, ?_⟩, ⟨(P2EnhancedSeedSingletonPrimitive.literal_bounds j).2.1.trans hu.1, hu.2⟩,
          hv.1.le, hv.2⟩
      rw [← mul_assoc]
      exact Nat.coprime_mul_iff_right.mpr ⟨hr.2, hcop⟩)
    (fun r hr => by
      have h := (hmem r).mp hr
      have hu := h.2.2.1.2.trans_le (P2EnhancedSeedSingletonPrimitive.literal_bounds j).2.2.2.1
      have hv := h.2.2.2.2
      change pairPointAt (Q / B) (r.1.val, r.2.val) 1 < (50 / 227 : ℝ) at hv
      exact feedback_weight_nonneg h.1.1 h.2.1.1 (by linarith only [hu, hv]))
  have hmass :
      (∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) =
        Theta N Q {B} (fun _ => 1) *
          ∑ r ∈ F, ordinaryPairWeight (Q / B) (r.1.val, r.2.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have h := (hmem r).mp hr
    exact feedbackTheta_eq_of_coprime
      (N := N) (B := B) (Q := Q) (p := (r.1.val, r.2.val))
      hN' he hB hU h.1.1 h.2.1.1 h.1.2 h.2.1.2
  rw [hmass, mul_comm (singletonCoefficient j - epsilon)]
  exact mul_le_mul_of_nonneg_left (hquad.trans hfinite) htheta

/-- The original initial residual-floor instance. -/
theorem eventually_singleton_feedback_mass_ge_of_carrier
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (B : ℕ) (Q : ℝ), 0 < B →
      1 < Q / (B : ℝ) → Real.log (Q / B) / Real.log (N : ℝ) ∈ Icc a 1 →
      (∀ p : ℕ, p.Prime → p ∣ B →
        (Real.log (Q / B) / Real.log (N : ℝ)) / (11 / 5) ≤ physicalPrime N p) →
      ∀ (j : Fin 3) (F : Finset (Fin (N + 1) × Fin (N + 1))),
      (∀ r, r ∈ F ↔
        (r.1.val.Prime ∧ r.1.val.Coprime (N * B)) ∧
        (r.2.val.Prime ∧ r.2.val.Coprime (N * (B * r.1.val))) ∧
        let x := pairPointAt (Q / B) (r.1.val, r.2.val)
        x 0 ∈ Ioo a0 (cap j) ∧ (1 - x 0) / (16 / 5) ≤ x 1 ∧ x 1 < a0) →
      (singletonCoefficient j - epsilon) * Theta N Q {B} (fun _ => 1) ≤
        ∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) :=
  eventually_singleton_feedback_mass_ge_of_residual_floor (amin := a) (by norm_num [a]) (by norm_num [a]) hepsilon

/-- All three nested singleton coefficients are supported by their actual
five-prime moduli at the original residual levels. -/
theorem eventually_manuscriptWSeed_singleton_feedback_mass_ge
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 3,
      let B := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      (singletonCoefficient j - epsilon) * Theta N Q {B} (fun _ => 1) ≤
        ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j,
          Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    eventually_singleton_feedback_mass_ge_of_carrier hepsilon] with N hN hmass
  intro he E t ht q hq j
  have hN' : 1 < N := by omega
  obtain ⟨hB, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN' ht hq
  obtain ⟨hl, _⟩ := feedback_parent_bounds hN ht hq
  exact hmass he _ _ hB hU hl (manuscript_feedback_prime_floor hN' ht hq)
    j _ (fun r => mem_manuscriptWSeedFeedbackSingles hN' ht hq j r)

/-- The original 13/100 feedback coefficient is paid on the seven actual
integer carriers. Each occurrence is counted with its own tag and the
original factor 1/5 is applied once. -/
theorem eventually_manuscriptWSeed_feedback_mass_ge :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t,
      let B := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      (13 / 100 : ℝ) * Theta N Q {B} (fun _ => 1) ≤
        ((∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j,
          Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) +
         (∑ j : Fin 4, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j,
          Theta N Q {B * r.1.val * r.2.val} (fun _ => 1))) / 5 := by
  let L := P2EnhancedSeedActualFeedbackAssembly.lambda
  have hL : (13 / 100 : ℝ) < L := P2SeedFeedbackOriginalNumerical.actual_lambda_gt_thirteen_hundredths
  let epsilon := (L - 13 / 100) / 2
  have hepsilon : 0 < epsilon := half_pos (sub_pos.mpr hL)
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_manuscriptWSeed_singleton_feedback_mass_ge hepsilon,
    eventually_manuscriptWSeed_pair_feedback_mass_ge hepsilon] with N hN hs hp
  intro he E t ht q hq
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let theta := Theta N Q {B} (fun _ => 1)
  have htheta : 0 ≤ theta := (feedback_parent_bounds hN ht hq).2
  have hpay : (13 / 100 : ℝ) ≤ L - (7 / 5) * epsilon := by
    dsimp only [epsilon]
    linarith only [hL]
  change (13 / 100 : ℝ) * theta ≤ _
  calc
    _ ≤ (L - (7 / 5) * epsilon) * theta := mul_le_mul_of_nonneg_right hpay htheta
    _ = ((∑ j : Fin 3, (singletonCoefficient j - epsilon) * theta) +
        (∑ j : Fin 4, (pairCoefficient j - epsilon) * theta)) / 5 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_four]
      dsimp only [L, P2EnhancedSeedActualFeedbackAssembly.lambda]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add (Finset.sum_le_sum fun j _ => hs he E t ht q hq j)
        (Finset.sum_le_sum fun j _ => hp he E t ht q hq j)) (by norm_num)


end

end ImbalancedChen.P5U6CausalLevelGeometry
