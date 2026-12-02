import ImbalancedChen.Part3CompactCuspParabolicL2
import ImbalancedChen.Part3OriginalScaledSeed
import ImbalancedChen.Part3PrescribedLogTensorWindows

namespace ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202

noncomputable section

open Set Topology Matrix
open scoped UpperHalfPlane Pointwise MatrixGroups
open ImbalancedChen.Part3.Gamma0EffectiveActionKernel20261024z
open ImbalancedChen.Part3.Gamma0EffectiveFiniteUnfolding20261025a
open ImbalancedChen.Part3.Gamma0CompactGlobalOverlap20261025a
open ImbalancedChen.Part3.Gamma0CompactTensorPoincareLocalFinite20261025a
open ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110 (scaledSeed)
open ImbalancedChen.Part3.PrescribedLogTensorWindows20261112

/-- A closed unit-width rectangle containing both actual prescribed probes. -/
def probeRectangle (T : ℝ) : Set ℍ :=
  {z | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc T⁻¹ T}

theorem probeRectangle_isCompact {T : ℝ} (hT : 0 < T) :
    IsCompact (probeRectangle T) := by
  apply UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
  have heq : ((↑) : ℍ → ℂ) '' probeRectangle T =
      (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' (Icc (0 : ℝ) 1 ×ˢ Icc T⁻¹ T) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z.re, z.im), hz, Complex.ext rfl rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨⟨p.1, p.2⟩, (inv_pos.mpr hT).trans_le hp.2.1⟩, hp, rfl⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

private theorem row_bounds {T L : ℝ} (hT : 0 < T) (hT₁ : 1 ≤ T)
    {z : ℍ} (hz : z ∈ probeRectangle T) {a b : ℝ}
    (hL : ‖(a : ℂ) * (z : ℂ) + (b : ℂ)‖ ≤ L) :
    |a| ≤ L * T ∧ |b| ≤ 2 * L * T := by
  let w : ℂ := (a : ℂ) * (z : ℂ) + (b : ℂ)
  have hi := (Complex.abs_im_le_norm w).trans hL
  have hr := (Complex.abs_re_le_norm w).trans hL
  change |w.im| ≤ L at hi
  change |w.re| ≤ L at hr
  have him : w.im = a * z.im := by simp [w, Complex.mul_im]
  have hre : w.re = a * z.re + b := by simp [w, Complex.mul_re]
  rw [him, abs_mul, abs_of_pos z.im_pos] at hi
  have ha : |a| ≤ L * T := by
    apply (div_le_iff₀ hT).mp
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hz.2.1 (abs_nonneg a)).trans hi
  refine ⟨ha, ?_⟩
  have hx : |a| * |z.re| ≤ L * T := by
    rw [abs_of_nonneg hz.1.1]
    exact (mul_le_mul_of_nonneg_left hz.1.2 (abs_nonneg a)).trans
      (by simpa using ha)
  have hL₀ : 0 ≤ L := (norm_nonneg w).trans hL
  have hLT : L ≤ L * T := by
    simpa using mul_le_mul_of_nonneg_left hT₁ hL₀
  calc
    |b| = |w.re - a * z.re| := by rw [hre, add_sub_cancel_left]
    _ ≤ |w.re| + |a * z.re| := abs_sub _ _
    _ ≤ 2 * L * T := by rw [abs_mul]; linarith

private theorem sl_entries_of_rectangle {T : ℝ} (hT : 1 ≤ T)
    (g : SL(2, ℤ)) {z : ℍ} (hz : z ∈ probeRectangle T)
    (hw : g • z ∈ probeRectangle T) (i j : Fin 2) :
    |(g i j : ℝ)| ≤ 4 * T ^ 3 := by
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  let w := g • z
  let D : ℂ := ((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ)
  let A : ℂ := ((g 0 0 : ℝ) : ℂ) * (z : ℂ) + ((g 0 1 : ℝ) : ℂ)
  have hD_eq : D = UpperHalfPlane.denom g z := rfl
  have hD₀ : D ≠ 0 := hD_eq ▸ UpperHalfPlane.denom_ne_zero g z
  have hn : w.im * ‖D‖ ^ 2 = z.im := by
    dsimp only [w]
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.sq_norm, hD_eq,
      div_mul_cancel₀ _ (by simp)]
  have hD : ‖D‖ ≤ T := by
    apply (sq_le_sq₀ (norm_nonneg D) hT₀.le).mp
    have h := (mul_le_mul_of_nonneg_right hw.2.1 (sq_nonneg ‖D‖)).trans
      (hn.le.trans hz.2.2)
    rw [mul_comm, ← div_eq_mul_inv] at h
    simpa [pow_two] using (div_le_iff₀ hT₀).mp h
  have hA_eq : A = (w : ℂ) * D := by
    have he : (w : ℂ) = A / D := UpperHalfPlane.coe_specialLinearGroup_apply g z
    rw [he, div_mul_cancel₀ _ hD₀]
  have hA : ‖A‖ ≤ 2 * T ^ 2 := by
    have hw_norm : ‖(w : ℂ)‖ ≤ 2 * T := by
      have hh := Complex.norm_le_abs_re_add_abs_im (w : ℂ)
      change ‖(w : ℂ)‖ ≤ |w.re| + |w.im| at hh
      rw [abs_of_nonneg hw.1.1, abs_of_pos w.im_pos] at hh
      linarith [hw.1.2, hw.2.2]
    rw [hA_eq, norm_mul]
    simpa [pow_two, mul_assoc] using
      mul_le_mul hw_norm hD (norm_nonneg D) (by positivity : 0 ≤ 2 * T)
  obtain ⟨hc, hd⟩ := row_bounds hT₀ hT hz hD
  obtain ⟨ha, hb⟩ := row_bounds hT₀ hT hz hA
  have hT₂ : T ^ 2 ≤ T ^ 3 := by
    simpa [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_left hT (sq_nonneg T)
  fin_cases i <;> fin_cases j
  · change |(g 0 0 : ℝ)| ≤ _
    linarith only [show |(g 0 0 : ℝ)| ≤ 2 * T ^ 3 by simpa [pow_succ, mul_assoc] using ha,
      show 0 ≤ T ^ 3 by positivity]
  · change |(g 0 1 : ℝ)| ≤ _
    convert hb using 1; ring
  · change |(g 1 0 : ℝ)| ≤ _
    linarith only [show |(g 1 0 : ℝ)| ≤ T ^ 2 by simpa [pow_two] using hc,
      hT₂, show 0 ≤ T ^ 3 by positivity]
  · change |(g 1 1 : ℝ)| ≤ _
    linarith only [show |(g 1 1 : ℝ)| ≤ 2 * T ^ 2 by simpa [pow_two, mul_assoc] using hd,
      hT₂, show 0 ≤ T ^ 3 by positivity]

/-- Bound the actual effective transporter by its four integral matrix entries. -/
theorem probeRectangle_transporter_card (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (compactTransporter N (probeRectangle T)).ncard ≤
      (2 * ⌈4 * T ^ 3⌉₊ + 1) ^ 4 := by
  classical
  let M : ℕ := ⌈4 * T ^ 3⌉₊
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let S := compactTransporter N (probeRectangle T)
  let : Fintype S := (finite_effective_compact_hits N
    (probeRectangle_isCompact (zero_lt_one.trans_le hT))
    (probeRectangle_isCompact (zero_lt_one.trans_le hT))).fintype
  let entry (q : S) (i j : Fin 2) : I :=
    ⟨(effectiveRepresentative N q : SL(2, ℤ)) i j, by
      obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := q.property
      have h := sl_entries_of_rectangle hT
        (effectiveRepresentative N q : SL(2, ℤ)) hz hw i j
      have hle : |(effectiveRepresentative N q : SL(2, ℤ)) i j| ≤ (M : ℤ) := by
        exact_mod_cast h.trans (Nat.le_ceil (4 * T ^ 3))
      simpa only [I, Finset.mem_Icc] using abs_le.mp hle⟩
  have hi : Function.Injective entry := by
    intro q r h
    apply Subtype.ext
    rw [← effectiveRepresentative_class N q, ← effectiveRepresentative_class N r]
    congr 1
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact congrArg Subtype.val (congrFun (congrFun h i) j)
  have hc := Fintype.card_le_of_injective entry hi
  have hI : Fintype.card I = 2 * M + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  rw [Set.fintypeCard_eq_ncard] at hc
  simpa [Fintype.card_fun, hI, ← pow_mul, S, M] using hc

/-- Uniform orbit count at every point for the actual effective action. -/
theorem probeRectangle_hits (N : ℕ) {T : ℝ} (hT : 1 ≤ T) (z : ℍ) :
    (compactHitSet N (probeRectangle T) z).Finite ∧
      (compactHitSet N (probeRectangle T) z).ncard ≤
      (2 * ⌈4 * T ^ 3⌉₊ + 1) ^ 4 := by
  obtain ⟨hf, hc⟩ := compact_hits_finite_and_card_le N
    (probeRectangle_isCompact (zero_lt_one.trans_le hT)) z
  exact ⟨hf, hc.trans (probeRectangle_transporter_card N hT)⟩

open ImbalancedChen.Part3.CompactCuspParabolicL220261025a
open ImbalancedChen.Part3.GammaInfinityTranslationStrip20261025a

/-- The constant multiplying the prescribed logarithmic height scale. -/
def probeHeightConstant (m : ℤ) : ℝ :=
  max 1 (max (|(m : ℝ)| * Real.exp 2) (Real.exp 2 / |(m : ℝ)|))

theorem probeHeightConstant_ge_one (m : ℤ) : 1 ≤ probeHeightConstant m :=
  le_max_left _ _

theorem prescribed_probe_height {m : ℤ} (hm : m ≠ 0) (right : Bool) (i k : ℤ)
    {y : ℝ} (hy : scaledSeed m (if right then rightPattern i k else pattern i k) y ≠ 0) :
    y ∈ Icc ((probeHeightConstant m * Real.exp |(i : ℝ)|)⁻¹)
      (probeHeightConstant m * Real.exp |(i : ℝ)|) := by
  let c := |(m : ℝ)|
  let B := Real.exp |(i : ℝ)|
  have hc : 0 < c := abs_pos.mpr (by exact_mod_cast hm)
  have hB : 0 < B := Real.exp_pos _
  have hp : pattern i k (c * y) ≠ 0 := by
    intro h
    apply hy
    cases right <;> simp [scaledSeed, rightPattern, c, h]
  have hs := pattern_support i k (subset_tsupport _ hp)
  change Real.exp ((i : ℝ) - 2) ≤ c * y ∧ c * y ≤ Real.exp ((i : ℝ) + 2) at hs
  have hbot : (B * Real.exp 2)⁻¹ ≤ c * y := by
    have e : (B * Real.exp 2)⁻¹ = Real.exp (-|(i : ℝ)| - 2) := by
      rw [show -|(i : ℝ)| - 2 = -(|(i : ℝ)| + 2) by ring, Real.exp_neg, Real.exp_add]
    rw [e]
    exact (Real.exp_le_exp.mpr (sub_le_sub_right (neg_abs_le (i : ℝ)) 2)).trans hs.1
  have htop : c * y ≤ B * Real.exp 2 := by
    rw [← Real.exp_add]
    exact hs.2.trans (Real.exp_le_exp.mpr (add_le_add_left (le_abs_self (i : ℝ)) 2))
  have hcl : c * Real.exp 2 ≤ probeHeightConstant m :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hcr : Real.exp 2 / c ≤ probeHeightConstant m :=
    (le_max_right _ _).trans (le_max_right _ _)
  change (probeHeightConstant m * B)⁻¹ ≤ y ∧ y ≤ probeHeightConstant m * B
  constructor
  · have he : (c * Real.exp 2 * B)⁻¹ * c = (B * Real.exp 2)⁻¹ := by
      field_simp
    apply (mul_le_mul_iff_left₀ hc).mp
    rw [mul_comm y c]
    apply le_trans _ hbot
    rw [← he]
    apply mul_le_mul_of_nonneg_right _ hc.le
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hcl hB.le)
  · have he : c * (Real.exp 2 / c * B) = B * Real.exp 2 := by
      field_simp
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [← he] at htop
    exact htop.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcr hB.le) hc.le)

/-- Support of the original half-open strip seed, with the original scaled
left probe or conjugate right probe. -/
theorem prescribed_strip_support {m : ℤ} (hm : m ≠ 0) (right : Bool) (i k : ℤ) :
    Function.support (cuspStripSeed m
      (scaledSeed m (if right then rightPattern i k else pattern i k))) ⊆
      probeRectangle (probeHeightConstant m * Real.exp |(i : ℝ)|) := by
  intro z hz
  have hzstrip : z ∈ strip := by
    by_contra h
    exact hz (by simp [cuspStripSeed, h])
  have hy : scaledSeed m (if right then rightPattern i k else pattern i k) z.im ≠ 0 := by
    intro h
    apply hz
    rw [cuspStripSeed, indicator_of_mem hzstrip]
    have ht := fourierRadialSeed_norm m
      (scaledSeed m (if right then rightPattern i k else pattern i k)) z
    exact norm_eq_zero.mp (ht.trans (by rw [h, norm_zero]))
  exact ⟨⟨hzstrip.1, hzstrip.2.le⟩, prescribed_probe_height hm right i k hy⟩

theorem prescribed_scaled_probe_norm_le (m : ℤ) (right : Bool) (i k : ℤ) (y : ℝ) :
    ‖scaledSeed m (if right then rightPattern i k else pattern i k) y‖ ≤
      (Real.sqrt |(m : ℝ)|)⁻¹ := by
  have hp (k' : ℤ) : ‖pattern i k' (|(m : ℝ)| * y)‖ ≤ 1 := by
    rw [pattern_norm]
    split
    · exact (win_bounds _).2
    · exact zero_le_one
  rw [scaledSeed, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h := inv_nonneg.mpr (Real.sqrt_nonneg |(m : ℝ)|)
  calc
    _ ≤ (Real.sqrt |(m : ℝ)|)⁻¹ * 1 := by
      apply mul_le_mul_of_nonneg_left _ h
      cases right
      · exact hp k
      · simpa only [Bool.true_eq, if_true, right_norm] using hp 0
    _ = _ := mul_one _

open ImbalancedChen.Part3.Gamma0ComplexL1PoincareUnfolding20261025a

private theorem overlapBound_le {T : ℝ} (hT : 1 ≤ T) :
    ((2 * ⌈4 * T ^ 3⌉₊ + 1 : ℕ) : ℝ) ^ 4 ≤ 11 ^ 4 * T ^ 12 := by
  have hT₀ := zero_lt_one.trans_le hT
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * T ^ 3 by positivity)
  have ha : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hT
  have hb : ((2 * ⌈4 * T ^ 3⌉₊ + 1 : ℕ) : ℝ) ≤ 11 * T ^ 3 := by
    push_cast
    linarith
  calc
    _ ≤ (11 * T ^ 3) ^ 4 := pow_le_pow_left₀ (by positivity) hb 4
    _ = _ := by ring

/-- The actual full strip trace grows at most exponentially in the original
log-window index, with a bound independent of the Fourier label and point. -/
theorem prescribed_strip_trace_bound (N : ℕ) {m : ℤ} (hm : m ≠ 0)
    (right : Bool) (i k : ℤ) (z : ℍ) :
    ‖complexSeedTrace N
      (cuspStripSeed m (scaledSeed m (if right then rightPattern i k else pattern i k))) z‖ ≤
    (11 ^ 4 * (probeHeightConstant m) ^ 12 * (Real.sqrt |(m : ℝ)|)⁻¹) *
      Real.exp (12 * |(i : ℝ)|) := by
  classical
  let T := probeHeightConstant m * Real.exp |(i : ℝ)|
  let f := cuspStripSeed m (scaledSeed m (if right then rightPattern i k else pattern i k))
  let B := (Real.sqrt |(m : ℝ)|)⁻¹
  have hB : 0 ≤ B := by positivity
  have hT : 1 ≤ T := by
    exact one_le_mul_of_one_le_of_one_le (probeHeightConstant_ge_one m)
      (Real.one_le_exp (abs_nonneg _))
  obtain ⟨hf, hcard⟩ := probeRectangle_hits N hT z
  let S := hf.toFinset
  have hs (q : effectiveGamma0 N) (hq : q ∉ S) :
      f (effectiveMatrixAction N q z) = 0 := by
    by_contra h
    exact hq (hf.mem_toFinset.mpr (prescribed_strip_support hm right i k h))
  have hmax (w : ℍ) : ‖f w‖ ≤ B := by
    by_cases hw : w ∈ strip
    · change ‖cuspStripSeed m _ w‖ ≤ B
      rw [cuspStripSeed, indicator_of_mem hw, fourierRadialSeed_norm]
      exact prescribed_scaled_probe_norm_le m right i k w.im
    · simpa [f, cuspStripSeed, hw] using hB
  have hSc : (S.card : ℝ) ≤ 11 ^ 4 * T ^ 12 := by
    have hh := hcard
    rw [Set.ncard_eq_toFinset_card _ hf] at hh
    have hcast : (S.card : ℝ) ≤ ((2 * ⌈4 * T ^ 3⌉₊ + 1 : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast hh
    exact hcast.trans (overlapBound_le hT)
  change ‖∑' q : effectiveGamma0 N, f (effectiveMatrixAction N q z)‖ ≤ _
  calc
    _ = ‖∑ q ∈ S, f (effectiveMatrixAction N q z)‖ := by rw [tsum_eq_sum hs]
    _ ≤ ∑ q ∈ S, ‖f (effectiveMatrixAction N q z)‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ S, B := Finset.sum_le_sum (fun q _ => hmax _)
    _ = (S.card : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ 11 ^ 4 * T ^ 12 * B := mul_le_mul_of_nonneg_right hSc hB
    _ = _ := by
      unfold T B
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring

end

end ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202
