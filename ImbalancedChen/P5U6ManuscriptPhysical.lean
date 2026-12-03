import ImbalancedChen.P5U6ManuscriptAdoptedNumerical
import ImbalancedChen.P5OriginalU5H248ActiveCells
import ImbalancedChen.CurrentChenP5CausalPrimeCorrectionPayment
import ImbalancedChen.CurrentChenP5CausalRhoFactorization
import ImbalancedChen.ActualRosserPrefixDeletion
import ImbalancedChen.AffinePrimeWallReserve
import ImbalancedChen.UniformPrimeTail
import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

/-! The original F084 pair selector receives the same physical lower
coefficient in the density projection and in the signed prime sum. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

open Filter Topology Set
open scoped Classical BigOperators
open P5SelectedMaskTransport (sixthSupport sixthWeight)
open P5CausalPrimeCorrectionPayment (Active cutoff pairMainAndSigned pairCorrectionCost
  quotient_primitive_lower_sub_active_cost eventually_uniform_pairCorrectionCost
  original_pair_carrier_subset_integer original_U6_level_le_cap)
open OriginalU2CoupledRecurrenceSourceOnly (L)
open Part5OriginalUpsilon5CausalDictionary (adoptedH248Floor adoptedH248Numerators
  floorValue floorGrid)

noncomputable section

/-- The original sixth selector with the manuscript residual gate and the
literal deletion mask. -/
def manuscriptRows (N : ℕ) (E : ℕ × ℕ → Prop) : Finset (ℕ × ℕ) :=
  (sixthSupport N).filter (fun t => ¬ E t ∧ 2 ≤ argument (currentChenUpsilon6LogCoordinates N t))

private theorem manuscriptRows_subset_integer (N : ℕ) (E : ℕ × ℕ → Prop) :
    manuscriptRows N E ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
  intro t ht
  exact original_pair_carrier_subset_integer N (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1

private theorem coords_eq_tuple (N : ℕ) (p : Fin 2 → ℕ) :
    currentChenUpsilon6LogCoordinates N (p 0, p 1) = actualPrimeTupleLog N p := by
  funext i
  fin_cases i <;> rfl

private theorem boxTuples_iff_sixthSupport {N : ℕ} (hN : 1 < N) (p : Fin 2 → ℕ) :
    p ∈ actualPrimeBoxTuples N ![a, h] ![h, d] ↔ (p 0, p 1) ∈ sixthSupport N := by
  rw [mem_actualPrimeBoxTuples_iff]
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hdN : (N : ℝ) ^ d < N := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hNr (by norm_num [d] : d < 1)
  have hhN := (Real.rpow_lt_rpow_of_exponent_lt hNr (by norm_num [h, d] : h < d)).trans hdN
  change _ ↔ _ ∈ chenY6PrimeSelector N ((N : ℝ) ^ a) ((N : ℝ) ^ h) ((N : ℝ) ^ d)
  unfold chenY6PrimeSelector
  constructor
  · intro hp
    have hmem (i : Fin 2) (hi : p i < N) : p i ∈ chenAdditivePrimeCarrier N :=
      mem_chenAdditivePrimeCarrier.mpr
        ⟨hi, (hp i).1, (hp i).1.coprime_iff_not_dvd.mpr (hp i).2.1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hmem 0 (by exact_mod_cast (hp 0).2.2.2.trans hhN),
        hmem 1 (by exact_mod_cast (hp 1).2.2.2.trans hdN)⟩,
      (hp 0).2.2.1, (hp 0).2.2.2, (hp 1).2.2.1, (hp 1).2.2.2⟩
  · intro hp i
    obtain ⟨hmem, hu, huh, ht, htd⟩ := Finset.mem_filter.mp hp
    obtain ⟨h0, h1⟩ := Finset.mem_product.mp hmem
    obtain ⟨_, hp0, hc0⟩ := mem_chenAdditivePrimeCarrier.mp h0
    obtain ⟨_, hp1, hc1⟩ := mem_chenAdditivePrimeCarrier.mp h1
    fin_cases i
    · exact ⟨hp0, hp0.coprime_iff_not_dvd.mp hc0, hu, huh⟩
    · exact ⟨hp1, hp1.coprime_iff_not_dvd.mp hc1, ht, htd⟩

theorem manuscriptPrimePairs_iff_rows {N : ℕ} (hN : 1 < N) (p : Fin 2 → ℕ) :
    p ∈ manuscriptPrimePairs N ↔ (p 0, p 1) ∈ manuscriptRows N (fun _ => False) := by
  simp only [manuscriptPrimePairs, manuscriptRows, Finset.mem_filter,
    boxTuples_iff_sixthSupport hN, coords_eq_tuple, not_false_eq_true, true_and]

theorem manuscriptRows_mem_domain {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) :
    currentChenUpsilon6LogCoordinates N t ∈ manuscriptAdoptedDomain := by
  obtain ⟨ht, _, hg⟩ := Finset.mem_filter.mp ht
  have hbox := (boxTuples_iff_sixthSupport hN ![t.1, t.2]).mpr ht
  have hx := ((mem_actualPrimeBoxTuples_log_iff hN _ _ _).mp hbox).2
  rw [← coords_eq_tuple] at hx
  exact ⟨hx, hg⟩

private abbrev rowResidual (N : ℕ) (t : ℕ × ℕ) :=
  residual (currentChenUpsilon6LogCoordinates N t)

theorem manuscriptRows_residual_bounds {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) :
    let R := residual (currentChenUpsilon6LogCoordinates N t)
    2 * a ≤ R ∧ R ≤ 1 / 2 := by
  have hx := manuscriptRows_mem_domain hN ht
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx.1
  have hlev := (physicalLevel_bounds hc.1 hc.2.1.le hc.2.2.1 hc.2.2.2.le).2
  refine ⟨(le_div_iff₀ (by norm_num [a] : 0 < a)).mp hx.2, ?_⟩
  change physicalLevel _ _ - _ - _ ≤ (1 / 2 : ℝ)
  have ha : 0 ≤ a := by norm_num [a]
  have hh : 0 ≤ h := by norm_num [h]
  linarith only [hlev, hc.1, hc.2.2.1, ha, hh]

/-- The actual even-first-exit density before attaching the small Rosser
factor. The retention policy is the one used in the physical row. -/
def manuscriptRawDensity (N : ℕ) (policy : List ℕ → Bool) : ℝ :=
  reciprocalTotientDensity (fixedEvenRoughSupport policy N (Nat.ceil (cutoff N)) 0 (cutoff N))
    (fixedEvenRoughCoefficient policy N (Nat.ceil (cutoff N)) 0 (cutoff N))

/-- One pair of beta weights for the entire marked family. The cutoff
lies below the rough cutoff, so each marked prime remains on the rough side. -/
def manuscriptBetaCutoff (N : ℕ) (precision : ℝ) : ℝ :=
  (N : ℝ) ^ (precision ^ 2)

def manuscriptBetaLevel (N : ℕ) (precision : ℝ) : ℝ :=
  (N : ℝ) ^ precision

def manuscriptPhysicalDensity (N : ℕ) (precision : ℝ) (policy : List ℕ → Bool) : ℝ :=
  physicalDensitySum
    (actualLowerSmallRoughModuli policy N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N))
    (actualLowerSmallRoughRho policy N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) (manuscriptBetaLevel N precision))

/-- One precision and threshold bound the common-beta projection loss
for every policy, in the original log N normalization. -/
theorem exists_manuscriptPhysicalDensity_ge_raw (eta precisionMax : ℝ)
    (heta : 0 < eta) (hmax : 0 < precisionMax) :
    ∃ precision : ℝ, 0 < precision ∧ precision < 1 / 8 ∧ precision < precisionMax ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → ∀ policy : List ℕ → Bool,
        manuscriptRawDensity N policy - eta * singularSeries N / Real.log (N : ℝ) ≤
          manuscriptPhysicalDensity N precision policy := by
  obtain ⟨precision, he, he8, heMax, heCap, D₀, _, herror⟩ :=
    exists_actualLowerSmallRoughRho_density_error_le_normalized_reserve_uniform
      a a eta precisionMax (by norm_num [a]) le_rfl heta hmax
  refine ⟨precision, he, he8, heMax, max 2 (Nat.ceil D₀), le_max_left _ _, ?_⟩
  intro N hN hEven policy
  have hN2 := (le_max_left 2 (Nat.ceil D₀)).trans hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hND : D₀ ≤ (N : ℝ) := (Nat.le_ceil D₀).trans
    (by exact_mod_cast (le_max_right 2 (Nat.ceil D₀)).trans hN)
  have hwz : manuscriptBetaCutoff N precision ≤ cutoff N :=
    Real.rpow_le_rpow_of_exponent_le hNr.le heCap
  have herr := (herror (N : ℝ) hND N (Nat.ceil (cutoff N)) (by omega) hEven
    (hwz.trans (Nat.le_ceil (cutoff N))) a ⟨le_rfl, le_rfl⟩ policy).2
  have hproj := fixedEvenRoughDensity_presieveProjection policy N (Nat.ceil (cutoff N))
    (manuscriptBetaCutoff N precision) (cutoff N) hwz
  rw [show (N : ℝ) ^ a = cutoff N from rfl] at herr
  simp only [manuscriptRawDensity, manuscriptPhysicalDensity, manuscriptBetaCutoff,
    manuscriptBetaLevel] at hproj ⊢
  linarith only [hproj, herr]

theorem manuscriptBeta_gates {N : ℕ} (hN : 1 < N)
    {precision : ℝ} (he : 0 < precision) (he8 : precision < 1 / 8) :
    1 < manuscriptBetaLevel N precision ∧
      manuscriptBetaCutoff N precision ≤ manuscriptBetaLevel N precision ∧
      manuscriptBetaCutoff N precision ≤ cutoff N := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  refine ⟨Real.one_lt_rpow hNr he, Real.rpow_le_rpow_of_exponent_le hNr.le ?_,
    Real.rpow_le_rpow_of_exponent_le hNr.le ?_⟩
  · nlinarith only [mul_nonneg he.le (show 0 ≤ 1 - precision by linarith)]
  · norm_num [a]
    nlinarith only [mul_nonneg (show 0 ≤ (1 / 8 : ℝ) - precision by linarith)
      (show 0 ≤ (1 / 8 : ℝ) + precision by positivity)]

/-- The marked multiplier deletes no prime below the common beta cutoff.
Both Rosser weights and their common small support are therefore exactly
the ones for the original target on every marked row. -/
theorem manuscriptRows_beta_eq_mask {N : ℕ} (hN : 1 < N)
    {precision : ℝ} (he : 0 < precision) (he8 : precision < 1 / 8)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) :
    let w := manuscriptBetaCutoff N precision
    let L := manuscriptBetaLevel N precision
    let cap := Nat.ceil (cutoff N)
    let mask := (t.1 * t.2) * N
    actualSmallRosserSupport mask cap w = actualSmallRosserSupport N cap w ∧
      actualSmallRosserPlus mask cap w L = actualSmallRosserPlus N cap w L ∧
      actualSmallRosserMinus mask cap w L = actualSmallRosserMinus N cap w L := by
  let w := manuscriptBetaCutoff N precision
  let L := manuscriptBetaLevel N precision
  let cap := Nat.ceil (cutoff N)
  have ht' := (Finset.mem_filter.mp ht).1
  obtain ⟨htp, htq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ht').1
  have hp := (mem_chenAdditivePrimeCarrier.mp htp).2.1
  have hq := (mem_chenAdditivePrimeCarrier.mp htq).2.1
  have hw := (manuscriptBeta_gates hN he he8).2.2
  have hb := P5CausalRhoQuotientBridge.row_multiplier_rough ht'
  have hprefix : ∀ p ∈ [t.1, t.2], p.Prime ∧ w ≤ (p : ℝ) := by
    intro p hpMem
    rcases List.mem_cons.mp hpMem with rfl | hpMem
    · exact ⟨hp, hw.trans (hb _ hp (dvd_mul_right _ _))⟩
    · have hpt : p = t.2 := List.mem_singleton.mp hpMem
      subst p
      exact ⟨hq, hw.trans (hb _ hq (dvd_mul_left _ _))⟩
  have hweights := And.intro (actualSmallRosserSupport_mul_prefix N cap [t.1, t.2] w hprefix)
    (And.intro (actualSmallRosserPlus_mul_prefix N cap [t.1, t.2] w L hprefix)
      (actualSmallRosserMinus_mul_prefix N cap [t.1, t.2] w L hprefix))
  simpa only [List.prod_cons, List.prod_nil, mul_one, Nat.mul_comm N (t.1 * t.2)] using hweights

theorem manuscriptRows_attachment_gates {N : ℕ} (hN : 1 < N)
    {precision : ℝ} (he : 0 < precision) (he8 : precision < 1 / 8)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) :
    1 < attachedSmallLevel N precision t ∧
      attachedSmallCutoff N precision t ≤ attachedSmallLevel N precision t ∧
      attachedSmallCutoff N precision t ≤ cutoff N := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hlo, hhi⟩ := manuscriptRows_residual_bounds hN ht
  have hpos : 0 < rowResidual N t := (by norm_num [a] : 0 < 2 * a).trans_le hlo
  have he2 : precision ^ 2 ≤ precision := by
    nlinarith only [mul_nonneg he.le (show 0 ≤ 1 - precision by linarith)]
  refine ⟨Real.one_lt_rpow hNr (mul_pos hpos he), ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hNr.le (mul_le_mul_of_nonneg_left he2 hpos.le)
  · have hs : precision ^ 2 ≤ 1 / 64 := by
      nlinarith only [mul_nonneg (show 0 ≤ (1 / 8 : ℝ) - precision by linarith)
        (show 0 ≤ (1 / 8 : ℝ) + precision by positivity)]
    have hm := mul_le_mul hhi hs (sq_nonneg precision) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [a]; linarith only [hm])

/-- A reserve on the actual rough factor leaves room for the small Rosser
factor and proves the physical cap at the original pair. -/
theorem manuscriptRows_active_le_physicalLevel {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    (policy : List ℕ → Bool) (precision : ℝ)
    (hrough : ∀ q ∈ fixedEvenRoughSupport policy N (Nat.ceil (cutoff N))
        (attachedSmallCutoff N precision t) (cutoff N),
        fixedEvenRoughCoefficient policy N (Nat.ceil (cutoff N))
          (attachedSmallCutoff N precision t) (cutoff N) q ≠ 0 →
        (q : ℝ) ≤ (N : ℝ) ^
          (residual (currentChenUpsilon6LogCoordinates N t) * (1 - precision)))
    {k : ℕ} (hk : k ∈ Active policy N (Nat.ceil (cutoff N))
      (attachedSmallCutoff N precision t) (cutoff N) (attachedSmallLevel N precision t)) :
    (((t.1 * t.2) * k : ℕ) : ℝ) ≤ (N : ℝ) ^
      physicalLevel (currentChenUpsilon6LogCoordinates N t 0)
        (currentChenUpsilon6LogCoordinates N t 1) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 := (zero_lt_one.trans hNr).le
  obtain ⟨j, _, q, hq, rfl, hj, hqn⟩ :=
    P5CausalRhoQuotientBridge.active_small_factor _ _ _ _ _ _ hk
  have hqle := hrough q hq hqn
  have hkR : (((j * q : ℕ)) : ℝ) ≤ (N : ℝ) ^ rowResidual N t := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (N : ℝ) ^ (rowResidual N t * precision) *
            (N : ℝ) ^ (rowResidual N t * (1 - precision)) :=
        mul_le_mul hj.le hqle (Nat.cast_nonneg _) (Real.rpow_nonneg hN0 _)
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans hNr)]
        congr 1
        ring
  have hb := pair_product_power hNr (Finset.mem_filter.mp ht).1
  calc
    _ ≤ (N : ℝ) ^ (currentChenUpsilon6LogCoordinates N t 0 +
          currentChenUpsilon6LogCoordinates N t 1) * (N : ℝ) ^ rowResidual N t := by
      rw [hb, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hkR (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Real.rpow_add (zero_lt_one.trans hNr)]
      congr 1
      unfold rowResidual residual
      ring

/-- Attaching the actual Rosser factor uses at most the row's attachment
exponent. This keeps the support bound at the level of the given row. -/
theorem manuscript_active_le_of_marked_rough {N : ℕ} (hN : 1 < N)
    {t : ℕ × ℕ} (policy : List ℕ → Bool) {w beta level : ℝ}
    (hrough : ∀ q ∈ fixedEvenRoughSupport policy N (Nat.ceil (cutoff N)) w (cutoff N),
        fixedEvenRoughCoefficient policy N (Nat.ceil (cutoff N)) w (cutoff N) q ≠ 0 →
        (((t.1 * t.2) * q : ℕ) : ℝ) ≤ (N : ℝ) ^ level)
    {k : ℕ} (hk : k ∈ Active policy N (Nat.ceil (cutoff N)) w (cutoff N) ((N : ℝ) ^ beta)) :
    (((t.1 * t.2) * k : ℕ) : ℝ) ≤ (N : ℝ) ^ (level + beta) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  obtain ⟨j, _, q, hq, rfl, hj, hqn⟩ :=
    P5CausalRhoQuotientBridge.active_small_factor _ _ _ _ _ _ hk
  calc
    _ = (((t.1 * t.2) * q : ℕ) : ℝ) * (j : ℝ) := by
      push_cast
      ring
    _ ≤ (N : ℝ) ^ level * (N : ℝ) ^ beta :=
      mul_le_mul (hrough q hq hqn) hj.le (Nat.cast_nonneg _) (Real.rpow_nonneg hNp.le _)
    _ = _ := (Real.rpow_add hNp _ _).symm

theorem manuscriptRows_active_le_of_marked_rough {N : ℕ} (hN : 1 < N)
    {t : ℕ × ℕ}
    (policy : List ℕ → Bool) {precision level : ℝ}
    (hrough : ∀ q ∈ fixedEvenRoughSupport policy N (Nat.ceil (cutoff N))
        (attachedSmallCutoff N precision t) (cutoff N),
        fixedEvenRoughCoefficient policy N (Nat.ceil (cutoff N))
          (attachedSmallCutoff N precision t) (cutoff N) q ≠ 0 →
        (((t.1 * t.2) * q : ℕ) : ℝ) ≤ (N : ℝ) ^ level)
    {k : ℕ} (hk : k ∈ Active policy N (Nat.ceil (cutoff N))
      (attachedSmallCutoff N precision t) (cutoff N) (attachedSmallLevel N precision t)) :
    (((t.1 * t.2) * k : ℕ) : ℝ) ≤ (N : ℝ) ^
      (level + residual (currentChenUpsilon6LogCoordinates N t) * precision) :=
  manuscript_active_le_of_marked_rough hN policy hrough hk

/-- The common beta factor fits in the original total carrier margin. -/
theorem manuscriptBeta_active_lt_total_carrier {N : ℕ} (hN : 1 < N) {t : ℕ × ℕ}
    (policy : List ℕ → Bool) {precision : ℝ} (heSmall : precision < 1 / 1000)
    (hrough : ∀ q ∈ fixedEvenRoughSupport policy N (Nat.ceil (cutoff N))
        (manuscriptBetaCutoff N precision) (cutoff N),
        fixedEvenRoughCoefficient policy N (Nat.ceil (cutoff N))
          (manuscriptBetaCutoff N precision) (cutoff N) q ≠ 0 →
        (((t.1 * t.2) * q : ℕ) : ℝ) ≤ (N : ℝ) ^ (153 / 256 : ℝ))
    {k : ℕ} (hk : k ∈ Active policy N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) (manuscriptBetaLevel N precision)) :
    (((t.1 * t.2) * k : ℕ) : ℝ) < (N : ℝ) ^ (599 / 1000 : ℝ) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  exact (manuscript_active_le_of_marked_rough hN policy hrough hk).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt hNr (by linarith only [heSmall]))

/-- The marked rough support uses the original finite-policy cap. The
absolute attachment exponent fits in the remaining total carrier margin. -/
theorem manuscriptRows_active_lt_total_carrier_of_marked_rough {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    (policy : List ℕ → Bool) {precision : ℝ}
    (he : 0 < precision) (heSmall : precision < 1 / 1000)
    (hrough : ∀ q ∈ fixedEvenRoughSupport policy N (Nat.ceil (cutoff N))
        (attachedSmallCutoff N precision t) (cutoff N),
        fixedEvenRoughCoefficient policy N (Nat.ceil (cutoff N))
          (attachedSmallCutoff N precision t) (cutoff N) q ≠ 0 →
        (((t.1 * t.2) * q : ℕ) : ℝ) ≤ (N : ℝ) ^ (153 / 256 : ℝ))
    {k : ℕ} (hk : k ∈ Active policy N (Nat.ceil (cutoff N))
      (attachedSmallCutoff N precision t) (cutoff N) (attachedSmallLevel N precision t)) :
    (((t.1 * t.2) * k : ℕ) : ℝ) < (N : ℝ) ^ (599 / 1000 : ℝ) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hsmall : rowResidual N t * precision ≤ (1 / 2 : ℝ) * (1 / 1000) :=
    (mul_le_mul_of_nonneg_right (manuscriptRows_residual_bounds hN ht).2 he.le).trans
      (by linarith only [heSmall])
  exact (manuscriptRows_active_le_of_marked_rough hN policy hrough hk).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt hNr (by linarith only [hsmall]))

theorem manuscriptRows_active_lt_total_carrier {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    (policy : List ℕ → Bool) {precision : ℝ}
    (he : 0 < precision) (heSmall : precision < 1 / 1000)
    (hrough : ∀ q ∈ fixedEvenRoughSupport policy N (Nat.ceil (cutoff N))
        (attachedSmallCutoff N precision t) (cutoff N),
        fixedEvenRoughCoefficient policy N (Nat.ceil (cutoff N))
          (attachedSmallCutoff N precision t) (cutoff N) q ≠ 0 →
        (q : ℝ) ≤ (N : ℝ) ^ residual (currentChenUpsilon6LogCoordinates N t))
    {k : ℕ} (hk : k ∈ Active policy N (Nat.ceil (cutoff N))
      (attachedSmallCutoff N precision t) (cutoff N) (attachedSmallLevel N precision t)) :
    (((t.1 * t.2) * k : ℕ) : ℝ) < (N : ℝ) ^ (599 / 1000 : ℝ) := by
  refine manuscriptRows_active_lt_total_carrier_of_marked_rough hN ht policy he heSmall
    (fun q hq hqn => ?_) hk
  let x := currentChenUpsilon6LogCoordinates N t
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hb := pair_product_power hNr (Finset.mem_filter.mp ht).1
  rw [Nat.cast_mul, ← hb]
  refine (mul_le_mul_of_nonneg_left (hrough q hq hqn) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans hNr)]
  apply Real.rpow_le_rpow_of_exponent_le hNr.le
  have hcap := original_U6_level_le_cap x
  change x 0 + x 1 + residual x ≤ 153 / 256
  unfold residual
  linarith only [hcap]

/-- Count minorant on the exact manuscript carrier, with the same mask
and signed coefficient. The positive correction uses only active moduli. -/
private theorem manuscriptRows_lower_with_beta {N : ℕ} (E : ℕ × ℕ → Prop)
    (w L : ℕ × ℕ → ℝ)
    (hgates : ∀ t ∈ manuscriptRows N E, 1 < L t ∧ w t ≤ L t ∧ w t ≤ cutoff N)
    (policy : (ℕ × ℕ) → List ℕ → Bool) :
    (∑ t ∈ manuscriptRows N E, pairMainAndSigned N policy
        w L t) -
      pairCorrectionCost N (manuscriptRows N E) policy
        w L ≤
      currentChenUpsilon6 N E := by
  unfold pairCorrectionCost
  rw [← Finset.sum_sub_distrib]
  have hrows : manuscriptRows N E ⊆ (sixthSupport N).filter (fun t => ¬ E t) := by
    intro t ht
    obtain ⟨hs, hm, _⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs, hm⟩
  calc
    _ ≤ ∑ t ∈ manuscriptRows N E, sixthWeight N t := by
      apply Finset.sum_le_sum
      intro t ht
      have hg := hgates t ht
      exact quotient_primitive_lower_sub_active_cost (policy t) N (Nat.ceil (cutoff N))
        (t.1 * t.2) (w t) (cutoff N)
        (L t) hg.1 hg.2.1 hg.2.2 (Nat.le_ceil _)
        (P5CausalRhoQuotientBridge.row_multiplier_rough (Finset.mem_filter.mp ht).1)
    _ ≤ _ := by
      rw [currentChenUpsilon6_eq_siftedQuotientPrimeSource]
      exact Finset.sum_le_sum_of_subset_of_nonneg hrows (fun _ _ _ => Nat.cast_nonneg _)

theorem manuscriptRows_lower_with_active_cost {N : ℕ} (hN : 1 < N)
    {precision : ℝ} (he : 0 < precision) (he8 : precision < 1 / 8) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) :
    (∑ t ∈ manuscriptRows N E, pairMainAndSigned N policy
        (attachedSmallCutoff N precision) (attachedSmallLevel N precision) t) -
      pairCorrectionCost N (manuscriptRows N E) policy
        (attachedSmallCutoff N precision) (attachedSmallLevel N precision) ≤
      currentChenUpsilon6 N E :=
  manuscriptRows_lower_with_beta E (attachedSmallCutoff N precision) (attachedSmallLevel N precision)
    (fun _ ht => manuscriptRows_attachment_gates hN he he8 ht) policy

theorem eventually_manuscriptRows_lower_prime_corrections_paid (delta : ℝ) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, ∀ precision : ℝ, 0 < precision → precision < 1 / 8 →
      ∀ (E : ℕ × ℕ → Prop) (policy : (ℕ × ℕ) → List ℕ → Bool),
      (∀ t ∈ manuscriptRows N E,
        ∀ k ∈ Active (policy t) N (Nat.ceil (cutoff N))
          (attachedSmallCutoff N precision t) (cutoff N) (attachedSmallLevel N precision t),
          (((t.1 * t.2) * k : ℕ) : ℝ) ≤ (N : ℝ) ^
            physicalLevel (currentChenUpsilon6LogCoordinates N t 0)
              (currentChenUpsilon6LogCoordinates N t 1)) →
      (∑ t ∈ manuscriptRows N E, pairMainAndSigned N policy
          (attachedSmallCutoff N precision) (attachedSmallLevel N precision) t) -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  filter_upwards [eventually_uniform_pairCorrectionCost (153 / 256) (by norm_num) delta hdelta,
    eventually_ge_atTop (2 : ℕ)] with N hpaid hN
  intro precision he he8 E policy hcap
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcost := hpaid (manuscriptRows N E) policy
    (attachedSmallCutoff N precision) (attachedSmallLevel N precision)
    (manuscriptRows_subset_integer N E) (by
      intro t ht k hk
      exact (hcap t ht k hk).trans (Real.rpow_le_rpow_of_exponent_le hN1
        (original_U6_level_le_cap (currentChenUpsilon6LogCoordinates N t))))
  have hfinite := manuscriptRows_lower_with_active_cost (by omega : 1 < N) he he8 E policy
  linarith only [hcost, hfinite]

/-- The adopted coefficient before dividing by the pair totient. -/
def manuscriptRowCoefficient (N : ℕ) (t : ℕ × ℕ) : ℝ :=
  let x := currentChenUpsilon6LogCoordinates N t
  4 * (L (argument x) + adoptedH248Floor (argument x)) / residual x

theorem manuscriptRowCoefficient_le_of_right_endpoints {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {f : ℝ → ℝ} (hanti : AntitoneOn f (Icc (2 : ℝ) 5))
    (hendpoints : ∀ i : Fin 200, 50 ≤ i.val →
      floorValue adoptedH248Numerators i ≤ f (floorGrid (i.val + 1))) :
    let x := currentChenUpsilon6LogCoordinates N t
    manuscriptRowCoefficient N t ≤ 4 * (L (argument x) + f (argument x)) / residual x := by
  have hx := manuscriptRows_mem_domain hN ht
  have hfloor := P5OriginalU5H248ActiveCells.adopted_floor_le_on_Icc_of_right_endpoints
    hanti hendpoints (manuscriptAdoptedDomain_argument_mem hx)
  have hR : 0 ≤ rowResidual N t :=
    (by norm_num [a] : 0 ≤ 2 * a).trans (manuscriptRows_residual_bounds hN ht).1
  unfold manuscriptRowCoefficient
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hfloor)
    (by norm_num)) hR

private theorem manuscriptRows_sum_eq {N : ℕ} (hN : 1 < N) (F : ℕ × ℕ → ℝ) :
    (∑ t ∈ manuscriptRows N (fun _ => False), F t) =
      ∑ p ∈ manuscriptPrimePairs N, F (p 0, p 1) := by
  refine Finset.sum_bij (fun t _ => ![t.1, t.2]) ?_ ?_ ?_ ?_
  · intro t ht
    exact (manuscriptPrimePairs_iff_rows hN ![t.1, t.2]).mpr ht
  · intro t _ u _ htu
    exact Prod.ext (congrFun htu 0) (congrFun htu 1)
  · intro p hp
    refine ⟨(p 0, p 1), (manuscriptPrimePairs_iff_rows hN p).mp hp, ?_⟩
    funext i
    fin_cases i <;> rfl
  · intro t _
    rfl

/-- Omitting rows near the original pair-carrier walls costs arbitrarily
little on the original weighted raw density scale, uniformly in the
assigned lower policies. This pays for choosing whole interior atoms. -/
theorem exists_manuscriptRows_boundary_loss_le (reserve : ℝ) (hreserve : 0 < reserve) :
    ∃ width : ℝ, 0 < width ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ policy : (ℕ × ℕ) → List ℕ → Bool,
        let E := fun t => currentChenUpsilon6LogCoordinates N t ∈
          primeAffineWallStrip manuscriptRowForms manuscriptRowCaps width
        (∑ t ∈ manuscriptRows N (fun _ => False),
          manuscriptRawDensity N (policy t) / (Nat.totient (t.1 * t.2) : ℝ)) -
          reserve * singularSeries N / Real.log (N : ℝ) ≤
            ∑ t ∈ manuscriptRows N E,
              manuscriptRawDensity N (policy t) / (Nat.totient (t.1 * t.2) : ℝ) := by
  obtain ⟨C, hC, hEuler⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  have ha : 0 < a := by norm_num [a]
  have had : a < d := by norm_num [a, d]
  obtain ⟨width, hw, N₀, hN₀, hmass⟩ := exists_actualPrimeAffineWallStrip_mass_lt ha had
    manuscriptRowForms manuscriptRowCaps manuscriptRowForms_ne_zero
      (reserve * a / C) (by positivity)
  have hzlim : Tendsto (fun N : ℕ => cutoff N) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  refine ⟨width, hw, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, hzlim.eventually (eventually_ge_atTop (4 : ℝ))]
    with N hN hz
  intro hEven policy
  have hN1 : 1 < N := by have := hN₀.trans hN; omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  let E := fun t => currentChenUpsilon6LogCoordinates N t ∈
    primeAffineWallStrip manuscriptRowForms manuscriptRowCaps width
  let S := manuscriptRows N (fun _ => False)
  let V := C * singularSeries N / (a * Real.log (N : ℝ))
  let f := fun (t : ℕ × ℕ) => manuscriptRawDensity N (policy t) / (Nat.totient (t.1 * t.2) : ℝ)
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact div_nonneg (mul_nonneg hC.le (singularSeries_pos N).le) (mul_nonneg ha.le (Real.log_pos hNr).le)
  have hupper (retain : List ℕ → Bool) : manuscriptRawDensity N retain ≤ V := by
    unfold manuscriptRawDensity
    rw [← evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity]
    refine (evenFirstExitRetainedPolynomial_le_product retain
      (fun p => 1 / ((p : ℝ) - 1)) _ (fun p hp =>
        reciprocalTotientPrimeWeight_mem_Icc (mem_roughPrimeUniverse_prime hp))).trans ?_
    rw [roughPrimeUniverse_small_eulerProduct]
    have h := hEuler N (Nat.ceil (cutoff N)) (zero_lt_one.trans hN1) hEven
      (cutoff N) hz (Nat.le_ceil _)
    change actualSmallEulerProduct N (Nat.ceil (cutoff N)) (cutoff N) ≤
      C * singularSeries N / Real.log ((N : ℝ) ^ a) at h
    rwa [Real.log_rpow (zero_lt_one.trans hNr)] at h
  have hband : (∑ t ∈ S.filter E, 1 / (Nat.totient (t.1 * t.2) : ℝ)) < reserve * a / C := by
    rw [Finset.sum_filter, manuscriptRows_sum_eq hN1, ← Finset.sum_filter]
    apply lt_of_le_of_lt _ (hmass N hN)
    let T := (manuscriptPrimePairs N).filter (fun p => E (p 0, p 1))
    have hsub : T ⊆ (actualPrimeBoxTuples N (fun _ : Fin 2 => a) (fun _ => d)).filter
        (fun p => actualPrimeTupleLog N p ∈ primeAffineWallStrip manuscriptRowForms manuscriptRowCaps width) := by
      intro p hp
      obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprime, hdomain⟩ := (mem_manuscriptPrimePairs_iff hN1).mp hp
      refine Finset.mem_filter.mpr ⟨(mem_actualPrimeBoxTuples_log_iff hN1 _ _ p).mpr
        ⟨hprime, manuscriptAdoptedDomain_subset_bandCube hdomain⟩, ?_⟩
      simpa only [E, coords_eq_tuple] using hw
    calc
      _ = ∑ p ∈ T, ∏ i, 1 / ((p i : ℝ) - 1) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hdomain := ((mem_manuscriptPrimePairs_iff hN1).mp (Finset.mem_filter.mp hp).1).2
        have hcoord := mem_currentChenUpsilon6LogRectangle.mp hdomain.1
        have hne : p 0 ≠ p 1 := by
          intro heq
          have hlog := congrArg (fun q : ℕ => Real.log (q : ℝ) / Real.log (N : ℝ)) heq
          exact (ne_of_lt (hcoord.2.1.trans_le hcoord.2.2.1)) hlog
        have hI : Function.Injective p := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact (hne hij).elim
          · exact (hne hij.symm).elim
          · rfl
        simpa only [Fin.prod_univ_two] using
          actualPrimeBoxTuple_reciprocalTotient (Finset.mem_filter.mp (hsub hp)).1 hI
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ hp _ => actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1)
  have hpaid : (∑ t ∈ S.filter E, f t) ≤ reserve * singularSeries N / Real.log (N : ℝ) := by
    calc
      _ ≤ ∑ t ∈ S.filter E, V / (Nat.totient (t.1 * t.2) : ℝ) :=
        Finset.sum_le_sum (fun t _ => div_le_div_of_nonneg_right (hupper (policy t)) (Nat.cast_nonneg _))
      _ = V * ∑ t ∈ S.filter E, 1 / (Nat.totient (t.1 * t.2) : ℝ) := by
        rw [Finset.mul_sum]
        simp only [div_eq_mul_inv, one_mul]
      _ ≤ V * (reserve * a / C) := mul_le_mul_of_nonneg_left hband.le hV
      _ = _ := by
        dsimp only [V]
        field_simp [hC.ne', ha.ne', (Real.log_pos hNr).ne']
  have hmask : S.filter (fun t => ¬ E t) = manuscriptRows N E := by
    ext t
    simp only [S, manuscriptRows, Finset.mem_filter, not_false_eq_true, true_and]
    tauto
  have hsplit := Finset.sum_filter_add_sum_filter_not S E f
  rw [hmask] at hsplit
  change (∑ t ∈ S, f t) - reserve * singularSeries N / Real.log (N : ℝ) ≤
    ∑ t ∈ manuscriptRows N E, f t
  linarith only [hpaid, hsplit]

theorem manuscriptPrimeHarmonic_eq_rows {N : ℕ} (hN : 1 < N) :
    manuscriptPrimeHarmonic N =
      ∑ t ∈ manuscriptRows N (fun _ => False),
        manuscriptRowCoefficient N t / (Nat.totient (t.1 * t.2) : ℝ) := by
  rw [manuscriptPrimeHarmonic_eq_totient_sum hN, manuscriptRows_sum_eq hN]
  apply Finset.sum_congr rfl
  intro p _
  simp only [manuscriptRowCoefficient, coords_eq_tuple]

/-- Total positive reciprocal-totient weight of the original unpaired rows. -/
def manuscriptMass (N : ℕ) : ℝ :=
  ∑ t ∈ manuscriptRows N (fun _ => False), 1 / (Nat.totient (t.1 * t.2) : ℝ)

private theorem manuscriptMass_eq_box_sum {N : ℕ} (hN : 1 < N) :
    manuscriptMass N = ∑ p ∈ manuscriptPrimePairs N, ∏ i, 1 / ((p i : ℝ) - 1) := by
  rw [manuscriptMass, manuscriptRows_sum_eq hN]
  apply Finset.sum_congr rfl
  intro p hp
  have hbox := (Finset.mem_filter.mp hp).1
  have hbounds := mem_actualPrimeBoxTuples_iff.mp hbox
  have hinj : Function.Injective p := by
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact_mod_cast (hbounds 0).2.2.2.trans_le (hbounds 1).2.2.1
  rw [← actualPrimeBoxTuple_reciprocalTotient hbox hinj, Fin.prod_univ_two]

private theorem eventually_manuscriptMass_le :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, manuscriptMass N ≤ A := by
  have hlim := tendsto_actualPrimeBoxMass ![a, h] ![h, d]
    (by intro i; fin_cases i <;> norm_num [a, h])
    (by intro i; fin_cases i <;> norm_num [a, h, d])
  let M := ∏ i : Fin 2, Real.log (![h, d] i / ![a, h] i)
  have hA : M < |M| + 1 := by linarith only [le_abs_self M]
  refine ⟨|M| + 1, by positivity, ?_⟩
  filter_upwards [(tendsto_order.1 hlim).2 _ hA, eventually_ge_atTop (2 : ℕ)] with N hmass hN
  apply le_trans ?_ hmass.le
  rw [manuscriptMass_eq_box_sum (by omega : 1 < N)]
  unfold actualPrimeBoxMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ hp _ => actualPrimeBoxWeight_nonneg hp)

/-- A fixed rectangle inside the original residual gate has positive
prime mass. This converts absolute losses into the original relative
budget against the actual unpaired rows. -/
theorem exists_eventually_manuscriptMass_pos_floor :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ N : ℕ in atTop, m ≤ manuscriptMass N := by
  let lo : Fin 2 → ℝ := ![a, h]
  let hi : Fin 2 → ℝ := ![1 / 10, 1 / 5]
  have hlo (i : Fin 2) : 0 < lo i := by fin_cases i <;> norm_num [lo, a, h]
  have hb (i : Fin 2) : lo i < hi i := by fin_cases i <;> norm_num [lo, hi, a, h]
  let M := ∏ i : Fin 2, Real.log (hi i / lo i)
  have hM : 0 < M := Finset.prod_pos fun i _ =>
    Real.log_pos ((one_lt_div (hlo i)).mpr (hb i))
  refine ⟨M / 2, half_pos hM, ?_⟩
  have hlim := tendsto_actualPrimeBoxMass lo hi hlo hb
  filter_upwards [(tendsto_order.1 hlim).1 (M / 2) (half_lt_self hM),
    eventually_gt_atTop (1 : ℕ)] with N hbox hN
  refine hbox.le.trans ?_
  rw [manuscriptMass_eq_box_sum hN]
  unfold actualPrimeBoxMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hprime, hx⟩ := (mem_actualPrimeBoxTuples_log_iff hN lo hi p).mp hp
    let x := actualPrimeTupleLog N p
    have ⟨hu, hU⟩ := mem_logPrimeBox.mp hx 0
    have ⟨hv, hV⟩ := mem_logPrimeBox.mp hx 1
    change a ≤ x 0 at hu
    change x 0 < 1 / 10 at hU
    change h ≤ x 1 at hv
    change x 1 < 1 / 5 at hV
    apply (mem_manuscriptPrimePairs_iff hN).mpr
    refine ⟨hprime, mem_currentChenUpsilon6LogRectangle.mpr ⟨hu,
      hU.trans (by norm_num), hv, hV.trans (by norm_num)⟩, ?_⟩
    change 2 ≤ residual x / a
    apply (le_div_iff₀ (by norm_num [a] : 0 < a)).mpr
    unfold residual
    rw [physicalLevel_eq_v_of_sixth hu hv, VariableEnvelope.v_eq_min]
    have hwall : 2 * a + x 0 + x 1 ≤ min (VariableEnvelope.A (x 1)) (VariableEnvelope.C (x 1)) := by
      apply le_min <;> norm_num [a, VariableEnvelope.A, VariableEnvelope.C] <;> linarith only [hU, hV]
    linarith only [hwall]
  · intro p hp _
    exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1

private theorem eventually_prefix_relative (e : ℝ) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop,
      |((chenPrimePrefix N).card : ℝ) - (N : ℝ) / Real.log (N : ℝ)| ≤
        e * ((N : ℝ) / Real.log (N : ℝ)) := by
  obtain ⟨X, _, hX⟩ := exists_primeCounting_real_relative_error_threshold_of_real_pnt
    AnalyticNumberTheory.PrimeDistribution.primeCounting_asymptotic_real e he
  filter_upwards [eventually_ge_atTop (Nat.ceil X)] with N hNX
  have hπ := (hX N ((Nat.le_ceil X).trans (by exact_mod_cast hNX))).2
  have hpref : chenPrimePrefix N = Nat.primesLE N := by
    ext p
    rw [mem_chenPrimePrefix, Nat.mem_primesLE]
  rw [hpref, Nat.primesLE_card_eq_primeCounting]
  simpa only [Nat.floor_natCast] using hπ

/-- The signed sum uses the exact coefficient whose physical density
occurs in the row estimate. -/
def manuscriptSignedPrimeSum (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) : ℝ :=
  ∑ t ∈ manuscriptRows N E,
    ∑ k ∈ Active (policy t) N (Nat.ceil (cutoff N))
        (manuscriptBetaCutoff N precision) (cutoff N) (manuscriptBetaLevel N precision),
      actualLowerSmallRoughRho (policy t) N (Nat.ceil (cutoff N))
        (manuscriptBetaCutoff N precision) (cutoff N) (manuscriptBetaLevel N precision) k *
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N ((t.1 * t.2) * k)

/-- The exact primitive discrepancy of the original sixth count on its
active factor labels. The marked prefix and attached signs are unchanged. -/
theorem manuscriptSignedPrimeSum_eq_three_blocks (N : ℕ) (precision : ℝ)
    (E : ℕ × ℕ → Prop) (policy : (ℕ × ℕ) → List ℕ → Bool) :
    manuscriptSignedPrimeSum N precision E policy =
      ∑ t ∈ manuscriptRows N E,
        ∑ x ∈ P5CausalRhoFactorization.activePairs (policy t) N (Nat.ceil (cutoff N))
            (manuscriptBetaCutoff N precision) (cutoff N) (manuscriptBetaLevel N precision),
          P5CausalRhoFactorization.coefficient (policy t) N (Nat.ceil (cutoff N))
            (manuscriptBetaCutoff N precision) (cutoff N) (manuscriptBetaLevel N precision) x *
          finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N
            (((t.1 * t.2) * x.1) * x.2) := by
  unfold manuscriptSignedPrimeSum
  apply Finset.sum_congr rfl
  intro t _
  let f := finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N
  rw [← P5CausalRhoQuotientBridge.sum_eq_active (policy t) N (Nat.ceil (cutoff N))
    (manuscriptBetaCutoff N precision) (cutoff N) (manuscriptBetaLevel N precision)
    (fun k => f ((t.1 * t.2) * k))]
  rw [P5CausalRhoFactorization.signed_physical_sum_fubini, P5CausalRhoFactorization.activePairs,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by
    split_ifs with h
    · rfl
    · rw [not_ne_iff.mp h, zero_mul]

private theorem manuscript_main_signed_eq (N : ℕ) (precision : ℝ) (E : ℕ × ℕ → Prop)
    (policy : (ℕ × ℕ) → List ℕ → Bool) :
    (∑ t ∈ manuscriptRows N E,
      pairMainAndSigned N policy (fun _ => manuscriptBetaCutoff N precision)
        (fun _ => manuscriptBetaLevel N precision) t) =
      (∑ t ∈ manuscriptRows N E, ((chenPrimePrefix N).card : ℝ) /
        (Nat.totient (t.1 * t.2) : ℝ) * manuscriptPhysicalDensity N precision (policy t)) +
      manuscriptSignedPrimeSum N precision E policy := by
  simp only [pairMainAndSigned, manuscriptPhysicalDensity,
    manuscriptSignedPrimeSum, Finset.sum_add_distrib]

private theorem manuscript_main_ge {N : ℕ} (precision eta : ℝ)
    (policy : (ℕ × ℕ) → List ℕ → Bool)
    (hraw : (manuscriptPrimeHarmonic N - eta * manuscriptMass N) *
        (singularSeries N / Real.log (N : ℝ)) ≤
      ∑ t ∈ manuscriptRows N (fun _ => False),
        manuscriptRawDensity N (policy t) / (Nat.totient (t.1 * t.2) : ℝ))
    (hprojection : ∀ t ∈ manuscriptRows N (fun _ => False),
      manuscriptRawDensity N (policy t) - eta * singularSeries N / Real.log (N : ℝ) ≤
        manuscriptPhysicalDensity N precision (policy t)) :
    ((chenPrimePrefix N).card : ℝ) * (singularSeries N / Real.log (N : ℝ)) *
      (manuscriptPrimeHarmonic N - (2 * eta) * manuscriptMass N) ≤
      ∑ t ∈ manuscriptRows N (fun _ => False), ((chenPrimePrefix N).card : ℝ) /
        (Nat.totient (t.1 * t.2) : ℝ) *
        manuscriptPhysicalDensity N precision (policy t) := by
  let s := singularSeries N / Real.log (N : ℝ)
  let P := ((chenPrimePrefix N).card : ℝ)
  have hprojected :
      (∑ t ∈ manuscriptRows N (fun _ => False),
        manuscriptRawDensity N (policy t) / (Nat.totient (t.1 * t.2) : ℝ)) -
          eta * s * manuscriptMass N ≤
        ∑ t ∈ manuscriptRows N (fun _ => False), manuscriptPhysicalDensity N precision (policy t) /
          (Nat.totient (t.1 * t.2) : ℝ) := by
    rw [manuscriptMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro t ht
    have hp := hprojection t ht
    rw [mul_div_assoc] at hp
    simpa only [sub_div, mul_one_div] using
      div_le_div_of_nonneg_right hp (Nat.cast_nonneg (Nat.totient (t.1 * t.2)))
  have hweighted : s * (manuscriptPrimeHarmonic N - (2 * eta) * manuscriptMass N) ≤
      ∑ t ∈ manuscriptRows N (fun _ => False), manuscriptPhysicalDensity N precision (policy t) /
        (Nat.totient (t.1 * t.2) : ℝ) := by
    change (manuscriptPrimeHarmonic N - eta * manuscriptMass N) * s ≤ _ at hraw
    linarith only [hraw, hprojected]
  calc
    _ = P * (s * (manuscriptPrimeHarmonic N - (2 * eta) * manuscriptMass N)) := mul_assoc _ _ _
    _ ≤ P * (∑ t ∈ manuscriptRows N (fun _ => False), manuscriptPhysicalDensity N precision (policy t) /
        (Nat.totient (t.1 * t.2) : ℝ)) := mul_le_mul_of_nonneg_left hweighted (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [div_eq_mul_inv]
      ring

/-- The original policy supplies the finite-defect lower estimate averaged
with the positive reciprocal-totient weights of the unpaired rows. The
marked support and signed error use the same attached policy. -/
def ManuscriptU6Suppliers : Prop :=
  ∀ eta : ℝ, 0 < eta → ∀ ppError : ℝ, 0 < ppError →
    ∃ precisionMax : ℝ, 0 < precisionMax ∧
      ∀ precision : ℝ, 0 < precision → precision < 1 / 8 → precision < precisionMax →
      ∀ᶠ N : ℕ in atTop, Even N → ∃ policy : (ℕ × ℕ) → List ℕ → Bool,
        ((manuscriptPrimeHarmonic N - eta * manuscriptMass N) *
          (singularSeries N / Real.log (N : ℝ)) ≤
          ∑ t ∈ manuscriptRows N (fun _ => False),
            manuscriptRawDensity N (policy t) / (Nat.totient (t.1 * t.2) : ℝ)) ∧
        (∀ t ∈ manuscriptRows N (fun _ => False),
          ∀ q ∈ fixedEvenRoughSupport (policy t) N (Nat.ceil (cutoff N))
              (manuscriptBetaCutoff N precision) (cutoff N),
            fixedEvenRoughCoefficient (policy t) N (Nat.ceil (cutoff N))
              (manuscriptBetaCutoff N precision) (cutoff N) q ≠ 0 →
            (((t.1 * t.2) * q : ℕ) : ℝ) ≤ (N : ℝ) ^ (153 / 256 : ℝ)) ∧
        -ppError * singularNormalization N ≤ manuscriptSignedPrimeSum N precision
          (fun _ => False) policy

/-- The exact unpaired Y6 lower estimate follows from the averaged raw lower
density, rough support of the original rows, and a signed estimate for
the same attached coefficients. Both finite losses and the prime-prefix
normalization are paid within the prescribed tolerance. -/
theorem eventually_manuscript_Upsilon6_ge_of_suppliers
    (c : ℝ) (hc : 0 < c) (hharm : ∀ᶠ N : ℕ in atTop, c ≤ manuscriptPrimeHarmonic N)
    (hlicense : ManuscriptU6Suppliers) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ N : ℕ in atTop, Even N →
      (c - epsilon) * singularNormalization N ≤ currentChenUpsilon6 N (fun _ => False) := by
  intro epsilon heps
  have heps4 : 0 < epsilon / 4 := by positivity
  obtain ⟨A, hA, hmass⟩ := eventually_manuscriptMass_le
  let eta := epsilon / (16 * A)
  let r := min 1 (epsilon / (4 * c))
  have heta : 0 < eta := div_pos heps (by positivity)
  have hr : 0 < r := lt_min zero_lt_one (div_pos heps (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrc : r * c ≤ epsilon / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * c)).mp
      (min_le_right (1 : ℝ) (epsilon / (4 * c)))
    linarith only [h]
  obtain ⟨precisionMax, hmax, hlicensed⟩ := hlicense eta heta (epsilon / 4) heps4
  obtain ⟨precision, hp, hp8, hpmax, N₀, hN₀, hprojection⟩ :=
    exists_manuscriptPhysicalDensity_ge_raw eta (min precisionMax (1 / 1000)) heta
      (lt_min hmax (by norm_num))
  filter_upwards [hharm, hmass, eventually_prefix_relative r hr,
    eventually_ge_atTop N₀, hlicensed precision hp hp8 (hpmax.trans_le (min_le_left _ _)),
    eventually_uniform_pairCorrectionCost (599 / 1000) (by norm_num) (epsilon / 4) heps4]
    with N hh hM hpi hN hpol hcorrection
  intro hEven
  obtain ⟨policy, hraw, hrough, hpp⟩ := hpol hEven
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hlog := Real.log_pos hNr
  let P := ((chenPrimePrefix N).card : ℝ)
  let s := singularSeries N / Real.log (N : ℝ)
  let m := (N : ℝ) / Real.log (N : ℝ)
  let H := singularNormalization N
  have hP : 0 ≤ P := Nat.cast_nonneg _
  have hs : 0 ≤ s := div_nonneg (singularSeries_pos N).le hlog.le
  have hm : 0 ≤ m := div_nonneg (Nat.cast_nonneg _) hlog.le
  have hms : m * s = H := by
    simp only [m, s, H, singularNormalization, div_eq_mul_inv, pow_two, mul_inv_rev]
    ring
  have hH : 0 ≤ H := hms ▸ mul_nonneg hm hs
  have hhi : P * s ≤ 2 * H := by
    rw [← hms, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hs
    have h := (abs_le.mp hpi).2
    change P - m ≤ r * m at h
    linarith only [h, mul_le_mul_of_nonneg_right hr1 hm]
  have hlo : (1 - r) * H ≤ P * s := by
    rw [← hms, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hs
    have h := (abs_le.mp hpi).1
    change -(r * m) ≤ P - m at h
    linarith only [h]
  have hmain : (c - epsilon / 4) * H ≤ P * s * manuscriptPrimeHarmonic N := by
    calc
      _ ≤ ((1 - r) * H) * c := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (by linarith only [hrc]) hH
      _ ≤ P * s * c := mul_le_mul_of_nonneg_right hlo hc.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (mul_nonneg hP hs)
  have hM0 : 0 ≤ manuscriptMass N :=
    Finset.sum_nonneg (fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
  have hloss : P * s * ((2 * eta) * manuscriptMass N) ≤ (epsilon / 4) * H := by
    calc
      _ ≤ (2 * H) * ((2 * eta) * A) :=
        mul_le_mul hhi (mul_le_mul_of_nonneg_left hM (by positivity))
          (mul_nonneg (by positivity) hM0) (by positivity)
      _ = _ := by dsimp only [eta]; field_simp; ring
  have hphysical := manuscript_main_ge precision eta policy hraw
    (fun t _ => hprojection N hN hEven (policy t))
  have hcost := hcorrection (manuscriptRows N (fun _ => False)) policy
    (fun _ => manuscriptBetaCutoff N precision) (fun _ => manuscriptBetaLevel N precision)
    (manuscriptRows_subset_integer N (fun _ => False))
    (fun t ht k hk => (manuscriptBeta_active_lt_total_carrier hN1 (policy t)
      (hpmax.trans_le (min_le_right _ _)) (hrough t ht) hk).le)
  have hfinite := manuscriptRows_lower_with_beta (fun _ => False)
    (fun _ => manuscriptBetaCutoff N precision) (fun _ => manuscriptBetaLevel N precision)
    (fun _ _ => manuscriptBeta_gates hN1 hp hp8) policy
  have hcount' := (sub_le_sub_left hcost _).trans hfinite
  rw [manuscript_main_signed_eq] at hcount'
  change P * s * (manuscriptPrimeHarmonic N - (2 * eta) * manuscriptMass N) ≤ _ at hphysical
  change (c - epsilon) * H ≤ _
  change - (epsilon / 4) * H ≤ _ at hpp
  change _ + _ - (epsilon / 4) * H ≤ _ at hcount'
  rw [mul_sub] at hphysical
  linarith only [hphysical, hmain, hloss, hpp, hcount']

/-- The certified S1 integral is consumed on the actual unpaired sixth
count, conditional on the three row-policy suppliers. -/
theorem eventually_manuscript_Upsilon6_ge_S1 (hlicense : ManuscriptU6Suppliers) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ N : ℕ in atTop, Even N →
      ((30193 : ℝ) / 10000 - epsilon) * singularNormalization N ≤
        currentChenUpsilon6 N (fun _ => False) :=
  eventually_manuscript_Upsilon6_ge_of_suppliers (30193 / 10000) (by norm_num)
    (eventually_manuscriptPrimeHarmonic_gt_30193_div_10000.mono fun _ h => h.le) hlicense

end
end ImbalancedChen.P5U6CausalLevelGeometry
