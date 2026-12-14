import Mathlib.Topology.UniformSpace.Dini
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveAmplitudeLimit
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveFactorEvenLimitBridge
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceSeriesPairing
import MathlibNt.SieveTheory.LiLiuPrereqWFCoarseDensitySource

/-!
F075.raw.rev1 (V4): the positive odd-source residual at s down to 1.

For 1 < s <= 3, the finite odd source layers have an exact first-cube
reindexing. Every nonempty continuation layer (k > 0) is unchanged after
multiplication by s versus 3; the k = 0 empty continuation contributes the
positive correction 3-s. The finite partial sum identity is retained before
passing to the genuine source series.

For s >= 3, first fix a compact interval [3,S]. The actual odd source
partial sums are continuous, monotone increasing, and converge pointwise
to the continuous JR source F-1. Dini then gives uniform convergence on
that compact interval. This is the fixed-positive-truncation / compact
uniform-limit order; no uniformity as s tends to 1 is inferred from a
pointwise limit.

Only the positive odd-source residual is used. No even lower residual is
subtracted, and no finite signed sieve difference is declared nonnegative.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology
open scoped Classical BigOperators
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open SwitchingPrinciple.SuzukiLemma144KappaOne

/-- Termwise exact first-cube reindexing of the actual odd Suzuki source
layer. The base layer is the only term that changes. -/
theorem f075_raw_rev1_odd_layer_reindex
    {k : ℕ} {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    s * suzukiLayer 1 2 (2 * k + 1) s =
      3 * suzukiLayer 1 2 (2 * k + 1) 3 +
        (if k = 0 then 3 - s else 0) := by
  by_cases hk0 : k = 0
  · subst k
    simp only [mul_zero, zero_add]
    rw [SuzukiFiniteContinuousLayers.suzukiLayer_one_one_two
      (by linarith) hs3,
      SuzukiFiniteContinuousLayers.suzukiLayer_one_one_two_eq_zero_of_three_le
        (by norm_num : (3 : ℝ) ≤ 3)]
    simp only [mul_zero, zero_add, if_pos]
    field_simp
  · rw [if_neg hk0, add_zero]
    apply mul_suzukiLayer_one_two_odd_eq_three_mul_at_three
    · omega
    · omega
    · exact le_of_lt hs1
    · exact hs3


/-- A nonempty continuation word is exactly preserved by the first-cube
reassignment from s to 3. -/
theorem f075_raw_rev1_nonempty_continuation
    (k : ℕ) (hk : 0 < k) {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    s * suzukiLayer 1 2 (2 * k + 1) s =
      3 * suzukiLayer 1 2 (2 * k + 1) 3 := by
  have h := f075_raw_rev1_odd_layer_reindex (k := k) hs1 hs3
  simpa [Nat.ne_of_gt hk] using h

/-- The empty continuation tail is not discarded: it contributes exactly
the positive first-cube correction 3-s. -/
theorem f075_raw_rev1_empty_continuation
    {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    s * suzukiLayer 1 2 1 s =
      3 * suzukiLayer 1 2 1 3 + (3 - s) := by
  simpa using (f075_raw_rev1_odd_layer_reindex (k := 0) hs1 hs3)

/-- The odd source residual is nonnegative on its full domain; no
negative even-source contribution is used in the first-cube argument. -/
theorem f075_raw_rev1_positive_source_residual
    {s : ℝ} (hs1 : 1 < s) :
    0 ≤ suzukiProposition118SourceTPlus s := by
  exact tsum_nonneg (suzukiLayer_one_two_odd_nonneg hs1)

/-- The positive odd source residual itself has the exact first-cube
formula throughout 1<s≤3. This is the source-side upper factor identity
needed as s decreases to 1. -/
theorem f075_raw_rev1_source_factor_first_cube
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    1 + suzukiProposition118SourceTPlus s =
      suzukiLowerSieveAmplitude / s := by
  have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH hs1 hs3
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  calc
    1 + suzukiProposition118SourceTPlus s =
        (s + s * suzukiProposition118SourceTPlus s) / s := by
          field_simp [hs0]
    _ = suzukiLowerSieveAmplitude / s := by rw [h]; ring

/-- The exact first-cube formula in the manuscript's Euler-constant
normalization. -/
theorem f075_raw_rev1_source_factor_euler
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    1 + suzukiProposition118SourceTPlus s =
      2 * Real.exp Real.eulerMascheroniConstant / s := by
  rw [f075_raw_rev1_source_factor_first_cube hH hs1 hs3,
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract hH]

/-- Reassigning the positive ordinary upper residual to s=3 changes only
the empty-tail correction already exposed at finite depth. -/
theorem f075_raw_rev1_source_factor_reassign_to_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    1 + suzukiProposition118SourceTPlus s =
      (3 / s) * (1 + suzukiProposition118SourceTPlus 3) := by
  rw [f075_raw_rev1_source_factor_first_cube hH hs1 hs3,
    f075_raw_rev1_source_factor_first_cube hH (by norm_num) (by norm_num)]
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  field_simp [hs0]

/-- The whole finite odd partial sum reindexes exactly to s=3. The
correction 3-s is the retained empty-continuation term, not an omitted tail. -/
theorem f075_raw_rev1_partial_sum_first_cube
    (m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    s * suzukiOddSourceUpperPartialSum m s =
      3 * suzukiOddSourceUpperPartialSum m 3 + (3 - s) := by
  have hs := mul_suzukiOddSourceUpperPartialSum_eq_finiteAmplitude_sub
    hm (by linarith) hs3
  have h3 := mul_suzukiOddSourceUpperPartialSum_eq_finiteAmplitude_sub
    hm (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 3)
  linarith

/-- The same first-cube identity on the literal finite odd source
layer used by the Rosser upper residual, not merely on its notation as a
partial sum. -/
theorem f075_raw_rev1_finite_odd_source_layer
    (m : ℕ) {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    s * finiteSourceLayer 1 2 (2 * m + 1) s =
      3 * finiteSourceLayer 1 2 (2 * m + 1) 3 + (3 - s) := by
  rw [finiteSourceLayer_two_mul_add_one_eq_oddPartialSum,
    finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
  exact f075_raw_rev1_partial_sum_first_cube (m + 1) (by omega) hs1 hs3

/-- The empty-tail correction is strictly positive below the first-cube
endpoint; hence this reassignment is used only in the positive residual
direction. -/
theorem f075_raw_rev1_empty_tail_positive
    {s : ℝ} (hs : s < 3) :
    0 < 3 - s := by
  linarith

/-- Each genuine odd Suzuki source layer is continuous on the closed
series range. The regular Kappa-one model is restricted to its exact
closed domain before identifying it with the source layer. -/
theorem f075_raw_rev1_odd_layer_continuous_on (n : ℕ) :
    ContinuousOn (suzukiLayer 1 2 n) (Set.Ici (2 : ℝ)) := by
  have hreg := (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) n).continuous
  have hsub : Set.Ici (2 : ℝ) ⊆ KappaOneModel.closedDomain 2 n := by
    intro s hs
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici] at hs ⊢
    have heps : KappaOneModel.eps n ≤ 1 := by
      unfold KappaOneModel.eps
      omega
    have hle : (2 : ℝ) - KappaOneModel.eps n ≤ 2 :=
      sub_le_self 2 (Nat.cast_nonneg _)
    linarith
  exact (hreg.mono hsub).congr fun s _ =>
    (KappaOneModel.layer_eq_suzukiLayer 2 n s).symm

/-- The finite odd source partial sums are continuous on the full closed
series range, by induction on the exact finite-sum successor identity. -/
theorem f075_raw_rev1_odd_partial_continuous_on (m : ℕ) :
    ContinuousOn (suzukiOddSourceUpperPartialSum m) (Set.Ici (2 : ℝ)) := by
  induction m with
  | zero =>
      change ContinuousOn
        (fun s : ℝ => ∑ k ∈ Finset.range 0, suzukiLayer 1 2 (2 * k + 1) s)
        (Set.Ici (2 : ℝ))
      simp only [Finset.range_zero, Finset.sum_empty]
      exact continuousOn_const
  | succ m ih =>
      have heq : suzukiOddSourceUpperPartialSum (m + 1) =
          suzukiOddSourceUpperPartialSum m + suzukiLayer 1 2 (2 * m + 1) := by
        funext s
        exact suzukiOddSourceUpperPartialSum_succ m s
      rw [heq]
      exact ih.add (f075_raw_rev1_odd_layer_continuous_on (2 * m + 1))

/-- The genuine odd source limit is continuous on every fixed compact
interval [3,S], using the exact JR identity on s≥3. -/
theorem f075_raw_rev1_odd_source_continuous_on
    {S : ℝ} :
    ContinuousOn suzukiProposition118SourceTPlus (Set.Icc (3 : ℝ) S) := by
  have hJR : ContinuousOn (fun s => jr1965F s - 1)
      (Set.Icc (3 : ℝ) S) := by
    apply (continuousOn_jr1965F.sub continuousOn_const).mono
    intro s hs
    change 0 < s
    linarith [hs.1]
  apply hJR.congr
  intro s hs
  exact (sourceParity_eq_jr1965 (by linarith [hs.1])).1

/-- Pointwise convergence of the actual finite odd source partial sums
to the genuine odd source series at every point s≥3. -/
theorem f075_raw_rev1_odd_partial_tendsto
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 ≤ s) :
    Tendsto (fun m => suzukiOddSourceUpperPartialSum m s)
      atTop (𝓝 (suzukiProposition118SourceTPlus s)) := by
  exact (summable_suzukiProposition118SourceTPlus_of_sourceContract
    hH (by linarith [hs])).hasSum.tendsto_sum_nat

/-- For every fixed compact interval [3,S], the actual odd source partial
sums converge uniformly to their genuine positive source series. Dini is
applied only after the positive truncation has been fixed. -/
theorem f075_raw_rev1_odd_partial_sums_uniform_on_compact
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {S : ℝ} :
    TendstoUniformlyOn
      (fun m s => suzukiOddSourceUpperPartialSum m s)
      suzukiProposition118SourceTPlus atTop (Set.Icc (3 : ℝ) S) := by
  have hpartialIcc : ∀ m : ℕ,
      ContinuousOn (fun s => suzukiOddSourceUpperPartialSum m s)
        (Set.Icc (3 : ℝ) S) := by
    intro m
    exact (f075_raw_rev1_odd_partial_continuous_on m).mono (by
      intro s hs
      exact Set.mem_Ici.mpr (by linarith [hs.1]))
  have hmono : ∀ s ∈ Set.Icc (3 : ℝ) S,
      Monotone (fun m => suzukiOddSourceUpperPartialSum m s) := by
    intro s hs m n hmn
    unfold suzukiOddSourceUpperPartialSum
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    intro k hk hkn
    exact suzukiLayer_one_two_odd_nonneg (by linarith [hs.1]) k
  have hlimit := f075_raw_rev1_odd_source_continuous_on (S := S)
  have hpoint : ∀ s ∈ Set.Icc (3 : ℝ) S,
      Tendsto (fun m => suzukiOddSourceUpperPartialSum m s)
        atTop (𝓝 (suzukiProposition118SourceTPlus s)) := by
    intro s hs
    exact f075_raw_rev1_odd_partial_tendsto hH (by linarith [hs.1])
  exact Monotone.tendstoUniformlyOn_of_forall_tendsto
    (s := Set.Icc (3 : ℝ) S) isCompact_Icc
    hpartialIcc hmono hlimit hpoint

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_odd_layer_continuous_on
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_odd_partial_continuous_on
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_odd_source_continuous_on
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_odd_partial_tendsto

/-- Specialize the compact Dini supplier to the manuscript's actual
Section-13 source contract. The chosen compact interval [3,4] is a fixed
nonempty subinterval of the source range, independent of the physical
small-prime cutoff. -/
theorem f075_raw_rev1_actual_source_uniform_on_compact (S : ℝ) :
    TendstoUniformlyOn
      (fun m s => suzukiOddSourceUpperPartialSum m s)
      suzukiProposition118SourceTPlus atTop (Set.Icc (3 : ℝ) S) :=
  f075_raw_rev1_odd_partial_sums_uniform_on_compact
    jr1965Section13HatSourceContract

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_actual_source_uniform_on_compact

/-- Subtract the finite positive odd prefix before estimating. The exact
first-cube identity gives the same scaled residual at s and at 3. -/
theorem f075_raw_rev1_first_cube_error_identity
    (m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    s * (suzukiProposition118SourceTPlus s -
          suzukiOddSourceUpperPartialSum m s) =
      3 * (suzukiProposition118SourceTPlus 3 -
          suzukiOddSourceUpperPartialSum m 3) := by
  have hs0 : 0 < s := by linarith
  have hsource := f075_raw_rev1_source_factor_reassign_to_three
    jr1965Section13HatSourceContract hs1 hs3
  have hsource' : s * (1 + suzukiProposition118SourceTPlus s) =
      3 * (1 + suzukiProposition118SourceTPlus 3) := by
    rw [hsource]
    field_simp [hs0.ne']
  have hpartial := f075_raw_rev1_partial_sum_first_cube m hm hs1 hs3
  nlinarith only [hsource', hpartial]

/-- The compact-uniform source estimate extends to the full open lower
endpoint 1<s, using first-cube reindexing, not Dini at a singular boundary.
The uniform truncation depth still precedes any subsequent N-limit. -/
theorem f075_raw_rev1_actual_source_uniform_Ioc (S : ℝ) :
    TendstoUniformlyOn
      (fun m s => suzukiOddSourceUpperPartialSum m s)
      suzukiProposition118SourceTPlus atTop (Set.Ioc (1 : ℝ) S) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta heta
  have hbig := (Metric.tendstoUniformlyOn_iff.mp
    (f075_raw_rev1_actual_source_uniform_on_compact (max 3 S) (le_max_left 3 S)))
      (eta / 3) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbig] with m hm hb
  intro s hs
  have hs1 : 1 < s := hs.1
  by_cases hs3 : s ≤ 3
  · have hz := hb 3 ⟨le_rfl, le_max_left _ _⟩
    rw [Real.dist_eq] at hz ⊢
    have heq := congrArg abs (f075_raw_rev1_first_cube_error_identity m hm hs1 hs3)
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < s by linarith),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at heq
    have hle := mul_le_mul_of_nonneg_right hs1.le
      (abs_nonneg (suzukiProposition118SourceTPlus s -
        suzukiOddSourceUpperPartialSum m s))
    linarith only [heq, hle, hz]
  · exact (hb s ⟨le_of_lt (lt_of_not_ge hs3),
      hs.2.trans (le_max_right _ _)⟩).trans (by linarith)


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_nonempty_continuation
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_empty_continuation
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_odd_layer_reindex
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_source_factor_first_cube
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_source_factor_euler
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_source_factor_reassign_to_three
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_positive_source_residual
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_partial_sum_first_cube
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_finite_odd_source_layer
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_odd_partial_sums_uniform_on_compact
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_actual_source_uniform_on_compact

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev1_actual_source_uniform_Ioc
