import ImbalancedChen.P1FifthMiddleNormalizedPointwise
import ImbalancedChen.P1OriginalFifthMiddleShellRemainderSplit
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
G3 S1 exact minimal integrability replay. SOURCE_ONLY / NOT_COMPILED.
Pinned source base: ff9e6a51d20c34dc999eef64d7d8c994522a0260.
P1OriginalFifthUniformSmallRemainder 49595b3c8f8ce32665c7f2d389b363183901cec2; cut before undefined
P1OriginalFifthZeroCutoffLimit 1dfe6c3c26d72e86c7307884cd79ed59e87e9f69; cut before undefined
P1OriginalFifthUntruncatedIntegral b7a588f4380f3b45fb9fab05a64e943bbcc397d6; cut before undefined
Only original prefix bodies retained; imports hoisted, two inlined module imports removed,
sections closed explicitly. No new theorem, assumption or numerical check.
Run from a compatible existing project: lake env lean --stdin < this-file
Do not require a new .olean. Expected exit 0 and only propext, Classical.choice,
Quot.sound in all four axiom reports. Imported object provenance still requires audit.
Slava: HTTP 429; P1: Session terminated; local container: no Lean executable.
The exact same-coarse full arithmetic and retained-policy mean are not prerequisites
of P1ActualVariableFifthUntruncatedDomination.integrableOn_coarseMajorant.
-/


/-!
SOURCE_ONLY / UNCOMPILED / NOT_ROOT_ACCEPTED.

Uniform small-cutoff passage for the SAME original coarse fifth dictionary.
The actual arbitrary-residual lower-source supplier, original third-parent
gaps, moving quadratic prime-shell moment, exact signed split and proved
ultratiny moving-tail limit are composed here. No pointwise target bound,
shell mean or desired remainder conclusion is assumed. This module does
not identify this coarse dictionary with the corrected variable-old source.
-/

namespace ImbalancedChen.P1OriginalFifthUniformSmallRemainder

noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P1OriginalCoarseFifthContinuation
open HistoricalThirdCoarse.P1OriginalCoarseFifth
open P1OriginalFifthWeightedSourceReduction
open P1OriginalFifthMovingScaleLimit
open P1OriginalFifthMiddleShellBinMoment
open P1OriginalFifthMiddleShellFiniteBudget
open P1OriginalFifthMiddleShellMovingLimit
open P1OriginalFifthMiddleShellRemainderSplit
open P1FifthMiddleNormalizedPointwise

private theorem evenTargets_neBot : NeBot evenTargets := by
  have hd : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have he : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop
      (Filter.principal {N : ℕ | 0 < N ∧ Even N}) := by
    apply tendsto_principal.2
    exact Eventually.of_forall (fun n => ⟨by omega, ⟨n + 1, by omega⟩⟩)
  exact (tendsto_inf.2 ⟨hd, he⟩).neBot

/-- The generic actual same-cutoff lower pair specializes to the literal
coarse cellDifference. Both own-cube gates are proved from the original
third cube before removing them. The constants precede every cutoff. -/
theorem exists_eventually_cellDifference_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ),
      0 < omega → ∀ (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
        (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ),
      P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true →
      h45Check e chi m omega J4 cap4 J5 cap5 = true →
      ∀ a : ℝ, a ≤ omega / 6 →
      ∀ᶠ N : ℕ in evenTargets, ∀ cap : ℕ,
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ) →
      ∀ j ∈ selectedFifthCells e chi m omega J5,
      ∀ p ∈ shellCell e chi m omega (movingCutoff omega N) a N cap j,
      |cellDifference e chi m omega J4 cap4 cap5 N cap j p| ≤
        (C / omega ^ 3) * (actualPrimeTupleLog N p 4) ^ 2 := by
  obtain ⟨C, hC, hsource⟩ := exists_eventually_actualMinus_middle_quadratic_bound
  refine ⟨C, hC, ?_⟩
  intro e chi m omega homega J4 cap4 J5 cap5 h34 h45 a ha
  filter_upwards [(hsource omega homega).filter_mono inf_le_left,
    (eventually_ge_atTop (2 : ℕ)).filter_mono inf_le_left,
    (show ∀ᶠ N : ℕ in evenTargets, 0 < N ∧ Even N from
      (Filter.eventually_mem_principal _).filter_mono inf_le_right)]
    with N hs hN he cap hcap j hj p hp
  obtain ⟨hp, hmiddle, hsmall, ht⟩ := Finset.mem_filter.mp hp
  have hN' : 1 < N := by omega
  have hc : p ∈ candidates (e : ℝ) chi m omega N cap := by
    simpa only [sourceCarrier, candidates] using hp
  have hd := (mem_candidates_iff_log_on_cell (e : ℝ) chi m omega N cap hN' hcap p j ht).mp hc
  have hpos : ∀ i, 0 < p i := fun i => (hd.1 i).1.pos
  have hg := (mem_jointRegion (e : ℝ) chi m omega j _).mp hd.2
  have hactive := P1OriginalHistoricalFifthOwnCubeAffineGates.selected_cell_rough
    e chi m omega J5 j hj ht
  have hcurrent := P1OriginalHistoricalFifthOwnCubeAffineGates.selected_currentExponent
    e chi m omega J5 j hj ht
  have hcube : actualPrimeTupleLog N p 0 + actualPrimeTupleLog N p 1 +
      3 * actualPrimeTupleLog N p 2 < HistoricalThirdCoarse.levelExponent (e : ℝ)
        (HistoricalThirdCoarse.box m (thirdOwner j)) := by
    simpa only [hcurrent] using hg.2.2.2.2
  have h34j := old5_ge_original_third_of_h34Check e chi m omega J4 cap4 h34 j
  have h45j : (old5 e chi m omega J4 cap4 j : ℝ) ≤ cap5 j := by
    exact_mod_cast h45Check_sound e chi m omega J4 cap4 J5 cap5 h45 j hj
  have hgo := (HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap
    omega _ (old5 e chi m omega J4 cap4 j : ℝ) (actualPrimeTupleLog N p)
    hactive hcube (hg.2.1 (by decide : (2 : Fin 5) < 3)) h34j).2
  have hgn := (HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap
    omega _ (cap5 j : ℝ) (actualPrimeTupleLog N p)
    hactive hcube (hg.2.1 (by decide : (2 : Fin 5) < 3)) (h34j.trans h45j)).2
  have hgapOld : omega / 2 < (old5 e chi m omega J4 cap4 j : ℝ) -
      ∑ i, actualPrimeTupleLog N p i := by linarith
  have hgapNew : omega / 2 < (cap5 j : ℝ) -
      ∑ i, actualPrimeTupleLog N p i := by linarith
  have hRold := HistoricalThirdCoarse.P1OriginalSmallCoordinate.actual_quotient_gt_rpow_of_gap
    hN' p hpos (old5 e chi m omega J4 cap4 j : ℝ) (omega / 2) hgapOld
  have hRnew := HistoricalThirdCoarse.P1OriginalSmallCoordinate.actual_quotient_gt_rpow_of_gap
    hN' p hpos (cap5 j : ℝ) (omega / 2) hgapNew
  have hgateOld : (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 <
      (N : ℝ) ^ (old5 e chi m omega J4 cap4 j : ℝ) := by
    apply (actualPrimeTupleOwnCube_iff hN' p hpos _).mpr
    unfold primeTupleOwnCubeForm
    change (∑ i, actualPrimeTupleLog N p i) + 2 * actualPrimeTupleLog N p 4 < _
    linarith
  have hgateNew : (∏ i, p i : ℕ) * (p 4 : ℝ) ^ 2 < (N : ℝ) ^ (cap5 j : ℝ) := by
    apply (actualPrimeTupleOwnCube_iff hN' p hpos _).mpr
    unfold primeTupleOwnCubeForm
    change (∑ i, actualPrimeTupleLog N p i) + 2 * actualPrimeTupleLog N p 4 < _
    linarith
  have hb := hs cap he.2 (p 4 : ℝ)
    ((N : ℝ) ^ (old5 e chi m omega J4 cap4 j : ℝ) / (∏ i, p i : ℕ))
    ((N : ℝ) ^ (cap5 j : ℝ) / (∏ i, p i : ℕ)) a
    (by exact_mod_cast hpos 4) ((hd.1 4).2.2.2.le.trans hcap) ha
    hmiddle hsmall hRold.le hRnew.le
  have heq : cellDifference e chi m omega J4 cap4 cap5 N cap j p =
      (actualSmallRosserMinusDensity N cap (p 4 : ℝ)
          ((N : ℝ) ^ (cap5 j : ℝ) / (∏ i, p i : ℕ)) -
        actualSmallRosserMinusDensity N cap (p 4 : ℝ)
          ((N : ℝ) ^ (old5 e chi m omega J4 cap4 j : ℝ) / (∏ i, p i : ℕ))) *
          Real.log (N : ℝ) / singularSeries N := by
    simp only [cellDifference, actualPrimeTupleOwnCubeMinus,
      show (Fin.last 4 : Fin 5) = 4 by decide, if_pos hgateNew, if_pos hgateOld]
    ring
  rw [heq]
  simpa only [logCoordinate, actualPrimeTupleLog] using hb

/-- The absolute original coarse remainder is eventually O(a), with one
constant chosen before a and the arbitrary covering enumeration cap. -/
theorem exists_eventually_smallRemainder_abs_le_linear
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    ∃ D : ℝ, 0 < D ∧ ∀ a : ℝ, 0 < a → a ≤ min (19 / 96 : ℝ) (omega / 6) →
      ∀ cap : ℕ → ℕ,
      (∀ᶠ N : ℕ in evenTargets, (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) →
      ∀ᶠ N : ℕ in evenTargets,
        |P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)| ≤ D * a := by
  obtain ⟨C, hC, hpoint⟩ := exists_eventually_cellDifference_quadratic
  obtain ⟨M, hM, hmoment⟩ := exists_original_moving_middle_shell_quadratic_Oa
    omega homega homegaRho
  let q : ℝ := C / omega ^ 3
  let n : ℝ := ((selectedFifthCells e chi m omega J5).card : ℝ)
  let D : ℝ := 1 + q * n * M
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro a ha hamax cap hcap
  have haRho := hamax.trans (min_le_left _ _)
  have haomega := hamax.trans (min_le_right _ _)
  have hdelta := original_smallRemainder_movingCutoff_tendsto_zero_of_checks
    e chi m omega homega J4 cap4 J5 cap5 h34 h45 cap hcap
  have hdeltaAbs : ∀ᶠ N : ℕ in evenTargets,
      |P1OriginalFifthLimit.smallRemainder e chi m omega (movingCutoff omega N)
        J4 cap4 J5 cap5 N (cap N)| < a := by
    have hh := hdelta.abs
    exact hh.eventually (gt_mem_nhds (show |(0 : ℝ)| < a by simpa only [abs_zero] using ha))
  filter_upwards [hdeltaAbs,
    ((movingCutoff_tendsto_zero omega).eventually (gt_mem_nhds ha)).filter_mono inf_le_left,
    hpoint e chi m omega homega J4 cap4 J5 cap5 h34 h45 a haomega,
    hmoment e chi m a ha haRho J5, hcap,
    (eventually_ge_atTop (2 : ℕ)).filter_mono inf_le_left]
    with N hsmall hda hp hm hc hN
  have hN' : 1 < N := by omega
  have hs := normalized_signedShell_le_sum_quadraticMoments
    e chi m omega (movingCutoff omega N) a ha J4 cap4 J5 cap5 N (cap N) hN' hc
    1 q (by intro j hj p hmem; simpa only [mul_one, q] using hp (cap N) hc j hj p hmem)
  have hsum : (∑ j ∈ selectedFifthCells e chi m omega J5,
      shellMoment e chi m omega (movingCutoff omega N) a N (cap N) j) ≤ n * (M * a) := by
    calc
      _ ≤ ∑ _j ∈ selectedFifthCells e chi m omega J5, M * a :=
        Finset.sum_le_sum (fun j hj => hm (cap N) hc j hj)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, n]
  have hshell : |signedShell e chi m omega (movingCutoff omega N) a
      J4 cap4 J5 cap5 N (cap N)| ≤ q * (n * (M * a)) := by
    simpa only [mul_one] using hs.trans (mul_le_mul_of_nonneg_left hsum hq)
  calc
    _ = |P1OriginalFifthLimit.smallRemainder e chi m omega (movingCutoff omega N)
        J4 cap4 J5 cap5 N (cap N) + signedShell e chi m omega (movingCutoff omega N) a
          J4 cap4 J5 cap5 N (cap N)| := congrArg abs
      (smallRemainder_split e chi m omega (movingCutoff omega N) a hda.le
        J4 cap4 J5 cap5 N (cap N) hN' hc)
    _ ≤ |P1OriginalFifthLimit.smallRemainder e chi m omega (movingCutoff omega N)
        J4 cap4 J5 cap5 N (cap N)| + |signedShell e chi m omega (movingCutoff omega N) a
          J4 cap4 J5 cap5 N (cap N)| := abs_add_le _ _
    _ ≤ a + q * (n * (M * a)) := add_le_add hsmall.le hshell
    _ = D * a := by dsimp [D]; ring

end
end ImbalancedChen.P1OriginalFifthUniformSmallRemainder



/-!
SOURCE_ONLY / UNCOMPILED / NOT_ROOT_ACCEPTED.

The actual uniform arithmetic tail constructs the zero-cutoff limit of the
SAME coarse original fifth selected integrals by completeness of the reals.
The full actual saving then converges to that constructed value. No mean
or zero-cutoff integral is supplied as an assumption. The corrected variable
old-parent dictionary remains distinct.
-/

namespace ImbalancedChen.P1OriginalFifthZeroCutoffLimit
noncomputable section
open Filter Topology Set
open scoped Classical BigOperators
open P1OriginalCoarseFifthContinuation P1OriginalFifthIntegral
open P1OriginalFifthMovingScaleLimit P1OriginalFifthUniformSmallRemainder

private theorem evenTargets_nonempty : NeBot evenTargets := by
  have hd : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have he : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop
      (Filter.principal {N : ℕ | 0 < N ∧ Even N}) := by
    apply tendsto_principal.2
    exact Eventually.of_forall (fun n => ⟨by omega, ⟨n + 1, by omega⟩⟩)
  exact (tendsto_inf.2 ⟨hd, he⟩).neBot

def normalizedActualSaving (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) (N cap : ℕ) : ℝ :=
  actualHistoricalFifthSaving
    (HistoricalThirdCoarse.initialPolicy (e : ℝ) m (N : ℝ))
    (HistoricalThirdCoarse.rawLevel (e : ℝ) chi m omega (N : ℝ))
    (P1OriginalCoarseContinuation.level4 e chi m omega J4 cap4 (N : ℝ))
    (level5 e chi m omega J4 cap4 J5 cap5 (N : ℝ))
    N cap ((N : ℝ) ^ (19 / 96 : ℝ)) * Real.log (N : ℝ) / singularSeries N

theorem exists_cutoff_difference_le
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    ∃ D : ℝ, 0 < D ∧ ∀ a b : ℝ,
      0 < a → a < min (19 / 96 : ℝ) (omega / 6) →
      0 < b → b < min (19 / 96 : ℝ) (omega / 6) →
      |selectedIntegral e chi m omega a J4 cap4 J5 cap5 -
        selectedIntegral e chi m omega b J4 cap4 J5 cap5| ≤ D * (a + b) := by
  obtain ⟨D, hD, hbound⟩ := exists_eventually_smallRemainder_abs_le_linear
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45
  refine ⟨D, hD, ?_⟩
  intro a b ha hamax hb hbmax
  letI : NeBot evenTargets := evenTargets_nonempty
  let cap : ℕ → ℕ := fun N => Nat.ceil ((N : ℝ) ^ (19 / 96 : ℝ))
  have hc : ∀ᶠ N : ℕ in evenTargets,
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ) :=
    Eventually.of_forall (fun N => Nat.le_ceil _)
  have hla := P1OriginalFifthLimit.tendsto_actualSaving_sub_smallRemainder
    e chi m omega a ha (hamax.trans_le (min_le_left _ _)) J4 cap4 J5 cap5 cap hc
  have hlb := P1OriginalFifthLimit.tendsto_actualSaving_sub_smallRemainder
    e chi m omega b hb (hbmax.trans_le (min_le_left _ _)) J4 cap4 J5 cap5 cap hc
  have hlim : Tendsto (fun N : ℕ =>
      P1OriginalFifthLimit.smallRemainder e chi m omega b J4 cap4 J5 cap5 N (cap N) -
      P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N))
      evenTargets (𝓝 (selectedIntegral e chi m omega a J4 cap4 J5 cap5 -
        selectedIntegral e chi m omega b J4 cap4 J5 cap5)) := by
    convert hla.sub hlb using 1
    funext N
    ring
  have hpair : ∀ᶠ N : ℕ in evenTargets,
      |P1OriginalFifthLimit.smallRemainder e chi m omega b J4 cap4 J5 cap5 N (cap N) -
        P1OriginalFifthLimit.smallRemainder e chi m omega a J4 cap4 J5 cap5 N (cap N)| ≤
        D * (a + b) := by
    filter_upwards [hbound a ha hamax.le cap hc, hbound b hb hbmax.le cap hc]
      with N hA hB
    exact (abs_sub _ _).trans (by linarith)
  exact le_of_tendsto hlim.abs hpair

theorem cauchy_selectedIntegral_at_zero
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    Cauchy (Filter.map (fun a : ℝ => selectedIntegral e chi m omega a J4 cap4 J5 cap5)
      (𝓝[Ioi 0] (0 : ℝ))) := by
  obtain ⟨D, hD, hbound⟩ := exists_cutoff_difference_le
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45
  let I : ℝ → ℝ := fun a => selectedIntegral e chi m omega a J4 cap4 J5 cap5
  let mu : ℝ := min (19 / 96 : ℝ) (omega / 6)
  have hmu : 0 < mu := lt_min (by norm_num) (by positivity)
  apply Metric.cauchy_iff.2
  refine ⟨inferInstance, ?_⟩
  intro epsilon hepsilon
  let delta := min mu (epsilon / (2 * D))
  have hdelta : 0 < delta := lt_min hmu (by positivity)
  refine ⟨I '' Ioo 0 delta, ?_, ?_⟩
  · apply Filter.mem_map.2
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ a : ℝ in 𝓝[Ioi 0] (0 : ℝ), a < delta from
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hdelta))] with a ha haD
    exact ⟨a, ⟨ha, haD⟩, rfl⟩
  · intro x hx y hy
    obtain ⟨a, ⟨ha, had⟩, rfl⟩ := hx
    obtain ⟨b, ⟨hb, hbd⟩, rfl⟩ := hy
    have hamu : a < mu := had.trans_le (min_le_left _ _)
    have hbmu : b < mu := hbd.trans_le (min_le_left _ _)
    have hA := (lt_div_iff₀ (show 0 < 2 * D by positivity)).mp
      (had.trans_le (min_le_right _ _))
    have hB := (lt_div_iff₀ (show 0 < 2 * D by positivity)).mp
      (hbd.trans_le (min_le_right _ _))
    rw [Real.dist_eq]
    exact (hbound a b ha hamu hb hbmu).trans_lt (by nlinarith)

theorem exists_selectedIntegral_zero_cutoff_limit
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true) :
    ∃ L : ℝ, Tendsto (fun a : ℝ => selectedIntegral e chi m omega a J4 cap4 J5 cap5)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 L) :=
  cauchy_map_iff_exists_tendsto.1 (cauchy_selectedIntegral_at_zero
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45)

end
end ImbalancedChen.P1OriginalFifthZeroCutoffLimit



/-!
SOURCE_ONLY / UNCOMPILED / NOT_ROOT_ACCEPTED.

The full positive SAME-coarse original fifth source, with its true gated
canonical lower kernel, is integrable. Integrability follows from kernel
positivity, the constructed bounded cutoff integrals and exact exhaustion.
The full Lebesgue integral equals the actual arithmetic and retained-policy
saving mean. No full-integral or mean supplier is assumed. This is not an
identification with the corrected variable-old manuscript dictionary.
-/

namespace ImbalancedChen.P1OriginalFifthUntruncatedIntegral
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical BigOperators
open P1OriginalCoarseFifthContinuation P1OriginalFifthIntegral
open P1OriginalFifthMovingScaleLimit P1OriginalFifthZeroCutoffLimit

abbrev Tuple := Fin 5 → ℝ

def fullCell (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m) : Set Tuple :=
  {t | ∀ i, 0 < t i} ∩
    (logPrimeBox (fun _ : Fin 5 => 0) (fun _ => (19 / 96 : ℝ)) ∩
      P1OriginalFifthLimit.sourceRegion e chi m omega j)

def fullCellIntegral (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (cap5 : Label5 m → ℚ) (j : Label5 m) : ℝ :=
  ∫ t in fullCell e chi m omega j,
    cellKernel (old5 e chi m omega J4 cap4 j : ℝ) (cap5 j : ℝ) t

def fullSelectedIntegral (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    fullCellIntegral e chi m omega J4 cap4 cap5 j

def cutoff (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity

theorem cutoff_tendsto_zero : Tendsto cutoff atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem cutoff_tendsto_right : Tendsto cutoff atTop (𝓝[Ioi 0] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨cutoff_tendsto_zero, Eventually.of_forall cutoff_pos⟩

theorem fullCell_measurable (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m) :
    MeasurableSet (fullCell e chi m omega j) := by
  have hp : MeasurableSet {t : Tuple | ∀ i, 0 < t i} := by
    have heq : {t : Tuple | ∀ i, 0 < t i} = ⋂ i : Fin 5, {t : Tuple | 0 < t i} := by
      ext t
      simp only [mem_iInter, mem_setOf_eq]
    rw [heq]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_lt measurable_const (measurable_pi_apply i))
  apply hp.inter
  apply (measurableSet_logPrimeBox _ _).inter
  exact (measurableSet_logPrimeMeshCell _ _ _ _).inter
    (HistoricalThirdCoarse.P1OriginalCoarseFifth.measurableSet_jointRegion _ _ _ _ _)

theorem truncatedCell_subset_fullCell (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    {a : ℝ} (ha : 0 < a) (j : Label5 m) :
    truncatedCell e chi m omega a j ⊆ fullCell e chi m omega j := by
  intro t ht
  refine ⟨fun i => ha.trans_le (mem_logPrimeBox.mp ht.1 i).1, ?_, ht.2⟩
  exact mem_logPrimeBox.mpr (fun i =>
    ⟨(ha.trans_le (mem_logPrimeBox.mp ht.1 i).1).le, (mem_logPrimeBox.mp ht.1 i).2⟩)

theorem eventually_mem_truncatedCell (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (j : Label5 m) {t : Tuple} (ht : t ∈ fullCell e chi m omega j) :
    ∀ᶠ n : ℕ in atTop, t ∈ truncatedCell e chi m omega (cutoff n) j := by
  have hc : ∀ᶠ n : ℕ in atTop, ∀ i : Fin 5, cutoff n < t i :=
    eventually_all.2 (fun i => cutoff_tendsto_zero.eventually (gt_mem_nhds (ht.1 i)))
  filter_upwards [hc] with n hn
  exact ⟨mem_logPrimeBox.mpr (fun i => ⟨(hn i).le, (mem_logPrimeBox.mp ht.2.1 i).2⟩), ht.2.2⟩

theorem fullCell_eq_iUnion_truncatedCell (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (j : Label5 m) :
    fullCell e chi m omega j = ⋃ n : ℕ, truncatedCell e chi m omega (cutoff n) j := by
  ext t
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := (eventually_mem_truncatedCell e chi m omega j ht).exists
    exact mem_iUnion.2 ⟨n, hn⟩
  · intro ht
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    exact truncatedCell_subset_fullCell e chi m omega (cutoff_pos n) j hn

theorem truncatedCell_aecover (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m) :
    AECover (volume.restrict (fullCell e chi m omega j)) atTop
      (fun n : ℕ => truncatedCell e chi m omega (cutoff n) j) where
  measurableSet n := truncatedCell_measurable e chi m omega (cutoff n) j
  ae_eventually_mem := by
    filter_upwards [ae_restrict_mem (fullCell_measurable e chi m omega j)] with t ht
    exact eventually_mem_truncatedCell e chi m omega j ht

theorem kernel_nonneg_on_fullCell
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true)
    (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5)
    {t : Tuple} (ht : t ∈ fullCell e chi m omega j) :
    0 ≤ cellKernel (old5 e chi m omega J4 cap4 j : ℝ) (cap5 j : ℝ) t := by
  have hlevel : (old5 e chi m omega J4 cap4 j : ℝ) ≤ cap5 j := by
    exact_mod_cast h45Check_sound e chi m omega J4 cap4 J5 cap5 h45 j hj
  unfold cellKernel reciprocalWeight
  exact mul_nonneg (sub_nonneg.mpr (p1PrimeOwnCubeGatedProfile_mono t (ht.1 _) hlevel))
    (Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (ht.1 i).le))

theorem cellIntegral_nonneg
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a)
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true)
    (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5) :
    0 ≤ cellIntegral e chi m omega a J4 cap4 cap5 j := by
  exact setIntegral_nonneg (truncatedCell_measurable e chi m omega a j)
    (fun t ht => kernel_nonneg_on_fullCell e chi m omega J4 cap4 J5 cap5 h45 j hj
      (truncatedCell_subset_fullCell e chi m omega ha j ht))

/-- Integrability is concluded from bounded cutoff integrals, positivity,
and exact exhaustion; it is not supplied as a full-integral hypothesis. -/
theorem integrableOn_kernel_fullCell
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J4 : Finset (Label4 m)) (cap4 : Label4 m → ℚ)
    (J5 : Finset (Label5 m)) (cap5 : Label5 m → ℚ)
    (h34 : P1OriginalCoarseContinuation.h34Check e chi m omega J4 cap4 = true)
    (h45 : h45Check e chi m omega J4 cap4 J5 cap5 = true)
    (j : Label5 m) (hj : j ∈ selectedFifthCells e chi m omega J5) :
    IntegrableOn (cellKernel (old5 e chi m omega J4 cap4 j : ℝ) (cap5 j : ℝ))
      (fullCell e chi m omega j) := by
  obtain ⟨L, hL⟩ := exists_selectedIntegral_zero_cutoff_limit
    e chi m omega homega homegaRho J4 cap4 J5 cap5 h34 h45
  obtain ⟨B, hB⟩ := (hL.comp cutoff_tendsto_right).isBoundedUnder_le
  have hfi : ∀ n : ℕ, IntegrableOn
      (cellKernel (old5 e chi m omega J4 cap4 j : ℝ) (cap5 j : ℝ))
      (truncatedCell e chi m omega (cutoff n) j)
      (volume.restrict (fullCell e chi m omega j)) := by
    intro n
    change Integrable _ ((volume.restrict _).restrict _)
    rw [Measure.restrict_restrict_of_subset
      (truncatedCell_subset_fullCell e chi m omega (cutoff_pos n) j)]
    exact integrableOn_cellKernel e chi m omega (cutoff_pos n) j _ _
  have hnn : ∀ᵐ t ∂volume.restrict (fullCell e chi m omega j),
      0 ≤ cellKernel (old5 e chi m omega J4 cap4 j : ℝ) (cap5 j : ℝ) t := by
    filter_upwards [ae_restrict_mem (fullCell_measurable e chi m omega j)] with t ht
    exact kernel_nonneg_on_fullCell e chi m omega J4 cap4 J5 cap5 h45 j hj ht
  apply (truncatedCell_aecover e chi m omega j).integrable_of_integral_bounded_of_nonneg_ae
    B hfi hnn
  filter_upwards [hB] with n hn
  change (∫ t, cellKernel (old5 e chi m omega J4 cap4 j : ℝ) (cap5 j : ℝ) t
    ∂(volume.restrict (fullCell e chi m omega j)).restrict
      (truncatedCell e chi m omega (cutoff n) j)) ≤ B
  rw [Measure.restrict_restrict_of_subset
    (truncatedCell_subset_fullCell e chi m omega (cutoff_pos n) j)]
  change cellIntegral e chi m omega (cutoff n) J4 cap4 cap5 j ≤ B
  exact (Finset.single_le_sum (fun k hk =>
    cellIntegral_nonneg e chi m omega (cutoff n) (cutoff_pos n) J4 cap4 J5 cap5 h45 k hk) hj).trans hn

end
end ImbalancedChen.P1OriginalFifthUntruncatedIntegral

#print axioms ImbalancedChen.P1OriginalFifthUniformSmallRemainder.exists_eventually_smallRemainder_abs_le_linear
#print axioms ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_cutoff_difference_le
#print axioms ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_selectedIntegral_zero_cutoff_limit
#print axioms ImbalancedChen.P1OriginalFifthUntruncatedIntegral.integrableOn_kernel_fullCell
