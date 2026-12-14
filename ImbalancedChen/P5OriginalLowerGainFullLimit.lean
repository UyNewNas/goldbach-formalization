import ImbalancedChen.P5OriginalLowerGainCompactLimit
import ImbalancedChen.F075V4HistoricalWallMass
import ImbalancedChen.ActualSieveGapTailBounds
import ImbalancedChen.P4AActualSquaredGapDecay
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! F089: removal of the positive cutoff for the same complete original
history, followed by the already accepted common finite-policy limit. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor
open OriginalU2CoupledRecurrenceSourceOnly
open P4AActualSquaredGapDecay20261024zSourceOnly

def lowerGainPositiveBox (S : CompactStart) (r : ℕ) : Set (Fin r → ℝ) :=
  univ.pi (fun _ => Ioo (0:ℝ) (startCutoff S.start:ℝ))

def lowerGainIdealThreeKernel (S : CompactStart) (t : Fin 3 → ℝ) : ℝ :=
  (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) then
    lowerGainPlusProfile (249/448) t -
      lowerGainPlusProfile (lowerGainIdealThird S t) t else 0) * ∏ i,1/t i

def lowerGainIdealFourKernel (S : CompactStart) (t : Fin 4 → ℝ) : ℝ :=
  (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
        (historicalPrefixProject (by decide : 3≤4) t) then
    primeOwnCubeGatedProfile (lowerGainIdealFourth S t) t -
      primeOwnCubeGatedProfile (lowerGainIdealThird S
        (historicalPrefixProject (by decide : 3≤4) t)) t else 0) * ∏ i,1/t i

def lowerGainIdealFiveKernel (S : CompactStart) (t : Fin 5 → ℝ) : ℝ :=
  (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
        (historicalPrefixProject (by decide : 3≤4)
          (historicalPrefixProject (by decide : 4≤5) t)) then
    lowerGainPlusProfile (lowerGainIdealFourth S
      (historicalPrefixProject (by decide : 4≤5) t)) t -
      lowerGainPlusProfile (lowerGainIdealFifth S t) t else 0) * ∏ i,1/t i

def lowerGainFullThreeIntegral (S : CompactStart) : ℝ :=
  ∫ t in lowerGainPositiveBox S 3, lowerGainIdealThreeKernel S t

def lowerGainFullFourIntegral (S : CompactStart) : ℝ :=
  ∫ t in lowerGainPositiveBox S 4, lowerGainIdealFourKernel S t

def lowerGainFullFiveIntegral (S : CompactStart) : ℝ :=
  ∫ t in lowerGainPositiveBox S 5, lowerGainIdealFiveKernel S t

private theorem f089_upper_nonneg {s : ℝ} (hs : 1<s) : 0≤upper s := by
  apply div_nonneg _ A_pos.le
  rw [← P1FourthNearOneKernel.closedUpper_eq_actual hs]
  exact P1FourthNearOneKernel.closedUpper_nonneg hs.le

private theorem f089_upper_diff {x y : ℝ} (hx : 1<x) (hxy : x≤y) :
    0≤upper x-upper y ∧ upper x-upper y≤1 := by
  have hy : 1<y := hx.trans_le hxy
  exact ⟨sub_nonneg.mpr (upper_antitone_gt_one hx hy hxy),
    by linarith only [upper_le_one hx,f089_upper_nonneg hy]⟩

private theorem f089_lower_diff {x y : ℝ} (hx : 2≤x) (hxy : x≤y) :
    0≤lower y-lower x ∧ lower y-lower x≤1 := by
  have hy : 2≤y := hx.trans hxy
  exact ⟨sub_nonneg.mpr (lower_monotone hx hy hxy),
    by linarith only [lower_nonneg hx,lower_le_upper hy,upper_le_half hy]⟩

private theorem f089_upper_diff_tail {x y : ℝ} (hx : 3≤x) (hxy : x≤y) :
    upper x-upper y≤3/x^2 := by
  have hx2 : 2≤x := by linarith
  have hy2 : 2≤y := hx2.trans hxy
  calc
    upper x-upper y ≤ upper x-lower x := by
      linarith only [lower_monotone hx2 hy2 hxy,lower_le_upper hy2]
    _ = actualSieveGap x/(2*Real.exp Real.eulerMascheroniConstant) :=
      normalized_gap_eq_actualSieveGap_div x
    _ ≤ 3/x^2 := actualSieveGap_normalized_le_three_div_sq hx

private theorem f089_lower_diff_tail {x y : ℝ} (hx : 3≤x) (hxy : x≤y) :
    lower y-lower x≤3/x^2 := by
  have hx2 : 2≤x := by linarith
  have hy2 : 2≤y := hx2.trans hxy
  calc
    lower y-lower x ≤ upper x-lower x := by
      linarith only [lower_le_upper hy2,upper_antitone hx2 hy2 hxy]
    _ = actualSieveGap x/(2*Real.exp Real.eulerMascheroniConstant) :=
      normalized_gap_eq_actualSieveGap_div x
    _ ≤ 3/x^2 := actualSieveGap_normalized_le_three_div_sq hx

private theorem f089_scaled_difference_bound {d u a v : ℝ}
    (hd : 0<d) (hu : 0<u) (hda : d≤a) (hv : v≤1)
    (htail : 3≤a/u → v≤3/(a/u)^2) :
    4*v/u^2 ≤ 36/d^2 := by
  have ha : 0<a := hd.trans_le hda
  by_cases hs : 3*u≤d
  · have hx : 3≤a/u := (le_div_iff₀ hu).mpr (hs.trans hda)
    calc
      4*v/u^2 = (4/u^2)*v := by ring
      _ ≤ (4/u^2)*(3/(a/u)^2) :=
        mul_le_mul_of_nonneg_left (htail hx) (by positivity)
      _ = 12/a^2 := by field_simp [hu.ne',ha.ne']; ring
      _ ≤ 12/d^2 := div_le_div_of_nonneg_left (by norm_num)
        (sq_pos_of_pos hd) (by nlinarith only [hda,hd,ha])
      _ ≤ 36/d^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  · have hs' : d<3*u := lt_of_not_ge hs
    have hsq : d^2≤9*u^2 := by nlinarith only [hs',hd,hu]
    calc
      4*v/u^2 ≤ 4*1/u^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num))
          (sq_nonneg _)
      _ ≤ 36/d^2 := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hu) (sq_pos_of_pos hd)).mpr
        nlinarith only [hsq]

private theorem f089_plus_profile {k : ℕ} (cap : ℝ) (t : Fin (k+1) → ℝ)
    (hu : 0<t (Fin.last k)) :
    lowerGainPlusProfile cap t =
      4*upper ((cap-∑ i,t i)/t (Fin.last k))/t (Fin.last k) := by
  have hA := P1FourthNearOneKernel.normalization
  unfold lowerGainPlusProfile OriginalU2CoupledRecurrenceSourceOnly.upper
  field_simp [A_pos.ne',hu.ne']
  calc
    _ = (2 * Real.exp (-Real.eulerMascheroniConstant) * A) *
        MathlibNt.SieveTheory.suzukiContinuousUpperFactor
          ((cap-∑ i,t i)/t (Fin.last k)) := by ring
    _ = _ := by rw [hA]; ring

/-- The manuscript's normalized third-gain integrand on a retained history. -/
theorem lowerGainIdealThreeKernel_eq_of_history (S : CompactStart) {t : Fin 3 → ℝ}
    (ht : StrictAnti t ∧ t 0 + 3 * t 1 < (249 / 448 : ℝ)) (hz : 0 < t 2) :
    lowerGainIdealThreeKernel S t =
      4 / (t 0 * t 1) *
        ((upper (((249 / 448 : ℝ) - ∑ i, t i) / t 2) -
          upper ((lowerGainIdealThird S t - ∑ i, t i) / t 2)) / (t 2) ^ 2) := by
  unfold lowerGainIdealThreeKernel
  rw [if_pos ht, f089_plus_profile _ t hz, f089_plus_profile _ t hz, Fin.prod_univ_three]
  simp only [show Fin.last 2 = (2 : Fin 3) by decide]
  ring

private theorem f089_minus_profile {k : ℕ} (cap : ℝ) (t : Fin (k+1) → ℝ)
    (hu : 0<t (Fin.last k)) (hs : 2≤(cap-∑ i,t i)/t (Fin.last k)) :
    primeOwnCubeGatedProfile cap t =
      4*lower ((cap-∑ i,t i)/t (Fin.last k))/t (Fin.last k) := by
  rw [p1PrimeOwnCubeGatedProfile_eq_profile cap t hu,
    p1PrimeTupleMinusProfile_eq_lowerFactor cap t hu,
    ← lower_eq_actual hs]

private theorem f089_plus_weight_bound {k : ℕ} (t : Fin (k+1) → ℝ)
    {old new d : ℝ} (hu : 0<t (Fin.last k)) (hd : 0<d)
    (hcap : old≤new) (hgap : d≤old-∑ i,t i)
    (hlegal : (∑ i,t i)+t (Fin.last k)<old) :
    0≤(lowerGainPlusProfile old t-lowerGainPlusProfile new t)/t (Fin.last k) ∧
      (lowerGainPlusProfile old t-lowerGainPlusProfile new t)/t (Fin.last k)≤36/d^2 := by
  let u := t (Fin.last k)
  let a := old-∑ i,t i
  let b := new-∑ i,t i
  have ha : 1<a/u := (lt_div_iff₀ hu).mpr (by dsimp [a,u]; linarith only [hlegal])
  have hab : a/u≤b/u := div_le_div_of_nonneg_right (by dsimp [a,b]; linarith only [hcap]) hu.le
  have hv := f089_upper_diff ha hab
  have ht := f089_scaled_difference_bound hd hu hgap hv.2
    (fun hs => f089_upper_diff_tail hs hab)
  have heq :
      (lowerGainPlusProfile old t-lowerGainPlusProfile new t)/t (Fin.last k) =
        4*(upper (a/u)-upper (b/u))/u^2 := by
    rw [f089_plus_profile old t hu,f089_plus_profile new t hu]
    dsimp only [u,a,b]
    ring
  rw [heq]
  exact ⟨div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hv.1)
    (sq_nonneg u),ht⟩

private theorem f089_minus_weight_bound {k : ℕ} (t : Fin (k+1) → ℝ)
    {old new d : ℝ} (hu : 0<t (Fin.last k)) (hd : 0<d)
    (hcap : old≤new) (hgap : d≤old-∑ i,t i)
    (hlegal : (∑ i,t i)+2*t (Fin.last k)<old) :
    0≤(primeOwnCubeGatedProfile new t-primeOwnCubeGatedProfile old t)/t (Fin.last k) ∧
      (primeOwnCubeGatedProfile new t-primeOwnCubeGatedProfile old t)/t (Fin.last k)≤36/d^2 := by
  let u := t (Fin.last k)
  let a := old-∑ i,t i
  let b := new-∑ i,t i
  have ha : 2≤a/u := (le_div_iff₀ hu).mpr (by dsimp [a,u]; linarith only [hlegal])
  have hab : a/u≤b/u := div_le_div_of_nonneg_right (by dsimp [a,b]; linarith only [hcap]) hu.le
  have hv := f089_lower_diff ha hab
  have ht := f089_scaled_difference_bound hd hu hgap hv.2
    (fun hs => f089_lower_diff_tail hs hab)
  have heq :
      (primeOwnCubeGatedProfile new t-primeOwnCubeGatedProfile old t)/t (Fin.last k) =
        4*(lower (b/u)-lower (a/u))/u^2 := by
    rw [f089_minus_profile old t hu ha,f089_minus_profile new t hu (ha.trans hab)]
    dsimp only [u,a,b]
    ring
  rw [heq]
  exact ⟨div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hv.1)
    (sq_nonneg u),ht⟩

/- The ordered reciprocal-prefix majorant is integrable. It supplies
cutoff convergence; no sharp O(epsilon * log^(r-1)) rate is asserted. -/

private theorem f089_ordered_prefix_le_rpow {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht : ∀ i, 0 < t i) (hanti : Antitone t) :
    (∏ i : Fin k, 1 / t i.castSucc) ≤
      ∏ i : Fin (k + 1), t i ^ (-(k : ℝ) / ((k : ℝ) + 1)) := by
  have hleft : 0 < ∏ i : Fin k, 1 / t i.castSucc :=
    Finset.prod_pos (fun i _ => one_div_pos.mpr (ht i.castSucc))
  have hright : 0 < ∏ i : Fin (k + 1),
      t i ^ (-(k : ℝ) / ((k : ℝ) + 1)) :=
    Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (ht i) _)
  have hlogs : (k : ℝ) * Real.log (t (Fin.last k)) ≤
      ∑ i : Fin k, Real.log (t i.castSucc) := by
    calc
      _ = ∑ _i : Fin k, Real.log (t (Fin.last k)) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ =>
        Real.log_le_log (ht (Fin.last k)) (hanti (Fin.le_last i.castSucc)))
  apply (Real.log_le_log_iff hleft hright).mp
  rw [Real.log_prod (fun i _ => (one_div_pos.mpr (ht i.castSucc)).ne'),
    Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (ht i) _).ne')]
  simp_rw [one_div, Real.log_inv, Real.log_rpow (ht _)]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Fin.sum_univ_castSucc,
    div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
  nlinarith only [hlogs]

/-- The reciprocal prefix is integrable on the ordered positive cube.
The zero outside StrictAnti matches the three actual ideal gain kernels.
It does not replace their inherited caps, gates, or actual profile bounds. -/
private theorem f089_integrable_ordered_prefix {k : ℕ} {w : ℝ} (hw : 0 < w) :
    IntegrableOn
      (fun t : Fin (k + 1) → ℝ =>
        if StrictAnti t then ∏ i : Fin k, 1 / t i.castSucc else 0)
      (univ.pi (fun _ => Ioo (0 : ℝ) w)) := by
  have hp : -(1 : ℝ) < -(k : ℝ) / ((k : ℝ) + 1) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2
    linarith
  have hprod : IntegrableOn
      (fun t : Fin (k + 1) → ℝ =>
        ∏ i, t i ^ (-(k : ℝ) / ((k : ℝ) + 1)))
      (univ.pi (fun _ => Ioo (0 : ℝ) w)) := by
    unfold IntegrableOn
    rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun _ =>
      (intervalIntegral.integrableOn_Ioo_rpow_iff hw).2 hp)
  have horder : MeasurableSet {t : Fin (k + 1) → ℝ | StrictAnti t} := by
    have heq : {t : Fin (k + 1) → ℝ | StrictAnti t} =
        ⋂ i : Fin (k + 1), ⋂ j : Fin (k + 1), ⋂ (_h : i < j),
          {t : Fin (k + 1) → ℝ | t j < t i} := by
      ext t
      simp only [mem_ofPred_eq, mem_iInter, StrictAnti]
    rw [heq]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
      MeasurableSet.iInter (fun _ =>
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))))
  have hm0 : Measurable
      (fun t : Fin (k + 1) → ℝ => ∏ i : Fin k, 1 / t i.castSucc) := by
    fun_prop
  have hm : Measurable
      (fun t : Fin (k + 1) → ℝ =>
        if StrictAnti t then ∏ i : Fin k, 1 / t i.castSucc else 0) := by
    exact Measurable.ite horder hm0 measurable_const
  refine hprod.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem
    (MeasurableSet.univ_pi (fun _ : Fin (k + 1) => measurableSet_Ioo))] with t ht
  have hpos : ∀ i, 0 < t i := fun i => (ht i (mem_univ i)).1
  by_cases ho : StrictAnti t
  · rw [if_pos ho, Real.norm_eq_abs, abs_of_nonneg
      (Finset.prod_nonneg (fun i _ => (one_div_pos.mpr (hpos i.castSucc)).le))]
    exact f089_ordered_prefix_le_rpow t hpos ho.antitone
  · rw [if_neg ho, norm_zero]
    exact Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hpos i).le _)

/-- Direct half-open positive-cutoff exhaustion.  This is the same cube
used by lowerGainIdealThreeIntegral/FourIntegral/FiveIntegral; all history
data must first be rewritten to one epsilon-independent kernel by the
actual lowerGainPoint/cap definitions.  No compact/history/N limits are
interchanged in this lemma. -/
private theorem f089_tendsto_positive_cutoff {k : ℕ}
    (w : ℝ) (eps : ℕ → ℝ) (heps : ∀ n, 0 < eps n)
    (hanti : Antitone eps) (hzero : Tendsto eps atTop (𝓝 0))
    (f : (Fin k → ℝ) → ℝ)
    (hf : IntegrableOn f (univ.pi (fun _ => Ioo (0 : ℝ) w))) :
    Tendsto
      (fun n => ∫ t in logPrimeBox (fun _ => eps n) (fun _ => w), f t)
      atTop (𝓝 (∫ t in univ.pi (fun _ => Ioo (0 : ℝ) w), f t)) := by
  have hmono : Monotone
      (fun n => logPrimeBox (fun _ : Fin k => eps n) (fun _ => w)) := by
    intro m n hmn t ht
    apply mem_logPrimeBox.mpr
    intro i
    exact ⟨(hanti hmn).trans (mem_logPrimeBox.mp ht i).1,
      (mem_logPrimeBox.mp ht i).2⟩
  have hunion :
      (⋃ n, logPrimeBox (fun _ : Fin k => eps n) (fun _ => w)) =
        univ.pi (fun _ => Ioo (0 : ℝ) w) := by
    ext t
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      intro i _
      exact ⟨(heps n).trans_le (mem_logPrimeBox.mp hn i).1,
        (mem_logPrimeBox.mp hn i).2⟩
    · intro ht
      have hsmall : ∀ᶠ n in atTop, ∀ i : Fin k, eps n < t i :=
        eventually_all.2 (fun i =>
          hzero.eventually (gt_mem_nhds (ht i (mem_univ i)).1))
      obtain ⟨n, hn⟩ := hsmall.exists
      apply mem_iUnion.mpr
      refine ⟨n, mem_logPrimeBox.mpr (fun i => ?_)⟩
      exact ⟨(hn i).le, (ht i (mem_univ i)).2⟩
  have hfi : IntegrableOn f
      (⋃ n, logPrimeBox (fun _ : Fin k => eps n) (fun _ => w)) := by
    rw [hunion]
    exact hf
  simpa only [hunion] using tendsto_setIntegral_of_monotone
    (fun n => measurableSet_logPrimeBox (fun _ : Fin k => eps n) (fun _ => w))
    hmono hfi

/- Measurability of the actual complete original history.
The same thirdMasks, full successor masks, and inherited caps are retained. -/

open P2OriginalLowerSelectedCapConstructor (Code strictSquareGates)
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)

private theorem full_measurable_const_prop {X : Type*} [MeasurableSpace X]
    (p : Prop) : MeasurableSet {_x : X | p} := by
  by_cases hp : p <;> simp [hp]

private theorem full_continuous_point {r : ℕ} (S : CompactStart) :
    Continuous (lowerGainPoint (r := r) S) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val < r
  · simpa only [lowerGainPoint, dif_pos hi] using
      (continuous_apply (⟨i.val, hi⟩ : Fin r))
  · simpa only [lowerGainPoint, dif_neg hi] using
      (continuous_const : Continuous (fun _ : Fin r → ℝ => (startCutoff S.start : ℝ)))

private theorem full_continuous_prefix {r q : ℕ} (h : r ≤ q) :
    Continuous (fun t : Fin q → ℝ => historicalPrefixProject h t) := by
  apply continuous_pi
  intro i
  exact continuous_apply (⟨i.val, i.isLt.trans_le h⟩ : Fin q)

private theorem full_measurable_tent (k : ℕ) :
    Measurable (lowerSourceTentAt k) := by
  unfold lowerSourceTentAt
  fun_prop

private theorem full_measurable_square_word
    (is : List (Fin 5)) (V B : (Fin 5 → ℝ) → ℝ)
    (hV : Measurable V) (hB : Measurable B) :
    MeasurableSet {x | strictSquareGates (V x) (B x) (is.map x)} := by
  induction is generalizing B with
  | nil => simp [strictSquareGates]
  | cons i is ih =>
    change MeasurableSet
      ({x | B x + 2*x i < V x} ∩
        {x | strictSquareGates (V x) (B x + x i) (is.map x)})
    exact (measurableSet_lt (hB.add ((measurable_pi_apply i).const_mul 2)) hV).inter
      (ih _ (hB.add (measurable_pi_apply i)))

private theorem full_measurable_selected_sum (is : List (Fin 5 × Bool)) :
    Measurable (fun x : Fin 5 → ℝ =>
      (selectedWord (is.map (fun a => (⟨x a.1, a.2⟩ : Slot)))).sum) := by
  induction is with
  | nil => simpa only [List.map_nil, selectedWord, List.sum_nil] using
      (measurable_const : Measurable (fun _ : Fin 5 → ℝ => (0 : ℝ)))
  | cons a is ih =>
    rcases a with ⟨i, b⟩
    cases b
    · simpa only [List.map_cons, selectedWord, Bool.false_eq_true, if_false] using ih
    · simp only [List.map_cons, selectedWord, if_true, List.sum_cons]
      convert (measurable_pi_apply i).add ih using 1
      funext x
      rfl

private theorem full_measurable_remaining_gates
    (is : List (Fin 5 × Bool)) (V B : (Fin 5 → ℝ) → ℝ)
    (hV : Measurable V) (hB : Measurable B) :
    MeasurableSet {x | strictSquareGates (V x) (B x)
      (remainingWord (is.map (fun a => (⟨x a.1, a.2⟩ : Slot))))} := by
  induction is generalizing B with
  | nil => simp [remainingWord, strictSquareGates]
  | cons a is ih =>
    rcases a with ⟨i, b⟩
    cases b
    · change MeasurableSet
        ({x | B x + 2*x i < V x} ∩
          {x | strictSquareGates (V x) (B x + x i)
            (remainingWord (is.map (fun a => (⟨x a.1, a.2⟩ : Slot))))})
      exact (measurableSet_lt (hB.add ((measurable_pi_apply i).const_mul 2)) hV).inter
        (ih _ (hB.add (measurable_pi_apply i)))
    · exact ih B hB

private theorem full_measurable_support (rank : Fin 6) (I : Finset (Fin 5))
    (V : (Fin 5 → ℝ) → ℝ) (hV : Measurable V) :
    MeasurableSet {x | lowerGainIdealSupport rank x I (V x)} := by
  let is : List (Fin 5) := match rank.val with
    | 3 => [0,1,2]
    | 4 => [0,1,2,3]
    | 5 => [0,1,2,3,4]
    | _ => []
  let own : List (Fin 5 × Bool) := is.map (fun i => (i, decide (i ∈ I)))
  let B : (Fin 5 → ℝ) → ℝ := fun x =>
    (selectedWord (own.map (fun a => (⟨x a.1, a.2⟩ : Slot)))).sum
  have hB : Measurable B := full_measurable_selected_sum own
  have hfull := full_measurable_square_word is V (fun _ => 0) hV measurable_const
  have hown := full_measurable_remaining_gates own V B hV hB
  have hset : {x | lowerGainIdealSupport rank x I (V x)} =
      {x | strictSquareGates (V x) 0 (is.map x)} ∩
        ({x | strictSquareGates (V x) 0 (is.map x)} ∩
          {x | strictSquareGates (V x) (B x)
            (remainingWord (own.map (fun a => (⟨x a.1, a.2⟩ : Slot))))}) := by
    ext x
    fin_cases rank <;>
      simp [lowerGainIdealSupport, lowerSourcePointSupport,
        lowerSourcePointSlots, lowerSourcePointSlot, is, own, B,
        selectedWord, remainingWord]
  rw [hset]
  exact hfull.inter (hfull.inter hown)

private theorem full_measurable_mask (rank : Fin 6) (k : ℕ) :
    MeasurableSet {x : Fin 5 → ℝ | k ∈ lowerGainIdealMasks rank x} := by
  simp only [lowerGainIdealMasks, Finset.mem_filter]
  exact (full_measurable_const_prop (k ∈ Finset.range 32)).inter
    ((full_measurable_const_prop
      ((rank=4 ∧ (3:Fin 5)∈lowerSourceMask k ∧
          ∀ i∈lowerSourceMask k, i.val<4) ∨
        (rank=5 ∧ (4:Fin 5)∈lowerSourceMask k))).inter
      (full_measurable_support rank (lowerSourceMask k)
        (lowerSourceTentAt k) (full_measurable_tent k)))

private theorem full_measurable_actual_step {r : ℕ}
    (rank : Fin 6) (x : (Fin r → ℝ) → (Fin 5 → ℝ))
    (parent : (Fin r → ℝ) → ℝ) (hx : Measurable x) (hp : Measurable parent) :
    Measurable (fun t =>
      (insert (parent t)
        ((lowerGainIdealMasks rank (x t)).image (fun k => lowerSourceTentAt k (x t)))).sup'
          (Finset.insert_nonempty _ _) id) := by
  apply measurable_of_Ioi
  intro a
  have hset :
      (fun t => (insert (parent t)
          ((lowerGainIdealMasks rank (x t)).image (fun k => lowerSourceTentAt k (x t)))).sup'
            (Finset.insert_nonempty _ _) id) ⁻¹' Ioi a =
        {t | a < parent t} ∪
          ⋃ k : ℕ, ({t | k ∈ lowerGainIdealMasks rank (x t)} ∩
            {t | a < lowerSourceTentAt k (x t)}) := by
    ext t
    simp only [mem_preimage, mem_Ioi, mem_union, mem_iUnion, mem_inter_iff,
      mem_ofPred_eq]
    rw [Finset.lt_sup'_iff]
    simp only [id_eq, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, hav⟩
      rcases hv with rfl | ⟨k, hk, rfl⟩
      · exact Or.inl hav
      · exact Or.inr ⟨k, hk, hav⟩
    · rintro (hp' | ⟨k, hk, hka⟩)
      · exact ⟨parent t, Or.inl rfl, hp'⟩
      · exact ⟨lowerSourceTentAt k (x t), Or.inr ⟨k, hk, rfl⟩, hka⟩
  rw [hset]
  exact (measurableSet_lt measurable_const hp).union
    (MeasurableSet.iUnion (fun k =>
      ((full_measurable_mask rank k).preimage hx).inter
        (measurableSet_lt measurable_const ((full_measurable_tent k).comp hx))))

theorem continuous_lowerGainIdealThird (S : CompactStart) :
    Continuous (lowerGainIdealThird S) := by
  have hp := full_continuous_point (r := 3) S
  have hc (i : Fin 5) : Continuous (fun t : Fin 3 → ℝ => lowerGainPoint S t i) :=
    (continuous_apply i).comp hp
  have ht (I : Finset (Fin 5)) : Continuous (fun t : Fin 3 → ℝ =>
      tentUpper (∑ i ∈ I, lowerGainPoint S t i) (∑ i ∈ I, lowerGainPoint S t i)) := by
    unfold tentUpper
    fun_prop
  have hne : thirdMasks.Nonempty := ⟨∅, by simp [thirdMasks]⟩
  have hs := Continuous.finset_sup'_apply hne (fun I _ => ht I)
  unfold lowerGainIdealThird thirdBoxUpper
  exact continuous_const.max
    ((continuous_const.sub (((hc 2).const_mul 3).div_const 8)).max hs)

private theorem full_measurable_idealThird (S : CompactStart) :
    Measurable (lowerGainIdealThird S) := (continuous_lowerGainIdealThird S).measurable

private theorem full_measurable_idealFourth (S : CompactStart) :
    Measurable (lowerGainIdealFourth S) := by
  exact full_measurable_actual_step 4 (lowerGainPoint S)
    (fun t => lowerGainIdealThird S (historicalPrefixProject (by decide : 3≤4) t))
    (full_continuous_point S).measurable
    ((full_measurable_idealThird S).comp (full_continuous_prefix (by decide : 3≤4)).measurable)

private theorem full_measurable_idealFifth (S : CompactStart) :
    Measurable (lowerGainIdealFifth S) := by
  exact full_measurable_actual_step 5 (lowerGainPoint S)
    (fun t => lowerGainIdealFourth S (historicalPrefixProject (by decide : 4≤5) t))
    (full_continuous_point S).measurable
    ((full_measurable_idealFourth S).comp (full_continuous_prefix (by decide : 4≤5)).measurable)

private theorem full_measurable_strictAnti (r : ℕ) :
    MeasurableSet {t : Fin r → ℝ | StrictAnti t} := by
  have hset : {t : Fin r → ℝ | StrictAnti t} =
      ⋂ i : Fin r, ⋂ j : Fin r, {t : Fin r → ℝ | i < j → t j < t i} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter, StrictAnti]
  rw [hset]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i < j
  · simpa only [hij, true_implies] using
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · simpa only [hij, false_implies, ofPred_true] using MeasurableSet.univ

private theorem full_measurable_plusExtended {k : ℕ}
    (cap : (Fin (k+1) → ℝ) → ℝ) (hcap : Measurable cap) :
    Measurable (fun t => lowerGainPlusExtended (cap t) t) := by
  have hsum : Measurable (fun t : Fin (k+1) → ℝ => ∑ i,t i) := by fun_prop
  have hcoord : Measurable (fun t : Fin (k+1) → ℝ => t (Fin.last k)) :=
    measurable_pi_apply _
  have hF : Continuous (fun s : ℝ =>
      P1FourthNearOneKernel.closedUpper (max 1 s)) :=
    P1FourthNearOneKernel.continuousOn_closedUpper.comp_continuous
      (continuous_const.max continuous_id)
      (fun s => show 1 ≤ max 1 s from le_max_left _ _)
  unfold lowerGainPlusExtended
  exact (measurable_const.div hcoord).mul
    (hF.measurable.comp ((hcap.sub hsum).div hcoord))

private theorem full_measurable_lower_surrogate {k : ℕ}
    (cap : (Fin (k+1) → ℝ) → ℝ) (hcap : Measurable cap) :
    Measurable (fun t => 4 * actualExtendedThirdLowerFactor
      ((cap t-∑ i,t i)/t (Fin.last k))/t (Fin.last k)) := by
  have hsum : Measurable (fun t : Fin (k+1) → ℝ => ∑ i,t i) := by fun_prop
  have hcoord : Measurable (fun t : Fin (k+1) → ℝ => t (Fin.last k)) :=
    measurable_pi_apply _
  exact ((continuous_actualExtendedThirdLowerFactor.measurable.comp
    ((hcap.sub hsum).div hcoord)).const_mul 4).div hcoord

private theorem full_measurable_weight (r : ℕ) :
    Measurable (fun t : Fin r → ℝ => ∏ i,1/t i) := by
  fun_prop

private theorem full_measurable_positiveBox (S : CompactStart) (r : ℕ) :
    MeasurableSet (lowerGainPositiveBox S r) :=
  MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)

private theorem full_aestronglyMeasurable_three (S : CompactStart) :
    AEStronglyMeasurable (lowerGainIdealThreeKernel S)
      (volume.restrict (lowerGainPositiveBox S 3)) := by
  let F : (Fin 3 → ℝ) → ℝ := fun t =>
    (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) then
      lowerGainPlusExtended (249/448) t -
        lowerGainPlusExtended (lowerGainIdealThird S t) t else 0) * ∏ i,1/t i
  have hg : MeasurableSet {t : Fin 3 → ℝ |
      StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ)} :=
    (full_measurable_strictAnti 3).inter
      (measurableSet_lt
        ((measurable_pi_apply 0).add ((measurable_pi_apply 1).const_mul 3))
        measurable_const)
  have hF : Measurable F :=
    (Measurable.ite hg
      ((full_measurable_plusExtended _ measurable_const).sub
        (full_measurable_plusExtended _ (full_measurable_idealThird S)))
      measurable_const).mul (full_measurable_weight 3)
  apply hF.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (full_measurable_positiveBox S 3)] with t ht
  dsimp only [F, lowerGainIdealThreeKernel]
  by_cases hg : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ)
  · rw [if_pos hg, if_pos hg]
    have hu : 0<t (Fin.last 2) := (ht _ (mem_univ _)).1
    have ho : (∑ i,t i)+t (Fin.last 2)<(249/448:ℝ) := by
      change (∑ i : Fin 3,t i)+t 2<(249/448:ℝ)
      rw [Fin.sum_univ_three]
      have h21 := hg.1 (by decide : (1:Fin 3)<2)
      linarith only [hg.2,h21]
    have hC : (249/448:ℝ)≤lowerGainIdealThird S t := by
      exact le_max_left _ _
    rw [lowerGainPlusExtended_eq_profile _ t hu ho,
      lowerGainPlusExtended_eq_profile _ t hu (ho.trans_le hC)]
  · simp only [if_neg hg]

private theorem full_aestronglyMeasurable_four (S : CompactStart) :
    AEStronglyMeasurable (lowerGainIdealFourKernel S)
      (volume.restrict (lowerGainPositiveBox S 4)) := by
  let C3 : (Fin 4 → ℝ) → ℝ := fun t => lowerGainIdealThird S
    (historicalPrefixProject (by decide : 3≤4) t)
  have hC3 : Measurable C3 :=
    (full_measurable_idealThird S).comp
      (full_continuous_prefix (by decide : 3≤4)).measurable
  let L : ℝ → (Fin 4 → ℝ) → ℝ := fun cap t =>
    4 * actualExtendedThirdLowerFactor ((cap-∑ i,t i)/t (Fin.last 3))/t (Fin.last 3)
  let F : (Fin 4 → ℝ) → ℝ := fun t =>
    (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<C3 t then
      L (lowerGainIdealFourth S t) t - L (C3 t) t else 0) * ∏ i,1/t i
  have hg : MeasurableSet {t : Fin 4 → ℝ |
      StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<C3 t} :=
    (full_measurable_strictAnti 4).inter
      ((measurableSet_lt
        ((measurable_pi_apply 0).add ((measurable_pi_apply 1).const_mul 3))
        measurable_const).inter
        (measurableSet_lt
          ((((measurable_pi_apply 0).add (measurable_pi_apply 1)).add
            (measurable_pi_apply 2)).add ((measurable_pi_apply 3).const_mul 3)) hC3))
  have hF : Measurable F :=
    (Measurable.ite hg
      ((full_measurable_lower_surrogate _ (full_measurable_idealFourth S)).sub
        (full_measurable_lower_surrogate _ hC3))
      measurable_const).mul (full_measurable_weight 4)
  apply hF.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (full_measurable_positiveBox S 4)] with t ht
  dsimp only [F, lowerGainIdealFourKernel, C3]
  by_cases hg : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
        (historicalPrefixProject (by decide : 3≤4) t)
  · rw [if_pos hg, if_pos hg]
    have hu : 0<t (Fin.last 3) := (ht _ (mem_univ _)).1
    rw [p1PrimeOwnCubeGatedProfile_eq_profile _ t hu,
      p1PrimeOwnCubeGatedProfile_eq_profile _ t hu,
      p1PrimeTupleMinusProfile_eq_lowerFactor _ t hu,
      p1PrimeTupleMinusProfile_eq_lowerFactor _ t hu]
  · simp only [if_neg hg]

private theorem full_aestronglyMeasurable_five (S : CompactStart) :
    AEStronglyMeasurable (lowerGainIdealFiveKernel S)
      (volume.restrict (lowerGainPositiveBox S 5)) := by
  let C3 : (Fin 5 → ℝ) → ℝ := fun t => lowerGainIdealThird S
    (historicalPrefixProject (by decide : 3≤4)
      (historicalPrefixProject (by decide : 4≤5) t))
  let C4 : (Fin 5 → ℝ) → ℝ := fun t => lowerGainIdealFourth S
    (historicalPrefixProject (by decide : 4≤5) t)
  have hC3 : Measurable C3 :=
    ((full_measurable_idealThird S).comp
      (full_continuous_prefix (by decide : 3≤4)).measurable).comp
      (full_continuous_prefix (by decide : 4≤5)).measurable
  have hC4 : Measurable C4 :=
    (full_measurable_idealFourth S).comp
      (full_continuous_prefix (by decide : 4≤5)).measurable
  let F : (Fin 5 → ℝ) → ℝ := fun t =>
    (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<C3 t then
      lowerGainPlusExtended (C4 t) t -
        lowerGainPlusExtended (lowerGainIdealFifth S t) t else 0) * ∏ i,1/t i
  have hg : MeasurableSet {t : Fin 5 → ℝ |
      StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<C3 t} :=
    (full_measurable_strictAnti 5).inter
      ((measurableSet_lt
        ((measurable_pi_apply 0).add ((measurable_pi_apply 1).const_mul 3))
        measurable_const).inter
        (measurableSet_lt
          ((((measurable_pi_apply 0).add (measurable_pi_apply 1)).add
            (measurable_pi_apply 2)).add ((measurable_pi_apply 3).const_mul 3)) hC3))
  have hF : Measurable F :=
    (Measurable.ite hg
      ((full_measurable_plusExtended _ hC4).sub
        (full_measurable_plusExtended _ (full_measurable_idealFifth S)))
      measurable_const).mul (full_measurable_weight 5)
  apply hF.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (full_measurable_positiveBox S 5)] with t ht
  have heq : (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3 t then
      lowerGainPlusExtended (C4 t) t -
        lowerGainPlusExtended (lowerGainIdealFifth S t) t else 0) =
    (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3 t then
      lowerGainPlusProfile (C4 t) t -
        lowerGainPlusProfile (lowerGainIdealFifth S t) t else 0) := by
    by_cases hg : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
        t 0+t 1+t 2+3*t 3<C3 t
    · rw [if_pos hg, if_pos hg]
      have hu : 0<t (Fin.last 4) := (ht _ (mem_univ _)).1
      have h34 : C3 t≤C4 t := by
        exact Finset.le_sup' id (Finset.mem_insert_self _ _)
      have h45 : C4 t≤lowerGainIdealFifth S t := by
        exact Finset.le_sup' id (Finset.mem_insert_self _ _)
      have ho : (∑ i,t i)+t (Fin.last 4)<C4 t := by
        have hsum : (∑ i : Fin 5,t i) = t 0+t 1+t 2+t 3+t 4 := by
          simp [Fin.sum_univ_succ]
          ring
        rw [hsum]
        have h43 := hg.1 (by decide : (3:Fin 5)<4)
        change t 0+t 1+t 2+t 3+t 4+t 4<C4 t
        linarith only [hg.2.2,h43,h34]
      rw [lowerGainPlusExtended_eq_profile _ t hu ho,
        lowerGainPlusExtended_eq_profile _ t hu (ho.trans_le h45)]
    · simp only [if_neg hg]
  exact congrArg (fun x : ℝ => x * ∏ i,1/t i) heq

/- The gap is the manuscript (nu - 3 h_s)/3, not a modified cap. -/
private def f089FullGap : ℝ := 1863/56000

private theorem f089FullGap_pos : 0<f089FullGap := by
  norm_num [f089FullGap]

private theorem f089_start_le (S : CompactStart) :
    (startCutoff S.start:ℝ)≤19/125 := by
  cases S.start <;> norm_num [startCutoff]

private theorem f089_start_pos (S : CompactStart) :
    (0:ℝ)<startCutoff S.start := by
  cases S.start <;> norm_num [startCutoff]

private theorem f089_weight_product {k : ℕ} (t : Fin (k+1) → ℝ) (v : ℝ) :
    v*(∏ i,1/t i) = (v/t (Fin.last k))*(∏ i : Fin k,1/t i.castSucc) := by
  rw [Fin.prod_univ_castSucc]
  ring

private theorem f089_three_bound (S : CompactStart) (t : Fin 3 → ℝ)
    (ht : t∈lowerGainPositiveBox S 3) :
    0≤lowerGainIdealThreeKernel S t ∧
      lowerGainIdealThreeKernel S t≤(36/f089FullGap^2)*
        (if StrictAnti t then ∏ i : Fin 2,1/t i.castSucc else 0) := by
  have hp (i : Fin 3) : 0<t i := (ht i (mem_univ i)).1
  have hh (i : Fin 3) : t i<19/125 :=
    (ht i (mem_univ i)).2.trans_le (f089_start_le S)
  unfold lowerGainIdealThreeKernel
  by_cases hg : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ)
  · rw [if_pos hg,if_pos hg.1,f089_weight_product]
    have hcap : (249/448:ℝ)≤lowerGainIdealThird S t := le_max_left _ _
    have hgap : f089FullGap≤(249/448:ℝ)-∑ i,t i := by
      rw [Fin.sum_univ_three]
      dsimp [f089FullGap]
      linarith only [hh 0,hh 1,hh 2]
    have hlegal : (∑ i,t i)+t (Fin.last 2)<(249/448:ℝ) := by
      rw [Fin.sum_univ_three]
      change t 0+t 1+t 2+t 2<(249/448:ℝ)
      have h21 := hg.1 (by decide : (1:Fin 3)<2)
      linarith only [hg.2,h21]
    have hb := f089_plus_weight_bound t (hp (Fin.last 2)) f089FullGap_pos
      hcap hgap hlegal
    have hprod : 0≤∏ i : Fin 2,1/t i.castSucc :=
      Finset.prod_nonneg (fun i _ => (one_div_pos.mpr (hp i.castSucc)).le)
    exact ⟨mul_nonneg hb.1 hprod,mul_le_mul_of_nonneg_right hb.2 hprod⟩
  · rw [if_neg hg,zero_mul]
    constructor
    · exact le_rfl
    · by_cases ho : StrictAnti t
      · rw [if_pos ho]
        exact mul_nonneg (by positivity)
          (Finset.prod_nonneg (fun i _ => (one_div_pos.mpr (hp i.castSucc)).le))
      · rw [if_neg ho,mul_zero]

private theorem f089_four_bound (S : CompactStart) (t : Fin 4 → ℝ)
    (ht : t∈lowerGainPositiveBox S 4) :
    0≤lowerGainIdealFourKernel S t ∧
      lowerGainIdealFourKernel S t≤(36/f089FullGap^2)*
        (if StrictAnti t then ∏ i : Fin 3,1/t i.castSucc else 0) := by
  have hp (i : Fin 4) : 0<t i := (ht i (mem_univ i)).1
  have hh (i : Fin 4) : t i<19/125 :=
    (ht i (mem_univ i)).2.trans_le (f089_start_le S)
  let C3 := lowerGainIdealThird S (historicalPrefixProject (by decide : 3≤4) t)
  have hbase : (249/448:ℝ)≤C3 := le_max_left _ _
  have hcap : C3≤lowerGainIdealFourth S t :=
    Finset.le_sup' id (Finset.mem_insert_self _ _)
  have hsum : (∑ i : Fin 4,t i)=t 0+t 1+t 2+t 3 := by
    simp [Fin.sum_univ_succ]
    ring
  change 0≤(if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3 then
      primeOwnCubeGatedProfile (lowerGainIdealFourth S t) t-
        primeOwnCubeGatedProfile C3 t else 0)*(∏ i,1/t i) ∧ _
  unfold lowerGainIdealFourKernel
  change _ ∧ (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3 then
      primeOwnCubeGatedProfile (lowerGainIdealFourth S t) t-
        primeOwnCubeGatedProfile C3 t else 0)*(∏ i,1/t i)≤_
  by_cases hg : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3
  · rw [if_pos hg,if_pos hg.1,f089_weight_product]
    have hgap : f089FullGap≤C3-∑ i,t i := by
      rw [hsum]
      dsimp [f089FullGap]
      linarith only [hh 0,hh 1,hh 2,hbase,hg.2.2]
    have hlegal : (∑ i,t i)+2*t (Fin.last 3)<C3 := by
      rw [hsum]
      change t 0+t 1+t 2+t 3+2*t 3<C3
      linarith only [hg.2.2]
    have hb := f089_minus_weight_bound t (hp (Fin.last 3)) f089FullGap_pos
      hcap hgap hlegal
    have hprod : 0≤∏ i : Fin 3,1/t i.castSucc :=
      Finset.prod_nonneg (fun i _ => (one_div_pos.mpr (hp i.castSucc)).le)
    exact ⟨mul_nonneg hb.1 hprod,mul_le_mul_of_nonneg_right hb.2 hprod⟩
  · rw [if_neg hg,zero_mul]
    constructor
    · exact le_rfl
    · by_cases ho : StrictAnti t
      · rw [if_pos ho]
        exact mul_nonneg (by positivity)
          (Finset.prod_nonneg (fun i _ => (one_div_pos.mpr (hp i.castSucc)).le))
      · rw [if_neg ho,mul_zero]

private theorem f089_five_bound (S : CompactStart) (t : Fin 5 → ℝ)
    (ht : t∈lowerGainPositiveBox S 5) :
    0≤lowerGainIdealFiveKernel S t ∧
      lowerGainIdealFiveKernel S t≤(36/f089FullGap^2)*
        (if StrictAnti t then ∏ i : Fin 4,1/t i.castSucc else 0) := by
  have hp (i : Fin 5) : 0<t i := (ht i (mem_univ i)).1
  have hh (i : Fin 5) : t i<19/125 :=
    (ht i (mem_univ i)).2.trans_le (f089_start_le S)
  let C3 := lowerGainIdealThird S (historicalPrefixProject (by decide : 3≤4)
    (historicalPrefixProject (by decide : 4≤5) t))
  let C4 := lowerGainIdealFourth S (historicalPrefixProject (by decide : 4≤5) t)
  have hbase : (249/448:ℝ)≤C3 := le_max_left _ _
  have h34 : C3≤C4 := Finset.le_sup' id (Finset.mem_insert_self _ _)
  have hcap : C4≤lowerGainIdealFifth S t :=
    Finset.le_sup' id (Finset.mem_insert_self _ _)
  have hsum : (∑ i : Fin 5,t i)=t 0+t 1+t 2+t 3+t 4 := by
    simp [Fin.sum_univ_succ]
    ring
  change 0≤(if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3 then lowerGainPlusProfile C4 t-
        lowerGainPlusProfile (lowerGainIdealFifth S t) t else 0)*(∏ i,1/t i) ∧ _
  unfold lowerGainIdealFiveKernel
  change _ ∧ (if StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3 then lowerGainPlusProfile C4 t-
        lowerGainPlusProfile (lowerGainIdealFifth S t) t else 0)*(∏ i,1/t i)≤_
  by_cases hg : StrictAnti t ∧ t 0+3*t 1<(249/448:ℝ) ∧
      t 0+t 1+t 2+3*t 3<C3
  · rw [if_pos hg,if_pos hg.1,f089_weight_product]
    have h43 := hg.1 (by decide : (3:Fin 5)<4)
    have hgap : f089FullGap≤C4-∑ i,t i := by
      rw [hsum]
      dsimp [f089FullGap]
      linarith only [hh 0,hh 1,hh 2,hbase,hg.2.2,h34,h43]
    have hlegal : (∑ i,t i)+t (Fin.last 4)<C4 := by
      rw [hsum]
      change t 0+t 1+t 2+t 3+t 4+t 4<C4
      linarith only [hg.2.2,h34,h43]
    have hb := f089_plus_weight_bound t (hp (Fin.last 4)) f089FullGap_pos
      hcap hgap hlegal
    have hprod : 0≤∏ i : Fin 4,1/t i.castSucc :=
      Finset.prod_nonneg (fun i _ => (one_div_pos.mpr (hp i.castSucc)).le)
    exact ⟨mul_nonneg hb.1 hprod,mul_le_mul_of_nonneg_right hb.2 hprod⟩
  · rw [if_neg hg,zero_mul]
    constructor
    · exact le_rfl
    · by_cases ho : StrictAnti t
      · rw [if_pos ho]
        exact mul_nonneg (by positivity)
          (Finset.prod_nonneg (fun i _ => (one_div_pos.mpr (hp i.castSucc)).le))
      · rw [if_neg ho,mul_zero]

/-- Absolute integrability of the original third gain, including t_3 down to zero. -/
theorem integrableOn_lowerGainIdealThreeKernel (S : CompactStart) :
    IntegrableOn (lowerGainIdealThreeKernel S) (lowerGainPositiveBox S 3) := by
  have hb := (f089_integrable_ordered_prefix (k := 2) (f089_start_pos S)).const_mul
    (36/f089FullGap^2)
  refine hb.mono' (full_aestronglyMeasurable_three S) ?_
  filter_upwards [ae_restrict_mem (full_measurable_positiveBox S 3)] with t ht
  have h := f089_three_bound S t ht
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

/-- The fourth gain keeps the third cap and its actual historical gate. -/
theorem integrableOn_lowerGainIdealFourKernel (S : CompactStart) :
    IntegrableOn (lowerGainIdealFourKernel S) (lowerGainPositiveBox S 4) := by
  have hb := (f089_integrable_ordered_prefix (k := 3) (f089_start_pos S)).const_mul
    (36/f089FullGap^2)
  refine hb.mono' (full_aestronglyMeasurable_four S) ?_
  filter_upwards [ae_restrict_mem (full_measurable_positiveBox S 4)] with t ht
  have h := f089_four_bound S t ht
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

/-- The fifth gain keeps the full inherited fourth cap. -/
theorem integrableOn_lowerGainIdealFiveKernel (S : CompactStart) :
    IntegrableOn (lowerGainIdealFiveKernel S) (lowerGainPositiveBox S 5) := by
  have hb := (f089_integrable_ordered_prefix (k := 4) (f089_start_pos S)).const_mul
    (36/f089FullGap^2)
  refine hb.mono' (full_aestronglyMeasurable_five S) ?_
  filter_upwards [ae_restrict_mem (full_measurable_positiveBox S 5)] with t ht
  have h := f089_five_bound S t ht
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

/-- Public nonnegativity for the actual full-history third gain.  This
exposes the already proved same-cap kernel bound for the S1 consumer. -/
theorem lowerGainIdealThreeKernel_nonneg (S : CompactStart) {t : Fin 3 → ℝ}
    (ht : t ∈ lowerGainPositiveBox S 3) : 0 ≤ lowerGainIdealThreeKernel S t :=
  (f089_three_bound S t ht).1

theorem lowerGainFullThreeIntegral_nonneg (S : CompactStart) :
    0 ≤ lowerGainFullThreeIntegral S := by
  exact setIntegral_nonneg (full_measurable_positiveBox S 3)
    (fun _ ht => lowerGainIdealThreeKernel_nonneg S ht)

/-- The actual fourth gain can be left uncredited without changing its
inherited third cap or replacing its historical support. -/
theorem lowerGainFullFourIntegral_nonneg (S : CompactStart) :
    0 ≤ lowerGainFullFourIntegral S := by
  exact setIntegral_nonneg (full_measurable_positiveBox S 4)
    (fun t ht => (f089_four_bound S t ht).1)

/-- The actual fifth gain has the same nonnegative-credit interpretation. -/
theorem lowerGainFullFiveIntegral_nonneg (S : CompactStart) :
    0 ≤ lowerGainFullFiveIntegral S := by
  exact setIntegral_nonneg (full_measurable_positiveBox S 5)
    (fun t ht => (f089_five_bound S t ht).1)

/-- Both original starts use exactly the same positive rational cutoff.
Only the cutoff changes; the start label and its full ideal history remain
the original ones. -/
def lowerGainCutoffStart (s : LowerStart) (n : ℕ) : CompactStart where
  start := s
  epsilon := 1 / (100 * ((n : ℚ) + 1))
  epsilon_pos := by positivity
  epsilon_lt_start := by
    have hsmall : (1 : ℚ) / (100 * ((n : ℚ) + 1)) ≤ 1 / 100 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      nlinarith
    exact hsmall.trans_lt (by cases s <;> norm_num [startCutoff])

theorem lowerGainCutoffStart_epsilon_real (s : LowerStart) (n : ℕ) :
    ((lowerGainCutoffStart s n).epsilon : ℝ) =
      1 / (100 * ((n : ℝ) + 1)) := by
  dsimp [lowerGainCutoffStart]
  push_cast
  rfl

theorem lowerGainCutoffStart_epsilon_pos (s : LowerStart) (n : ℕ) :
    (0 : ℝ) < (lowerGainCutoffStart s n).epsilon := by
  exact_mod_cast (lowerGainCutoffStart s n).epsilon_pos

theorem antitone_lowerGainCutoffStart_epsilon (s : LowerStart) :
    Antitone (fun n => ((lowerGainCutoffStart s n).epsilon : ℝ)) := by
  intro m n hmn
  change ((lowerGainCutoffStart s n).epsilon : ℝ) ≤
    ((lowerGainCutoffStart s m).epsilon : ℝ)
  rw [lowerGainCutoffStart_epsilon_real s n,
    lowerGainCutoffStart_epsilon_real s m]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  nlinarith

theorem tendsto_lowerGainCutoffStart_epsilon (s : LowerStart) :
    Tendsto (fun n => ((lowerGainCutoffStart s n).epsilon : ℝ))
      atTop (𝓝 0) := by
  have h :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 100)
  simp only [mul_zero] at h
  convert h using 1
  funext n
  rw [lowerGainCutoffStart_epsilon_real s n]
  field_simp


/- Only the truncation changes: all three ideal caps depend on the start,
not on the auxiliary positive cutoff carried by CompactStart. -/
private theorem f089_point_same_start {r : ℕ} {S T : CompactStart}
    (h : S.start=T.start) : lowerGainPoint (r := r) S=lowerGainPoint T := by
  funext t i
  simp only [lowerGainPoint,h]

private theorem f089_third_same_start {S T : CompactStart}
    (h : S.start=T.start) : lowerGainIdealThird S=lowerGainIdealThird T := by
  funext t
  unfold lowerGainIdealThird
  rw [f089_point_same_start h]

private theorem f089_fourth_same_start {S T : CompactStart}
    (h : S.start=T.start) : lowerGainIdealFourth S=lowerGainIdealFourth T := by
  funext t
  unfold lowerGainIdealFourth
  rw [f089_point_same_start h,f089_third_same_start h]

private theorem f089_fifth_same_start {S T : CompactStart}
    (h : S.start=T.start) : lowerGainIdealFifth S=lowerGainIdealFifth T := by
  funext t
  unfold lowerGainIdealFifth
  rw [f089_point_same_start h,f089_fourth_same_start h]

private theorem f089_three_kernel_same_start {S T : CompactStart}
    (h : S.start=T.start) : lowerGainIdealThreeKernel S=lowerGainIdealThreeKernel T := by
  funext t
  unfold lowerGainIdealThreeKernel
  rw [f089_third_same_start h]

private theorem f089_four_kernel_same_start {S T : CompactStart}
    (h : S.start=T.start) : lowerGainIdealFourKernel S=lowerGainIdealFourKernel T := by
  funext t
  unfold lowerGainIdealFourKernel
  rw [f089_third_same_start h,f089_fourth_same_start h]

private theorem f089_five_kernel_same_start {S T : CompactStart}
    (h : S.start=T.start) : lowerGainIdealFiveKernel S=lowerGainIdealFiveKernel T := by
  funext t
  unfold lowerGainIdealFiveKernel
  rw [f089_third_same_start h,f089_fourth_same_start h,f089_fifth_same_start h]

/-- Removal of the common positive cutoff in the original third gain. -/
theorem tendsto_lowerGainIdealThreeIntegral_cutoff (S : CompactStart) :
    Tendsto (fun n => lowerGainIdealThreeIntegral (lowerGainCutoffStart S.start n))
      atTop (𝓝 (lowerGainFullThreeIntegral S)) := by
  have h := f089_tendsto_positive_cutoff (startCutoff S.start:ℝ)
    (fun n => ((lowerGainCutoffStart S.start n).epsilon:ℝ))
    (lowerGainCutoffStart_epsilon_pos S.start)
    (antitone_lowerGainCutoffStart_epsilon S.start)
    (tendsto_lowerGainCutoffStart_epsilon S.start)
    (lowerGainIdealThreeKernel S) (integrableOn_lowerGainIdealThreeKernel S)
  have heq (n : ℕ) : lowerGainIdealThreeIntegral (lowerGainCutoffStart S.start n) =
      ∫ t in logPrimeBox
        (fun _ : Fin 3 => ((lowerGainCutoffStart S.start n).epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)), lowerGainIdealThreeKernel S t := by
    change (∫ t in logPrimeBox
        (fun _ : Fin 3 => ((lowerGainCutoffStart S.start n).epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)),
          lowerGainIdealThreeKernel (lowerGainCutoffStart S.start n) t)=_
    rw [f089_three_kernel_same_start
      (S := lowerGainCutoffStart S.start n) (T := S) rfl]
  simpa only [heq,lowerGainFullThreeIntegral,lowerGainPositiveBox] using h

/-- The same cutoff exhaustion for the fourth gain and its original parent. -/
theorem tendsto_lowerGainIdealFourIntegral_cutoff (S : CompactStart) :
    Tendsto (fun n => lowerGainIdealFourIntegral (lowerGainCutoffStart S.start n))
      atTop (𝓝 (lowerGainFullFourIntegral S)) := by
  have h := f089_tendsto_positive_cutoff (startCutoff S.start:ℝ)
    (fun n => ((lowerGainCutoffStart S.start n).epsilon:ℝ))
    (lowerGainCutoffStart_epsilon_pos S.start)
    (antitone_lowerGainCutoffStart_epsilon S.start)
    (tendsto_lowerGainCutoffStart_epsilon S.start)
    (lowerGainIdealFourKernel S) (integrableOn_lowerGainIdealFourKernel S)
  have heq (n : ℕ) : lowerGainIdealFourIntegral (lowerGainCutoffStart S.start n) =
      ∫ t in logPrimeBox
        (fun _ : Fin 4 => ((lowerGainCutoffStart S.start n).epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)), lowerGainIdealFourKernel S t := by
    change (∫ t in logPrimeBox
        (fun _ : Fin 4 => ((lowerGainCutoffStart S.start n).epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)),
          lowerGainIdealFourKernel (lowerGainCutoffStart S.start n) t)=_
    rw [f089_four_kernel_same_start
      (S := lowerGainCutoffStart S.start n) (T := S) rfl]
  simpa only [heq,lowerGainFullFourIntegral,lowerGainPositiveBox] using h

/-- The same cutoff exhaustion for the fifth gain with its full fourth history. -/
theorem tendsto_lowerGainIdealFiveIntegral_cutoff (S : CompactStart) :
    Tendsto (fun n => lowerGainIdealFiveIntegral (lowerGainCutoffStart S.start n))
      atTop (𝓝 (lowerGainFullFiveIntegral S)) := by
  have h := f089_tendsto_positive_cutoff (startCutoff S.start:ℝ)
    (fun n => ((lowerGainCutoffStart S.start n).epsilon:ℝ))
    (lowerGainCutoffStart_epsilon_pos S.start)
    (antitone_lowerGainCutoffStart_epsilon S.start)
    (tendsto_lowerGainCutoffStart_epsilon S.start)
    (lowerGainIdealFiveKernel S) (integrableOn_lowerGainIdealFiveKernel S)
  have heq (n : ℕ) : lowerGainIdealFiveIntegral (lowerGainCutoffStart S.start n) =
      ∫ t in logPrimeBox
        (fun _ : Fin 5 => ((lowerGainCutoffStart S.start n).epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)), lowerGainIdealFiveKernel S t := by
    change (∫ t in logPrimeBox
        (fun _ : Fin 5 => ((lowerGainCutoffStart S.start n).epsilon:ℝ))
        (fun _ => (startCutoff S.start:ℝ)),
          lowerGainIdealFiveKernel (lowerGainCutoffStart S.start n) t)=_
    rw [f089_five_kernel_same_start
      (S := lowerGainCutoffStart S.start n) (T := S) rfl]
  simpa only [heq,lowerGainFullFiveIntegral,lowerGainPositiveBox] using h

/-
Private fixed-cutoff consumer for the F089 full-limit module.
The given positive rho ceiling allows the original restoration history
and this same finite gain policy to choose one common baseline buffer.
All cap approximation and fixed-policy N limits are the existing suppliers.
Only rho_n is replaced by min rhoMax e_n; no uniform-in-rho result is used.
-/

private theorem exists_originalLowerGain_common_compact_limit_below
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (rhoMax : ℝ) (hRhoMax : 0 < rhoMax)
    (eta wallEta : ℝ) (heta : 0<eta) (hwallEta : 0 < wallEta) :
    ∃ (m : ℕ) (e : ℚ) (rho : ℝ), 0<e ∧ 0<rho ∧ rho≤1/2500 ∧ rho≤rhoMax ∧
      logPrimeMeshStep (Sa.epsilon:ℝ) (startCutoff Sa.start:ℝ) m<(e:ℝ)/10 ∧
      logPrimeMeshStep (Sh.epsilon:ℝ) (startCutoff Sh.start:ℝ) m<(e:ℝ)/10 ∧
      (∃ Nwall : ℕ, 2 ≤ Nwall ∧ ∀ N : ℕ, Nwall ≤ N →
        3 * f075HistoricalMissMass Sa m rho N + f075HistoricalMissMass Sh m rho N < wallEta) ∧
      |(3*(lowerGainThreeIntegral Sa m e rho + lowerGainFourIntegral Sa m e rho +
            lowerGainFiveIntegral Sa m e rho) +
          (lowerGainThreeIntegral Sh m e rho + lowerGainFourIntegral Sh m e rho +
            lowerGainFiveIntegral Sh m e rho)) -
        (3*(lowerGainIdealThreeIntegral Sa + lowerGainIdealFourIntegral Sa +
            lowerGainIdealFiveIntegral Sa) +
          (lowerGainIdealThreeIntegral Sh + lowerGainIdealFourIntegral Sh +
            lowerGainIdealFiveIntegral Sh))|<eta ∧
      Tendsto (fun N : ℕ =>
        (3*(actualLowerStageGain Sa m e rho (417/5000) 2 N +
            actualLowerStageGain Sa m e rho (417/5000) 3 N +
            actualLowerStageGain Sa m e rho (417/5000) 4 N) +
          (actualLowerStageGain Sh m e rho (19/125) 2 N +
            actualLowerStageGain Sh m e rho (19/125) 3 N +
            actualLowerStageGain Sh m e rho (19/125) 4 N)) *
          Real.log (N:ℝ)/singularSeries N)
        (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
        (𝓝 (3*(lowerGainThreeIntegral Sa m e rho + lowerGainFourIntegral Sa m e rho +
              lowerGainFiveIntegral Sa m e rho) +
            (lowerGainThreeIntegral Sh m e rho + lowerGainFourIntegral Sh m e rho +
              lowerGainFiveIntegral Sh m e rho))) := by
  let m : ℕ → ℕ := fun n => 25000*(n+1)
  let e : ℕ → ℚ := fun n => 1/(2500*((n:ℚ)+1))
  let rho : ℕ → ℝ := fun n => min rhoMax (e n : ℝ)
  have he (n : ℕ) : 0<e n := by dsimp [e]; positivity
  have heR (n : ℕ) : (0:ℝ)<e n := by exact_mod_cast he n
  have heq (n : ℕ) : (e n:ℝ)=1/(2500*((n:ℝ)+1)) := by
    dsimp [e]
    push_cast
    rfl
  have hrhoPos (n : ℕ) : 0 < rho n := lt_min hRhoMax (heR n)
  have hrho (n : ℕ) : 0 ≤ rho n := (hrhoPos n).le
  have hrhoCeiling (n : ℕ) : rho n ≤ rhoMax := min_le_left _ _
  have hrhoMax (n : ℕ) : rho n≤1/2500 := by
    apply (min_le_right rhoMax (e n : ℝ)).trans
    rw [heq]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by
        have hn : (0:ℝ)≤(n:ℝ) := Nat.cast_nonneg n
        nlinarith)
  have he0 : Tendsto (fun n => (e n:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2500)
    simp only [mul_zero] at h
    convert h using 1
    funext n
    rw [heq]
    field_simp
  have hrho0 : Tendsto rho atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he0
      (Eventually.of_forall hrho)
      (Eventually.of_forall (fun n => min_le_right rhoMax (e n : ℝ)))
  have hmesh (S : CompactStart) (n : ℕ) :
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10 := by
    have ha : (0:ℝ)<S.epsilon := by exact_mod_cast S.epsilon_pos
    have hw : (startCutoff S.start:ℝ) ≤ (19/125:ℝ) := by
      cases S.start <;> norm_num [startCutoff]
    have hn : (0:ℝ)<(n:ℝ)+1 := by positivity
    have hwid : (startCutoff S.start:ℝ)-(S.epsilon:ℝ)<1 := by linarith
    have hed : (e n:ℝ)/10=1/(25000*((n:ℝ)+1)) := by
      rw [heq]
      field_simp
      ring
    rw [hed]
    unfold logPrimeMeshStep
    apply (div_lt_div_iff₀ (by positivity : (0:ℝ)<(m n:ℝ)+1)
      (by positivity : (0:ℝ)<25000*((n:ℝ)+1))).mpr
    dsimp [m]
    push_cast
    have hprod := mul_pos (sub_pos.mpr hwid) hn
    nlinarith only [hprod]
  have hd0 (S : CompactStart) :
      Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (m n)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => (e n:ℝ)/10) atTop (𝓝 0) := by
      simpa only [zero_div] using he0.div_const 10
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall (fun n =>
        (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) (m n)).le))
      (Eventually.of_forall (fun n => (hmesh S n).le))
  have hlim := tendsto_lowerGain_grouped_compact Sa Sh m e rho he hrho hrhoMax
    (hmesh Sa) (hmesh Sh) he0 hrho0 (hd0 Sa) (hd0 Sh)
  obtain ⟨width, hw, Nwall, hNwall, hwall⟩ :=
    exists_f075_common_buffered_wall_budget Sa Sh wallEta hwallEta
  have hwidth (S : CompactStart) :
      Tendsto (fun n => rho n + 4 * logPrimeMeshStep (S.epsilon : ℝ)
        (startCutoff S.start : ℝ) (m n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hrho0.add ((hd0 S).const_mul 4)
  have hwa := (tendsto_order.mp (hwidth Sa)).2 width hw
  have hwh := (tendsto_order.mp (hwidth Sh)).2 width hw
  obtain ⟨n,hn, hna, hnh⟩ :=
    (((Metric.tendsto_nhds.mp hlim) eta heta).and (hwa.and hwh)).exists
  refine ⟨m n,e n,rho n,he n,hrhoPos n,hrhoMax n,hrhoCeiling n,
    hmesh Sa n,hmesh Sh n, ⟨Nwall, hNwall, fun N hN =>
      hwall N (m n) (rho n) hN (hrho n) hna.le hnh.le⟩, ?_,?_⟩
  · simpa only [Real.dist_eq] using hn
  · exact tendsto_actualLowerStageGain_grouped_normalized Sa Sh (m n) (e n) (rho n)
      hSa hSh (hrhoMax n)



/-- One common cutoff index works for all six actual ideal integrals,
for EVERY later index, and for the original 3+1 grouped reserve.
Cutoffs are selected before compact refinement, beta and N. -/
theorem exists_f075_uniform_six_cutoff
    (Sa Sh : CompactStart) (eta : ℝ) (heta : 0 < eta) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      let Ta := lowerGainCutoffStart Sa.start n
      let Th := lowerGainCutoffStart Sh.start n
      Ta.epsilon = Th.epsilon ∧
      |lowerGainIdealThreeIntegral Ta - lowerGainFullThreeIntegral Sa| < eta / 12 ∧
      |lowerGainIdealFourIntegral Ta - lowerGainFullFourIntegral Sa| < eta / 12 ∧
      |lowerGainIdealFiveIntegral Ta - lowerGainFullFiveIntegral Sa| < eta / 12 ∧
      |lowerGainIdealThreeIntegral Th - lowerGainFullThreeIntegral Sh| < eta / 12 ∧
      |lowerGainIdealFourIntegral Th - lowerGainFullFourIntegral Sh| < eta / 12 ∧
      |lowerGainIdealFiveIntegral Th - lowerGainFullFiveIntegral Sh| < eta / 12 ∧
      |(3 * (lowerGainIdealThreeIntegral Ta + lowerGainIdealFourIntegral Ta +
               lowerGainIdealFiveIntegral Ta) +
             (lowerGainIdealThreeIntegral Th + lowerGainIdealFourIntegral Th +
               lowerGainIdealFiveIntegral Th)) -
        (3 * (lowerGainFullThreeIntegral Sa + lowerGainFullFourIntegral Sa +
               lowerGainFullFiveIntegral Sa) +
             (lowerGainFullThreeIntegral Sh + lowerGainFullFourIntegral Sh +
               lowerGainFullFiveIntegral Sh))| < eta := by
  have he : 0 < eta / 12 := by positivity
  have ha3 := (Metric.tendsto_nhds.mp (tendsto_lowerGainIdealThreeIntegral_cutoff Sa))
    (eta / 12) he
  have ha4 := (Metric.tendsto_nhds.mp (tendsto_lowerGainIdealFourIntegral_cutoff Sa))
    (eta / 12) he
  have ha5 := (Metric.tendsto_nhds.mp (tendsto_lowerGainIdealFiveIntegral_cutoff Sa))
    (eta / 12) he
  have hh3 := (Metric.tendsto_nhds.mp (tendsto_lowerGainIdealThreeIntegral_cutoff Sh))
    (eta / 12) he
  have hh4 := (Metric.tendsto_nhds.mp (tendsto_lowerGainIdealFourIntegral_cutoff Sh))
    (eta / 12) he
  have hh5 := (Metric.tendsto_nhds.mp (tendsto_lowerGainIdealFiveIntegral_cutoff Sh))
    (eta / 12) he
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (ha3.and (ha4.and (ha5.and (hh3.and (hh4.and hh5)))))
  refine ⟨n0, ?_⟩
  intro n hn
  obtain ⟨a3, a4, a5, h3, h4, h5⟩ := hn0 n hn
  simp only [Real.dist_eq] at a3 a4 a5 h3 h4 h5
  dsimp only
  refine ⟨rfl, a3, a4, a5, h3, h4, h5, ?_⟩
  obtain ⟨a3l, a3u⟩ := abs_lt.mp a3
  obtain ⟨a4l, a4u⟩ := abs_lt.mp a4
  obtain ⟨a5l, a5u⟩ := abs_lt.mp a5
  obtain ⟨h3l, h3u⟩ := abs_lt.mp h3
  obtain ⟨h4l, h4u⟩ := abs_lt.mp h4
  obtain ⟨h5l, h5u⟩ := abs_lt.mp h5
  exact abs_lt.mpr ⟨by linarith only [a3l,a4l,a5l,h3l,h4l,h5l],
    by linarith only [a3u,a4u,a5u,h3u,h4u,h5u]⟩



/- F075 V4 raw.rev1: expose only the existing manuscript difference bounds
   and make the common positive-cutoff reserve uniform beyond one index.
   This does not claim the sharper logarithmic big-O rate. -/

/-- The actual upper-parent minus upper-child difference, including
cancellation of the last-coordinate inverse square. No assumption of
nonnegativity of an individual rounded beta weight is involved. -/
theorem f075_raw_plus_difference_uniform {k : ℕ} (t : Fin (k+1) → ℝ)
    {old new : ℝ} (hu : 0 < t (Fin.last k))
    (hcap : old ≤ new)
    (hgap : (1863 / 56000 : ℝ) ≤ old - ∑ i, t i)
    (hlegal : (∑ i, t i) + t (Fin.last k) < old) :
    0 ≤ (lowerGainPlusProfile old t - lowerGainPlusProfile new t) / t (Fin.last k) ∧
      (lowerGainPlusProfile old t - lowerGainPlusProfile new t) / t (Fin.last k) ≤
        36 / (1863 / 56000 : ℝ)^2 := by
  exact f089_plus_weight_bound t hu (by norm_num : (0 : ℝ) < 1863 / 56000)
    hcap hgap hlegal

/-- The actual lower-child minus lower-parent difference with its own
cube gate. The same uniform gap constant applies. -/
theorem f075_raw_minus_difference_uniform {k : ℕ} (t : Fin (k+1) → ℝ)
    {old new : ℝ} (hu : 0 < t (Fin.last k))
    (hcap : old ≤ new)
    (hgap : (1863 / 56000 : ℝ) ≤ old - ∑ i, t i)
    (hlegal : (∑ i, t i) + 2 * t (Fin.last k) < old) :
    0 ≤ (primeOwnCubeGatedProfile new t - primeOwnCubeGatedProfile old t) / t (Fin.last k) ∧
      (primeOwnCubeGatedProfile new t - primeOwnCubeGatedProfile old t) / t (Fin.last k) ≤
        36 / (1863 / 56000 : ℝ)^2 := by
  exact f089_minus_weight_bound t hu (by norm_num : (0 : ℝ) < 1863 / 56000)
    hcap hgap hlegal

/-- All three literal ideal kernels on their original domains are
dominated by the reciprocal prefix, without the inverse square of the
last coordinate. The same constant works for either start. -/
theorem f075_raw_three_kernel_uniform (S : CompactStart) (t : Fin 3 → ℝ)
    (ht : t ∈ lowerGainPositiveBox S 3) :
    0 ≤ lowerGainIdealThreeKernel S t ∧
      lowerGainIdealThreeKernel S t ≤ (36 / (1863 / 56000 : ℝ)^2) *
        (if StrictAnti t then ∏ i : Fin 2, 1 / t i.castSucc else 0) := by
  simpa only [f089FullGap] using f089_three_bound S t ht

theorem f075_raw_four_kernel_uniform (S : CompactStart) (t : Fin 4 → ℝ)
    (ht : t ∈ lowerGainPositiveBox S 4) :
    0 ≤ lowerGainIdealFourKernel S t ∧
      lowerGainIdealFourKernel S t ≤ (36 / (1863 / 56000 : ℝ)^2) *
        (if StrictAnti t then ∏ i : Fin 3, 1 / t i.castSucc else 0) := by
  simpa only [f089FullGap] using f089_four_bound S t ht

theorem f075_raw_five_kernel_uniform (S : CompactStart) (t : Fin 5 → ℝ)
    (ht : t ∈ lowerGainPositiveBox S 5) :
    0 ≤ lowerGainIdealFiveKernel S t ∧
      lowerGainIdealFiveKernel S t ≤ (36 / (1863 / 56000 : ℝ)^2) *
        (if StrictAnti t then ∏ i : Fin 4, 1 / t i.castSucc else 0) := by
  simpa only [f089FullGap] using f089_five_bound S t ht



/- F075 raw.rev1: exact scalar polynomial in the logarithmic tail formula.
   The ordered-simplex integral bridge is kept separate below; these
   lemmas formalize its rank-3/4/5 coefficients and the original 3+1 sum. -/

def f075LogTailPolynomial (r : ℕ) (L : ℝ) : ℝ :=
  ∑ k ∈ Finset.range r, L ^ k / (Nat.factorial k : ℝ)

theorem f075LogTailPolynomial_three (L : ℝ) :
    f075LogTailPolynomial 3 L = 1 + L + L ^ 2 / 2 := by
  norm_num [f075LogTailPolynomial, Finset.sum_range_succ]

theorem f075LogTailPolynomial_four (L : ℝ) :
    f075LogTailPolynomial 4 L = 1 + L + L ^ 2 / 2 + L ^ 3 / 6 := by
  norm_num [f075LogTailPolynomial, Finset.sum_range_succ]

theorem f075LogTailPolynomial_five (L : ℝ) :
    f075LogTailPolynomial 5 L =
      1 + L + L ^ 2 / 2 + L ^ 3 / 6 + L ^ 4 / 24 := by
  norm_num [f075LogTailPolynomial, Finset.sum_range_succ]

theorem f075LogTailPolynomial_nonneg (r : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ f075LogTailPolynomial r L := by
  unfold f075LogTailPolynomial
  apply Finset.sum_nonneg
  intro k hk
  exact div_nonneg (pow_nonneg hL _) (Nat.cast_nonneg _)

/-- Scalar closed-form candidate for the ordered-simplex tail mass.
The integral identity is recorded in the F075 raw.rev1 note; its Lean
measure-theoretic bridge remains a separate open obligation. -/
def f075LogTailMass (r : ℕ) (h epsilon : ℝ) : ℝ :=
  epsilon * f075LogTailPolynomial r (Real.log (h / epsilon))

theorem f075LogTailMass_nonneg (r : ℕ) {h epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hcut : epsilon ≤ h) :
    0 ≤ f075LogTailMass r h epsilon := by
  have hratio : (1 : ℝ) ≤ h / epsilon :=
    (le_div_iff₀ hepsilon).2 (by linarith)
  unfold f075LogTailMass
  exact mul_nonneg hepsilon.le
    (f075LogTailPolynomial_nonneg r (Real.log_nonneg hratio))

theorem f075LogTailMass_three {h epsilon : ℝ} :
    f075LogTailMass 3 h epsilon =
      epsilon * (1 + Real.log (h / epsilon) +
        (Real.log (h / epsilon)) ^ 2 / 2) := by
  rw [f075LogTailMass, f075LogTailPolynomial_three]

theorem f075LogTailMass_four {h epsilon : ℝ} :
    f075LogTailMass 4 h epsilon =
      epsilon * (1 + Real.log (h / epsilon) +
        (Real.log (h / epsilon)) ^ 2 / 2 +
        (Real.log (h / epsilon)) ^ 3 / 6) := by
  rw [f075LogTailMass, f075LogTailPolynomial_four]

theorem f075LogTailMass_five {h epsilon : ℝ} :
    f075LogTailMass 5 h epsilon =
      epsilon * (1 + Real.log (h / epsilon) +
        (Real.log (h / epsilon)) ^ 2 / 2 +
        (Real.log (h / epsilon)) ^ 3 / 6 +
        (Real.log (h / epsilon)) ^ 4 / 24) := by
  rw [f075LogTailMass, f075LogTailPolynomial_five]

theorem f075LogTailPolynomial_three_le_five {L : ℝ} (hL : 0 ≤ L) :
    f075LogTailPolynomial 3 L ≤ f075LogTailPolynomial 5 L := by
  rw [f075LogTailPolynomial_three, f075LogTailPolynomial_five]
  nlinarith [pow_nonneg hL 3, pow_nonneg hL 4]

theorem f075LogTailPolynomial_four_le_five {L : ℝ} (hL : 0 ≤ L) :
    f075LogTailPolynomial 4 L ≤ f075LogTailPolynomial 5 L := by
  rw [f075LogTailPolynomial_four, f075LogTailPolynomial_five]
  nlinarith [pow_nonneg hL 4]

/-- The rank-3/4/5 tails at both original starts, after the original
3+1 multiplicities, are bounded by twelve copies of the rank-five
polynomial tail. -/
theorem f075_six_log_tail_weighted_bound
    {C epsilon L : ℝ} (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon) (hL : 0 ≤ L) :
    3 * (C * epsilon * f075LogTailPolynomial 3 L +
         C * epsilon * f075LogTailPolynomial 4 L +
         C * epsilon * f075LogTailPolynomial 5 L) +
      (C * epsilon * f075LogTailPolynomial 3 L +
         C * epsilon * f075LogTailPolynomial 4 L +
         C * epsilon * f075LogTailPolynomial 5 L) ≤
      12 * C * epsilon * f075LogTailPolynomial 5 L := by
  have hA : 0 ≤ C * epsilon := mul_nonneg hC hepsilon
  have h3 := mul_le_mul_of_nonneg_left
    (f075LogTailPolynomial_three_le_five hL) hA
  have h4 := mul_le_mul_of_nonneg_left
    (f075LogTailPolynomial_four_le_five hL) hA
  calc
    _ = 4 * (C * epsilon * f075LogTailPolynomial 3 L +
        C * epsilon * f075LogTailPolynomial 4 L +
        C * epsilon * f075LogTailPolynomial 5 L) := by ring
    _ ≤ 4 * (3 * (C * epsilon * f075LogTailPolynomial 5 L)) := by
      nlinarith
    _ = 12 * C * epsilon * f075LogTailPolynomial 5 L := by ring



/- F075 raw.rev1: actual tail-domain and last-coordinate Fubini bridge.
   The ordered prefix integral is deliberately retained until its
   factorial evaluation has been proved. -/

def f075TailDomain (k : ℕ) (h epsilon : ℝ) : Set (Fin (k+1) → ℝ) :=
  (univ.pi (fun _ => Ioo (0 : ℝ) h)) ∩ {t | t (Fin.last k) < epsilon}

def f075OrderedPrefixWeight (k : ℕ) (t : Fin (k+1) → ℝ) : ℝ :=
  if StrictAnti t then ∏ i : Fin k, 1 / t i.castSucc else 0

def f075OrderedTailIntegral (k : ℕ) (h epsilon : ℝ) : ℝ :=
  ∫ t in f075TailDomain k h epsilon, f075OrderedPrefixWeight k t

def f075PrefixSliceDomain (k : ℕ) (u h : ℝ) : Set (Fin k → ℝ) :=
  {v | StrictAnti v ∧ ∀ i, u < v i ∧ v i < h}

def f075PrefixSliceIntegral (k : ℕ) (u h : ℝ) : ℝ :=
  ∫ v in f075PrefixSliceDomain k u h, ∏ i : Fin k, 1 / v i

theorem f075_tailDomain_measurable (k : ℕ) (h epsilon : ℝ) :
    MeasurableSet (f075TailDomain k h epsilon) := by
  exact (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).inter
    (measurableSet_lt (measurable_pi_apply (Fin.last k)) measurable_const)

private theorem f075_strictAnti_measurable (k : ℕ) :
    MeasurableSet {v : Fin k → ℝ | StrictAnti v} := by
  have heq : {v : Fin k → ℝ | StrictAnti v} =
      ⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_h : i < j), {v : Fin k → ℝ | v j < v i} := by
    ext v
    simp only [mem_ofPred_eq, mem_iInter, StrictAnti]
  rw [heq]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))))

theorem f075_prefixSliceDomain_measurable (k : ℕ) (u h : ℝ) :
    MeasurableSet (f075PrefixSliceDomain k u h) := by
  have heq : f075PrefixSliceDomain k u h =
      {v : Fin k → ℝ | StrictAnti v} ∩
        (⋂ i : Fin k, {v : Fin k → ℝ | u < v i ∧ v i < h}) := by
    ext v
    simp [f075PrefixSliceDomain]
  rw [heq]
  exact (f075_strictAnti_measurable k).inter
    (MeasurableSet.iInter (fun i =>
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)))

theorem f075_orderedPrefixWeight_integrableOn_tail (k : ℕ)
    {h : ℝ} (hh : 0 < h) (epsilon : ℝ) :
    IntegrableOn (f075OrderedPrefixWeight k) (f075TailDomain k h epsilon) := by
  exact (f089_integrable_ordered_prefix (k := k) hh).mono_set inter_subset_left

/-- The last coordinate is the minimum of the original ordered tuple.
The slice keeps the full strict order of every other coordinate. -/
theorem f075_strictAnti_snoc_iff {k : ℕ} (v : Fin k → ℝ) (u : ℝ) :
    StrictAnti (Fin.snoc v u) ↔ StrictAnti v ∧ ∀ i, u < v i := by
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · intro i j hij
      simpa only [Fin.snoc_castSucc] using hv (show i.castSucc < j.castSucc from hij)
    · intro i
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hv i.castSucc_lt_last
  · rintro ⟨hv, hu⟩ i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hu i
      | cast j =>
        simpa only [Fin.snoc_castSucc] using hv (show i < j from hij)

private theorem f075_tail_snoc_membership {k : ℕ} (h epsilon u : ℝ)
    (v : Fin k → ℝ) :
    (Fin.snoc v u ∈ f075TailDomain k h epsilon ∧ StrictAnti (Fin.snoc v u)) ↔
      (u ∈ Ioo (0 : ℝ) h ∩ Iio epsilon ∧ v ∈ f075PrefixSliceDomain k u h) := by
  constructor
  · rintro ⟨hd, ho⟩
    have hu : u ∈ Ioo (0 : ℝ) h := by
      simpa only [Fin.snoc_last] using hd.1 (Fin.last k) (mem_univ _)
    have he : u < epsilon := by
      have hh' := hd.2
      change (Fin.snoc (α := fun _ : Fin (k+1) => ℝ) v u) (Fin.last k) < epsilon at hh'
      simpa only [Fin.snoc_last] using hh'
    obtain ⟨hv, hb⟩ := (f075_strictAnti_snoc_iff v u).mp ho
    refine ⟨⟨hu, he⟩, hv, fun i => ⟨hb i, ?_⟩⟩
    have hi : v i ∈ Ioo (0 : ℝ) h := by
      simpa only [Fin.snoc_castSucc] using hd.1 i.castSucc (mem_univ _)
    exact hi.2
  · rintro ⟨⟨hu, he⟩, hv⟩
    change StrictAnti v ∧ ∀ i, u < v i ∧ v i < h at hv
    refine ⟨⟨?_, ?_⟩, (f075_strictAnti_snoc_iff v u).mpr
      ⟨hv.1, fun i => (hv.2 i).1⟩⟩
    · intro i _
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hu
      | cast i =>
        have hi : v i ∈ Ioo (0 : ℝ) h :=
          ⟨hu.1.trans (hv.2 i).1, (hv.2 i).2⟩
        simpa only [Fin.snoc_castSucc] using hi
    · change (Fin.snoc (α := fun _ : Fin (k+1) => ℝ) v u) (Fin.last k) < epsilon
      simpa only [Fin.snoc_last] using he

/-- Fubini on the ACTUAL tail domain, splitting off precisely the
smallest coordinate. The inner slice is ordered, not a Cartesian cube.
No Jacobian or simplex volume formula is assumed. -/
theorem f075_orderedTailIntegral_slice_and_integrable (k : ℕ) {h : ℝ} (hh : 0 < h)
    (epsilon : ℝ) :
    (f075OrderedTailIntegral k h epsilon =
      ∫ u in Ioo (0 : ℝ) h ∩ Iio epsilon, f075PrefixSliceIntegral k u h) ∧
    IntegrableOn (fun u => f075PrefixSliceIntegral k u h)
      (Ioo (0 : ℝ) h ∩ Iio epsilon) := by
  classical
  let D := f075TailDomain k h epsilon
  let f := D.indicator (f075OrderedPrefixWeight k)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  have hD : MeasurableSet D := f075_tailDomain_measurable k h epsilon
  have hf : Integrable f :=
    (f075_orderedPrefixWeight_integrableOn_tail k hh epsilon).integrable_indicator hD
  have hp : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ)))
      (volume : Measure (Fin (k+1) → ℝ)) := by
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k+1) => (volume : Measure ℝ)) (Fin.last k)).symm
  have hf' : Integrable (fun z : ℝ × (Fin k → ℝ) => f (e.symm z))
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  have he (u : ℝ) (v : Fin k → ℝ) : e.symm (u,v) = Fin.snoc v u := by
    change (Fin.last k).insertNth (α := fun _ => ℝ) u v = Fin.snoc v u
    exact Fin.insertNth_last' u v
  have hpoint (u : ℝ) (v : Fin k → ℝ) :
      f (e.symm (u,v)) =
        if u ∈ Ioo (0 : ℝ) h ∩ Iio epsilon then
          (f075PrefixSliceDomain k u h).indicator (fun v => ∏ i : Fin k, 1 / v i) v
        else 0 := by
    rw [he]
    have hval : f (Fin.snoc v u) =
        if Fin.snoc v u ∈ D ∧ StrictAnti (Fin.snoc v u) then
          ∏ i : Fin k, 1 / v i else 0 := by
      by_cases hd : Fin.snoc v u ∈ D
      · by_cases ho : StrictAnti (Fin.snoc v u) <;>
          simp [f, Set.indicator_apply, hd, ho, f075OrderedPrefixWeight]
      · simp [f, Set.indicator_apply, hd]
    rw [hval]
    change (if Fin.snoc v u ∈ f075TailDomain k h epsilon ∧
      StrictAnti (Fin.snoc v u) then ∏ i : Fin k, 1 / v i else 0) = _
    have hi := f075_tail_snoc_membership h epsilon u v
    by_cases hu : u ∈ Ioo (0 : ℝ) h ∩ Iio epsilon
    · by_cases hv : v ∈ f075PrefixSliceDomain k u h
      · rw [if_pos (hi.mpr ⟨hu,hv⟩), if_pos hu, Set.indicator_of_mem hv]
      · have hn : ¬ (Fin.snoc v u ∈ f075TailDomain k h epsilon ∧ StrictAnti (Fin.snoc v u)) :=
          fun H => hv (hi.mp H).2
        simp only [if_neg hn, if_pos hu, Set.indicator_apply, if_neg hv]
    · have hn : ¬ (Fin.snoc v u ∈ f075TailDomain k h epsilon ∧ StrictAnti (Fin.snoc v u)) :=
        fun H => hu (hi.mp H).1
      rw [if_neg hn, if_neg hu]
  have hsection (u : ℝ) :
      (∫ v : Fin k → ℝ, f (e.symm (u,v))) =
        (Ioo (0 : ℝ) h ∩ Iio epsilon).indicator
          (fun u => f075PrefixSliceIntegral k u h) u := by
    simp_rw [hpoint]
    by_cases hu : u ∈ Ioo (0 : ℝ) h ∩ Iio epsilon
    · simp only [hu, if_true, Set.indicator_of_mem]
      exact integral_indicator (f075_prefixSliceDomain_measurable k u h)
    · simp [hu, Set.indicator_apply]
  refine ⟨?_, ?_⟩
  · calc
      f075OrderedTailIntegral k h epsilon = ∫ t, f t :=
        (integral_indicator hD).symm
      _ = ∫ z : ℝ × (Fin k → ℝ), f (e.symm z)
            ∂((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
        (hp.integral_comp' f).symm
      _ = ∫ u : ℝ, ∫ v : Fin k → ℝ, f (e.symm (u,v)) :=
        integral_prod _ hf'
      _ = ∫ u in Ioo (0 : ℝ) h ∩ Iio epsilon, f075PrefixSliceIntegral k u h := by
        rw [← integral_indicator (measurableSet_Ioo.inter measurableSet_Iio)]
        exact integral_congr_ae (Eventually.of_forall hsection)
  · have hi := hf'.integral_prod_left.congr (Eventually.of_forall hsection)
    exact (integrable_indicator_iff (measurableSet_Ioo.inter measurableSet_Iio)).mp hi

theorem f075_orderedTailIntegral_eq_slice (k : ℕ) {h : ℝ} (hh : 0 < h)
    (epsilon : ℝ) :
    f075OrderedTailIntegral k h epsilon =
      ∫ u in Ioo (0 : ℝ) h ∩ Iio epsilon, f075PrefixSliceIntegral k u h :=
  (f075_orderedTailIntegral_slice_and_integrable k hh epsilon).1

/-- All three actual original kernels are integrated over their literal
small-last-coordinate sets. These are proved bounds by the SAME
ordered prefix mass, not conditional on a new tail hypothesis. -/
theorem f075_three_actual_tail_le (S : CompactStart) (epsilon : ℝ) :
    0 ≤ (∫ t in f075TailDomain 2 (startCutoff S.start : ℝ) epsilon,
      lowerGainIdealThreeKernel S t) ∧
    (∫ t in f075TailDomain 2 (startCutoff S.start : ℝ) epsilon,
      lowerGainIdealThreeKernel S t) ≤
      (36 / (1863 / 56000 : ℝ)^2) *
        f075OrderedTailIntegral 2 (startCutoff S.start : ℝ) epsilon := by
  have hD := f075_tailDomain_measurable 2 (startCutoff S.start : ℝ) epsilon
  have hK : IntegrableOn (lowerGainIdealThreeKernel S)
      (f075TailDomain 2 (startCutoff S.start : ℝ) epsilon) :=
    (integrableOn_lowerGainIdealThreeKernel S).mono_set inter_subset_left
  have hW := (f075_orderedPrefixWeight_integrableOn_tail 2
    (f089_start_pos S) epsilon).const_mul (36 / (1863 / 56000 : ℝ)^2)
  refine ⟨setIntegral_nonneg hD (fun t ht =>
    (f075_raw_three_kernel_uniform S t ht.1).1), ?_⟩
  have hb := setIntegral_mono_on hK hW hD
    (fun t ht => (f075_raw_three_kernel_uniform S t ht.1).2)
  rw [integral_const_mul] at hb
  exact hb

theorem f075_four_actual_tail_le (S : CompactStart) (epsilon : ℝ) :
    0 ≤ (∫ t in f075TailDomain 3 (startCutoff S.start : ℝ) epsilon,
      lowerGainIdealFourKernel S t) ∧
    (∫ t in f075TailDomain 3 (startCutoff S.start : ℝ) epsilon,
      lowerGainIdealFourKernel S t) ≤
      (36 / (1863 / 56000 : ℝ)^2) *
        f075OrderedTailIntegral 3 (startCutoff S.start : ℝ) epsilon := by
  have hD := f075_tailDomain_measurable 3 (startCutoff S.start : ℝ) epsilon
  have hK : IntegrableOn (lowerGainIdealFourKernel S)
      (f075TailDomain 3 (startCutoff S.start : ℝ) epsilon) :=
    (integrableOn_lowerGainIdealFourKernel S).mono_set inter_subset_left
  have hW := (f075_orderedPrefixWeight_integrableOn_tail 3
    (f089_start_pos S) epsilon).const_mul (36 / (1863 / 56000 : ℝ)^2)
  refine ⟨setIntegral_nonneg hD (fun t ht =>
    (f075_raw_four_kernel_uniform S t ht.1).1), ?_⟩
  have hb := setIntegral_mono_on hK hW hD
    (fun t ht => (f075_raw_four_kernel_uniform S t ht.1).2)
  rw [integral_const_mul] at hb
  exact hb

theorem f075_five_actual_tail_le (S : CompactStart) (epsilon : ℝ) :
    0 ≤ (∫ t in f075TailDomain 4 (startCutoff S.start : ℝ) epsilon,
      lowerGainIdealFiveKernel S t) ∧
    (∫ t in f075TailDomain 4 (startCutoff S.start : ℝ) epsilon,
      lowerGainIdealFiveKernel S t) ≤
      (36 / (1863 / 56000 : ℝ)^2) *
        f075OrderedTailIntegral 4 (startCutoff S.start : ℝ) epsilon := by
  have hD := f075_tailDomain_measurable 4 (startCutoff S.start : ℝ) epsilon
  have hK : IntegrableOn (lowerGainIdealFiveKernel S)
      (f075TailDomain 4 (startCutoff S.start : ℝ) epsilon) :=
    (integrableOn_lowerGainIdealFiveKernel S).mono_set inter_subset_left
  have hW := (f075_orderedPrefixWeight_integrableOn_tail 4
    (f089_start_pos S) epsilon).const_mul (36 / (1863 / 56000 : ℝ)^2)
  refine ⟨setIntegral_nonneg hD (fun t ht =>
    (f075_raw_five_kernel_uniform S t ht.1).1), ?_⟩
  have hb := setIntegral_mono_on hK hW hD
    (fun t ht => (f075_raw_five_kernel_uniform S t ht.1).2)
  rw [integral_const_mul] at hb
  exact hb



/- The ordered positive prefix slice is evaluated recursively by
splitting off the largest coordinate. The recursion retains the strict
order and therefore does not lose the factorial in the exact tail. -/

theorem f075_strictAnti_cons_iff {k : ℕ} (x : ℝ) (v : Fin k → ℝ) :
    StrictAnti (Fin.cons x v) ↔ StrictAnti v ∧ ∀ i, v i < x := by
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · intro i j hij
      simpa only [Fin.cons_succ] using hv (show i.succ < j.succ from Fin.succ_lt_succ_iff.mpr hij)
    · intro i
      simpa only [Fin.cons_zero, Fin.cons_succ] using hv
        (show (0 : Fin (k+1)) < i.succ from Nat.zero_lt_succ _)
  · rintro ⟨hv, hx⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simpa only [Fin.cons_zero, Fin.cons_succ] using hx j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j =>
        simpa only [Fin.cons_succ] using hv (Fin.succ_lt_succ_iff.mp hij)

theorem f075_prefixSlice_cons_mem {k : ℕ} (u h x : ℝ) (v : Fin k → ℝ) :
    Fin.cons x v ∈ f075PrefixSliceDomain (k+1) u h ↔
      x ∈ Ioo u h ∧ v ∈ f075PrefixSliceDomain k u x := by
  constructor
  · intro hx
    change StrictAnti (Fin.cons x v) ∧
      ∀ i : Fin (k+1), u < (Fin.cons (α := fun _ => ℝ) x v) i ∧
        (Fin.cons (α := fun _ => ℝ) x v) i < h at hx
    obtain ⟨hv, hlt⟩ := (f075_strictAnti_cons_iff x v).mp hx.1
    have hxh : u < x ∧ x < h := by
      simpa only [Fin.cons_zero] using hx.2 0
    refine ⟨hxh, hv, fun i => ⟨?_, hlt i⟩⟩
    have hi := hx.2 i.succ
    simpa only [Fin.cons_succ] using hi.1
  · rintro ⟨hx, hv⟩
    change StrictAnti v ∧ ∀ i, u < v i ∧ v i < x at hv
    refine ⟨(f075_strictAnti_cons_iff x v).mpr ⟨hv.1, fun i => (hv.2 i).2⟩, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero, Set.mem_Ioo] using hx
    | succ i =>
      simpa only [Fin.cons_succ] using
        (show u < v i ∧ v i < h from ⟨(hv.2 i).1, (hv.2 i).2.trans hx.2⟩)

private theorem f075_inv_integrableOn_Ioo {u h : ℝ} (hu : 0 < u) (huh : u ≤ h) :
    IntegrableOn (fun x : ℝ => 1 / x) (Ioo u h) := by
  have hc : ContinuousOn (fun x : ℝ => 1 / x) (uIcc u h) := by
    rw [uIcc_of_le huh]
    exact continuousOn_const.div continuousOn_id (fun x hx => (hu.trans_le hx.1).ne')
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le huh).mp hc.intervalIntegrable

theorem f075_prefixSlice_integrable (k : ℕ) {u h : ℝ} (hu : 0 < u) (huh : u ≤ h) :
    IntegrableOn (fun v : Fin k → ℝ => ∏ i : Fin k, 1 / v i)
      (f075PrefixSliceDomain k u h) := by
  have hcube : IntegrableOn (fun v : Fin k → ℝ => ∏ i : Fin k, 1 / v i)
      (univ.pi (fun _ : Fin k => Ioo u h)) := by
    unfold IntegrableOn
    rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun _ => f075_inv_integrableOn_Ioo hu huh)
  apply hcube.mono_set
  intro v hv i _
  exact hv.2 i

/-- Exact recursive ordered prefix integral; the maximum is integrated
first, with the remaining coordinates restricted below that maximum. -/
theorem f075_prefixSliceIntegral_succ (k : ℕ) {u h : ℝ} (hu : 0 < u) (huh : u ≤ h) :
    f075PrefixSliceIntegral (k+1) u h =
      ∫ x in Ioo u h, (1 / x) * f075PrefixSliceIntegral k u x := by
  classical
  let D := f075PrefixSliceDomain (k+1) u h
  let f := D.indicator (fun t : Fin (k+1) → ℝ => ∏ i, 1 / t i)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (0 : Fin (k+1))
  have hD : MeasurableSet D := f075_prefixSliceDomain_measurable (k+1) u h
  have hf : Integrable f := (f075_prefixSlice_integrable (k+1) hu huh).integrable_indicator hD
  have hp : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ)))
      (volume : Measure (Fin (k+1) → ℝ)) := by
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k+1) => (volume : Measure ℝ)) 0).symm
  have hf' : Integrable (fun z : ℝ × (Fin k → ℝ) => f (e.symm z))
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  have he (x : ℝ) (v : Fin k → ℝ) : e.symm (x,v) = Fin.cons x v := by
    change (0 : Fin (k+1)).insertNth (α := fun _ => ℝ) x v = Fin.cons x v
    exact Fin.insertNth_zero' x v
  have hpoint (x : ℝ) (v : Fin k → ℝ) :
      f (e.symm (x,v)) =
        if x ∈ Ioo u h then
          (1 / x) * (f075PrefixSliceDomain k u x).indicator
            (fun v => ∏ i : Fin k, 1 / v i) v
        else 0 := by
    rw [he]
    by_cases hx : x ∈ Ioo u h <;>
      by_cases hv : v ∈ f075PrefixSliceDomain k u x <;>
      simp [f, D, f075_prefixSlice_cons_mem, hx, hv, Fin.prod_univ_succ, mul_comm]
  calc
    f075PrefixSliceIntegral (k+1) u h = ∫ t, f t := by
      exact (integral_indicator hD).symm
    _ = ∫ z : ℝ × (Fin k → ℝ), f (e.symm z)
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
      (hp.integral_comp' f).symm
    _ = ∫ x : ℝ, ∫ v : Fin k → ℝ, f (e.symm (x,v)) :=
      integral_prod _ hf'
    _ = ∫ x in Ioo u h, (1 / x) * f075PrefixSliceIntegral k u x := by
      rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp_rw [hpoint]
      by_cases hx : x ∈ Ioo u h
      · simp only [hx, if_true, Set.indicator_of_mem, integral_const_mul,
          integral_indicator (f075_prefixSliceDomain_measurable k u x), f075PrefixSliceIntegral]
      · simp [hx, Set.indicator_apply]

theorem f075_prefixSliceIntegral_zero (u h : ℝ) :
    f075PrefixSliceIntegral 0 u h = 1 := by
  have hd : f075PrefixSliceDomain 0 u h = univ := by
    ext v
    simp [f075PrefixSliceDomain, StrictAnti]
  unfold f075PrefixSliceIntegral
  rw [hd, setIntegral_univ]
  simpa using
    (integral_fintype_prod_volume_eq_prod (ι := Fin 0)
      (fun (_ : Fin 0) (x : ℝ) => 1 / x))



/- F075 raw.rev1: evaluate the ordered reciprocal-prefix slice by the
one-dimensional fundamental theorem of calculus. The factorial is
obtained from the existing exact ordered-domain recursion. -/

private theorem f075_log_difference_power_hasDerivAt
    (k : ℕ) (u x : ℝ) (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ => (Real.log y - Real.log u) ^ (k+1) /
        (Nat.factorial (k+1) : ℝ))
      ((1 / x) * ((Real.log x - Real.log u) ^ k /
        (Nat.factorial k : ℝ))) x := by
  have hp := (((Real.hasDerivAt_log hx.ne').sub_const (Real.log u)).pow
    (k+1)).div_const (Nat.factorial (k+1) : ℝ)
  have hk : (Nat.factorial k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have hsucc : ((k : ℝ) + 1) ≠ 0 := by positivity
  convert hp using 1 <;>
    first
    | rfl
    | (simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] <;>
        field_simp [hx.ne', hk, hsucc] <;> ring)
    | (field_simp [hx.ne', hk, hsucc] <;> ring)


/-- The exact positive-interval logarithmic primitive. The interval
endpoints are not sent to zero in this step. -/
theorem f075_integral_log_prefix_succ (k : ℕ) {u h : ℝ}
    (hu : 0 < u) (huh : u ≤ h) :
    (∫ x in Ioo u h, (1 / x) *
      ((Real.log (x / u)) ^ k / (Nat.factorial k : ℝ))) =
      (Real.log (h / u)) ^ (k+1) / (Nat.factorial (k+1) : ℝ) := by
  let f : ℝ → ℝ := fun x =>
    (1 / x) * ((Real.log x - Real.log u) ^ k / (Nat.factorial k : ℝ))
  let F : ℝ → ℝ := fun x =>
    (Real.log x - Real.log u) ^ (k+1) / (Nat.factorial (k+1) : ℝ)
  have hderiv (x : ℝ) (hx : x ∈ uIcc u h) : HasDerivAt F (f x) x := by
    rw [uIcc_of_le huh] at hx
    exact f075_log_difference_power_hasDerivAt k u x (hu.trans_le hx.1)
  have hcont : ContinuousOn f (uIcc u h) := by
    rw [uIcc_of_le huh]
    have hlog : ContinuousOn Real.log (Icc u h) :=
      fun x hx => (Real.continuousAt_log (hu.trans_le hx.1).ne').continuousWithinAt
    have hinv : ContinuousOn (fun x : ℝ => 1 / x) (Icc u h) :=
      continuousOn_const.div continuousOn_id (fun x hx => (hu.trans_le hx.1).ne')
    exact hinv.mul (((hlog.sub continuousOn_const).pow k).div_const _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hcont.intervalIntegrable
  have hset : (∫ x in Ioo u h, f x) = F h - F u := by
    rw [intervalIntegral.integral_of_le huh, integral_Ioc_eq_integral_Ioo] at hFTC
    exact hFTC
  calc
    _ = ∫ x in Ioo u h, f x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have hx' : 0 < x := hu.trans hx.1
      simp only [f, Real.log_div hx'.ne' hu.ne']
    _ = F h - F u := hset
    _ = _ := by
      have hh : 0 < h := hu.trans_le huh
      simp [F, Real.log_div hh.ne' hu.ne']

/-- The actual strictly ordered prefix has precisely the factorial
denominator; no rearrangement or unordered-cube estimate replaces it. -/
theorem f075_prefixSliceIntegral_exact (k : ℕ) {u h : ℝ}
    (hu : 0 < u) (huh : u ≤ h) :
    f075PrefixSliceIntegral k u h =
      (Real.log (h / u)) ^ k / (Nat.factorial k : ℝ) := by
  induction k generalizing h with
  | zero => simp [f075_prefixSliceIntegral_zero]
  | succ k ih =>
    rw [f075_prefixSliceIntegral_succ k hu huh]
    calc
      _ = ∫ x in Ioo u h, (1 / x) *
          ((Real.log (x / u)) ^ k / (Nat.factorial k : ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        change (1 / x) * f075PrefixSliceIntegral k u x = _
        rw [ih hx.1.le]
      _ = _ := f075_integral_log_prefix_succ k hu huh

/-- Apply the exact prefix evaluation to the real small-last-coordinate
tail. The only remaining evaluation is the displayed one-dimensional
improper logarithmic moment. -/
theorem f075_orderedTailIntegral_eq_log_moment (k : ℕ) {h epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hcut : epsilon ≤ h) :
    f075OrderedTailIntegral k h epsilon =
      ∫ u in Ioo (0 : ℝ) epsilon,
        (Real.log (h / u)) ^ k / (Nat.factorial k : ℝ) := by
  rw [f075_orderedTailIntegral_eq_slice k (hepsilon.trans_le hcut)]
  have hdom : Ioo (0 : ℝ) h ∩ Iio epsilon = Ioo 0 epsilon := by
    ext u
    constructor
    · intro hu
      exact ⟨hu.1.1, hu.2⟩
    · intro hu
      exact ⟨⟨hu.1, hu.2.trans_le hcut⟩, hu.2⟩
  rw [hdom]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  exact f075_prefixSliceIntegral_exact k hu.1 (hu.2.le.trans hcut)



/- F075 raw.rev1: the endpoint of the logarithmic primitive at zero.
   This is a limit of the actual primitive, not a formal substitution
   of Real.log 0 into an improper integral. -/

/-- Every fixed power of the original logarithmic ratio is dominated by
the small last coordinate. The exponential comparison uses the pinned
Mathlib real-power asymptotic, with the exact ratio h/u. -/
theorem f075_mul_log_difference_pow_tendsto_zero (k : ℕ) {h : ℝ}
    (hh : 0 < h) :
    Tendsto (fun u : ℝ => u * (Real.log h - Real.log u) ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hg : Tendsto (fun u : ℝ => Real.log h - Real.log u)
      (𝓝[>] (0 : ℝ)) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_le_atBot (Real.log h - b))] with u hu
    linarith
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (k : ℝ) 1 zero_lt_one).comp hg
  have ht' := ht.const_mul h
  simp only [mul_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
  have hu' : 0 < u := hu
  change h * ((Real.log h - Real.log u) ^ (k : ℝ) *
    Real.exp (-1 * (Real.log h - Real.log u))) =
      u * (Real.log h - Real.log u) ^ k
  rw [Real.rpow_natCast, neg_one_mul, neg_sub, Real.exp_sub,
    Real.exp_log hu', Real.exp_log hh]
  field_simp [hh.ne']
  <;> ring

/-- The entire finite logarithmic primitive tends to zero at the
improper endpoint. No bound on an individual un-subtracted sieve
profile is used. -/
theorem f075_logTailPrimitive_tendsto_zero (k : ℕ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun u : ℝ =>
      u * f075LogTailPolynomial (k+1) (Real.log h - Real.log u))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsum : Tendsto (fun u : ℝ => ∑ j ∈ Finset.range (k+1),
      (u * (Real.log h - Real.log u) ^ j) / (Nat.factorial j : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ j ∈ Finset.range (k+1), (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro j _
    simpa only [zero_div] using
      (f075_mul_log_difference_pow_tendsto_zero j hh).div_const
        (Nat.factorial j : ℝ)
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr' (Eventually.of_forall (fun u => ?_))
  change (∑ j ∈ Finset.range (k+1), (u * (Real.log h - Real.log u)^j) /
      (Nat.factorial j : ℝ)) = u * f075LogTailPolynomial (k+1) (Real.log h - Real.log u)
  unfold f075LogTailPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring



/-- Integrability of the one-dimensional logarithmic moment is obtained
from the actual integrable ordered prefix weight by Fubini, not from an
identity of integrals that could silently involve a nonintegrable function. -/
theorem f075_log_moment_integrable (k : ℕ) {h epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hcut : epsilon ≤ h) :
    IntegrableOn (fun u : ℝ =>
      (Real.log h - Real.log u)^k / (Nat.factorial k : ℝ))
      (Ioo 0 epsilon) := by
  have hi := (f075_orderedTailIntegral_slice_and_integrable k
    (hepsilon.trans_le hcut) epsilon).2
  have hd : Ioo (0 : ℝ) h ∩ Iio epsilon = Ioo 0 epsilon := by
    ext u
    exact ⟨fun hu => ⟨hu.1.1, hu.2⟩,
      fun hu => ⟨⟨hu.1, hu.2.trans_le hcut⟩, hu.2⟩⟩
  rw [hd] at hi
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [f075_prefixSliceIntegral_exact k hu.1 (hu.2.le.trans hcut),
    Real.log_div (hepsilon.trans_le hcut).ne' hu.1.ne']

/-- Derivative of the next summand in the primitive. The factorial
cancellation is made at the exact integer rank. -/
private theorem f075_logTailTerm_hasDerivAt (k : ℕ) (h u : ℝ) (hu : 0 < u) :
    HasDerivAt
      (fun x : ℝ => x * (Real.log h - Real.log x)^(k+1) /
        (Nat.factorial (k+1) : ℝ))
      ((Real.log h - Real.log u)^(k+1) / (Nat.factorial (k+1) : ℝ) -
        (Real.log h - Real.log u)^k / (Nat.factorial k : ℝ)) u := by
  have hp := (Real.hasDerivAt_log hu.ne').const_sub (Real.log h)
  have hd := ((hasDerivAt_id' u).mul (hp.pow (k+1))).div_const
    (Nat.factorial (k+1) : ℝ)
  have hk : (Nat.factorial k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have hs : ((k : ℝ) + 1) ≠ 0 := by positivity
  convert hd using 1 <;>
    first
    | rfl
    | (simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] <;>
        field_simp [hu.ne', hk, hs] <;> ring)
    | (field_simp [hu.ne', hk, hs] <;> ring)


theorem f075_logTailPrimitive_hasDerivAt (k : ℕ) (h u : ℝ) (hu : 0 < u) :
    HasDerivAt
      (fun x : ℝ => x * f075LogTailPolynomial (k+1) (Real.log h - Real.log x))
      ((Real.log h - Real.log u)^k / (Nat.factorial k : ℝ)) u := by
  induction k with
  | zero =>
      simpa [f075LogTailPolynomial] using! (hasDerivAt_id' u)
  | succ k ih =>
      have hterm := f075_logTailTerm_hasDerivAt k h u hu
      have hadd := ih.add hterm
      have heq :
          (fun x : ℝ => x * f075LogTailPolynomial (k+1+1)
            (Real.log h - Real.log x)) =
          (fun x : ℝ => x * f075LogTailPolynomial (k+1)
            (Real.log h - Real.log x) +
            x * (Real.log h - Real.log x)^(k+1) /
              (Nat.factorial (k+1) : ℝ)) := by
        funext x
        simp only [f075LogTailPolynomial, Finset.sum_range_succ (n := k+1)]
        ring
      rw [heq]
      convert hadd using 1 <;> first | rfl | (dsimp only <;> ring) | ring

/-- Exact improper logarithmic moment, with a genuine zero endpoint
limit and independently proved integrability. -/
theorem f075_orderedTailIntegral_exact (k : ℕ) {h epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hcut : epsilon ≤ h) :
    f075OrderedTailIntegral k h epsilon = f075LogTailMass (k+1) h epsilon := by
  let f := fun u : ℝ => (Real.log h - Real.log u)^k / (Nat.factorial k : ℝ)
  let F := fun u : ℝ => u * f075LogTailPolynomial (k+1) (Real.log h - Real.log u)
  have hi : IntervalIntegrable f volume 0 epsilon :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hepsilon.le).mpr
      (f075_log_moment_integrable k hepsilon hcut)
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) epsilon) : HasDerivAt F (f u) u :=
    f075_logTailPrimitive_hasDerivAt k h u hu.1
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) :=
    f075_logTailPrimitive_tendsto_zero k (hepsilon.trans_le hcut)
  have he : Tendsto F (𝓝[<] epsilon) (𝓝 (F epsilon)) :=
    (f075_logTailPrimitive_hasDerivAt k h epsilon hepsilon).continuousAt.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    hepsilon hd hi h0 he
  rw [intervalIntegral.integral_of_le hepsilon.le, integral_Ioc_eq_integral_Ioo,
    sub_zero] at hFTC
  rw [f075_orderedTailIntegral_eq_log_moment k hepsilon hcut]
  calc
    _ = ∫ u in Ioo (0 : ℝ) epsilon, f u := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      simp only [f, Real.log_div (hepsilon.trans_le hcut).ne' hu.1.ne']
    _ = F epsilon := hFTC
    _ = _ := by
      simp only [F, f075LogTailMass,
        Real.log_div (hepsilon.trans_le hcut).ne' hepsilon.ne']



/-- Removing the positive coordinate cutoff discards exactly the
last-coordinate tail for a kernel vanishing off strict descending order.
Both domains are the manuscript's original half-open compact box and
open positive box; no boundary mass is added. -/
private theorem f075_full_sub_compact_eq_tail {k : ℕ} {h epsilon : ℝ}
    (he : 0 < epsilon)
    (K : (Fin (k+1) → ℝ) → ℝ)
    (hi : IntegrableOn K (univ.pi (fun _ => Ioo (0 : ℝ) h)))
    (hz : ∀ t, ¬ StrictAnti t → K t = 0) :
    (∫ t in univ.pi (fun _ : Fin (k+1) => Ioo (0 : ℝ) h), K t) -
      (∫ t in logPrimeBox (fun _ => epsilon) (fun _ => h), K t) =
      ∫ t in f075TailDomain k h epsilon, K t := by
  classical
  let B : Set (Fin (k+1) → ℝ) := univ.pi (fun _ => Ioo (0 : ℝ) h)
  let C : Set (Fin (k+1) → ℝ) := logPrimeBox (fun _ => epsilon) (fun _ => h)
  let D := f075TailDomain k h epsilon
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hC : MeasurableSet C := measurableSet_logPrimeBox _ _
  have hD : MeasurableSet D := f075_tailDomain_measurable k h epsilon
  have hCB : C ⊆ B := by
    intro t ht i _
    exact ⟨he.trans_le (mem_logPrimeBox.mp ht i).1, (mem_logPrimeBox.mp ht i).2⟩
  change (∫ t in B, K t) - (∫ t in C, K t) = ∫ t in D, K t
  rw [← setIntegral_sdiff hC hi hCB,
    ← integral_indicator (hB.diff hC), ← integral_indicator hD]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  by_cases ho : StrictAnti t
  · have hm : t ∈ B \ C ↔ t ∈ D := by
      constructor
      · rintro ⟨hb, hn⟩
        refine ⟨hb, ?_⟩
        by_contra hlast
        apply hn
        apply mem_logPrimeBox.mpr
        intro i
        exact ⟨(le_of_not_gt hlast).trans (ho.antitone (Fin.le_last i)),
          (hb i (mem_univ i)).2⟩
      · rintro ⟨hb, hl⟩
        exact ⟨hb, fun hc => (not_lt_of_ge ((mem_logPrimeBox.mp hc (Fin.last k)).1)) hl⟩
    simp only [Set.indicator_apply, hm]
  · simp [Set.indicator_apply, hz t ho]

/-- The explicit tail polynomial is monotone in its logarithmic input
on the nonnegative half-line. -/
theorem f075_logTailPolynomial_mono (r : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    f075LogTailPolynomial r x ≤ f075LogTailPolynomial r y := by
  unfold f075LogTailPolynomial
  apply Finset.sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  gcongr

theorem f075_logTailMass_mono_upper (r : ℕ) {h H epsilon : ℝ}
    (he : 0 < epsilon) (heh : epsilon ≤ h) (hhH : h ≤ H) :
    f075LogTailMass r h epsilon ≤ f075LogTailMass r H epsilon := by
  unfold f075LogTailMass
  apply mul_le_mul_of_nonneg_left _ he.le
  apply f075_logTailPolynomial_mono
  · exact Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using heh))
  · exact Real.log_le_log (div_pos (he.trans_le heh) he)
      (div_le_div_of_nonneg_right hhH he.le)


/-- The actual original rank-3 gain loses no more than its explicit
logarithmic tail when the common positive cutoff is imposed. -/
theorem f075_three_cutoff_explicit (S T : CompactStart) (hST : T.start = S.start) :
    0 ≤ lowerGainFullThreeIntegral S - lowerGainIdealThreeIntegral T ∧
      lowerGainFullThreeIntegral S - lowerGainIdealThreeIntegral T ≤
        (36 / (1863 / 56000 : ℝ)^2) *
          f075LogTailMass 3 (19/125) (T.epsilon : ℝ) := by
  have he : 0 < (T.epsilon : ℝ) := by exact_mod_cast T.epsilon_pos
  have heh : (T.epsilon : ℝ) ≤ (startCutoff S.start : ℝ) := by
    rw [← hST]
    exact (show (T.epsilon : ℝ) < (startCutoff T.start : ℝ) by
      exact_mod_cast T.epsilon_lt_start).le
  have heq : lowerGainFullThreeIntegral S - lowerGainIdealThreeIntegral T =
      ∫ t in f075TailDomain 2 (startCutoff S.start : ℝ) (T.epsilon : ℝ),
        lowerGainIdealThreeKernel S t := by
    change (∫ t in lowerGainPositiveBox S 3, lowerGainIdealThreeKernel S t) -
      (∫ t in logPrimeBox (fun _ : Fin 3 => (T.epsilon : ℝ))
        (fun _ => (startCutoff T.start : ℝ)), lowerGainIdealThreeKernel T t) = _
    rw [f089_three_kernel_same_start hST, hST]
    exact f075_full_sub_compact_eq_tail he _ (integrableOn_lowerGainIdealThreeKernel S)
      (fun t ht => by simp [lowerGainIdealThreeKernel, ht])
  rw [heq]
  obtain ⟨hnonneg, hbound⟩ := f075_three_actual_tail_le S (T.epsilon : ℝ)
  rw [f075_orderedTailIntegral_exact 2 he heh] at hbound
  refine ⟨hnonneg, hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (f075_logTailMass_mono_upper 3 he heh (f089_start_le S)) (by positivity)


/-- The actual original rank-4 gain loses no more than its explicit
logarithmic tail when the common positive cutoff is imposed. -/
theorem f075_four_cutoff_explicit (S T : CompactStart) (hST : T.start = S.start) :
    0 ≤ lowerGainFullFourIntegral S - lowerGainIdealFourIntegral T ∧
      lowerGainFullFourIntegral S - lowerGainIdealFourIntegral T ≤
        (36 / (1863 / 56000 : ℝ)^2) *
          f075LogTailMass 4 (19/125) (T.epsilon : ℝ) := by
  have he : 0 < (T.epsilon : ℝ) := by exact_mod_cast T.epsilon_pos
  have heh : (T.epsilon : ℝ) ≤ (startCutoff S.start : ℝ) := by
    rw [← hST]
    exact (show (T.epsilon : ℝ) < (startCutoff T.start : ℝ) by
      exact_mod_cast T.epsilon_lt_start).le
  have heq : lowerGainFullFourIntegral S - lowerGainIdealFourIntegral T =
      ∫ t in f075TailDomain 3 (startCutoff S.start : ℝ) (T.epsilon : ℝ),
        lowerGainIdealFourKernel S t := by
    change (∫ t in lowerGainPositiveBox S 4, lowerGainIdealFourKernel S t) -
      (∫ t in logPrimeBox (fun _ : Fin 4 => (T.epsilon : ℝ))
        (fun _ => (startCutoff T.start : ℝ)), lowerGainIdealFourKernel T t) = _
    rw [f089_four_kernel_same_start hST, hST]
    exact f075_full_sub_compact_eq_tail he _ (integrableOn_lowerGainIdealFourKernel S)
      (fun t ht => by simp [lowerGainIdealFourKernel, ht])
  rw [heq]
  obtain ⟨hnonneg, hbound⟩ := f075_four_actual_tail_le S (T.epsilon : ℝ)
  rw [f075_orderedTailIntegral_exact 3 he heh] at hbound
  refine ⟨hnonneg, hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (f075_logTailMass_mono_upper 4 he heh (f089_start_le S)) (by positivity)


/-- The actual original rank-5 gain loses no more than its explicit
logarithmic tail when the common positive cutoff is imposed. -/
theorem f075_five_cutoff_explicit (S T : CompactStart) (hST : T.start = S.start) :
    0 ≤ lowerGainFullFiveIntegral S - lowerGainIdealFiveIntegral T ∧
      lowerGainFullFiveIntegral S - lowerGainIdealFiveIntegral T ≤
        (36 / (1863 / 56000 : ℝ)^2) *
          f075LogTailMass 5 (19/125) (T.epsilon : ℝ) := by
  have he : 0 < (T.epsilon : ℝ) := by exact_mod_cast T.epsilon_pos
  have heh : (T.epsilon : ℝ) ≤ (startCutoff S.start : ℝ) := by
    rw [← hST]
    exact (show (T.epsilon : ℝ) < (startCutoff T.start : ℝ) by
      exact_mod_cast T.epsilon_lt_start).le
  have heq : lowerGainFullFiveIntegral S - lowerGainIdealFiveIntegral T =
      ∫ t in f075TailDomain 4 (startCutoff S.start : ℝ) (T.epsilon : ℝ),
        lowerGainIdealFiveKernel S t := by
    change (∫ t in lowerGainPositiveBox S 5, lowerGainIdealFiveKernel S t) -
      (∫ t in logPrimeBox (fun _ : Fin 5 => (T.epsilon : ℝ))
        (fun _ => (startCutoff T.start : ℝ)), lowerGainIdealFiveKernel T t) = _
    rw [f089_five_kernel_same_start hST, hST]
    exact f075_full_sub_compact_eq_tail he _ (integrableOn_lowerGainIdealFiveKernel S)
      (fun t ht => by simp [lowerGainIdealFiveKernel, ht])
  rw [heq]
  obtain ⟨hnonneg, hbound⟩ := f075_five_actual_tail_le S (T.epsilon : ℝ)
  rw [f075_orderedTailIntegral_exact 4 he heh] at hbound
  refine ⟨hnonneg, hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (f075_logTailMass_mono_upper 5 he heh (f089_start_le S)) (by positivity)


/-- All six real gain cutoffs, with the original 3+1 multiplicities.
The bound depends only on their common positive cutoff. -/
theorem f075_six_actual_cutoff_explicit (Sa Sh Ta Th : CompactStart)
    (ha : Ta.start = Sa.start) (hh : Th.start = Sh.start)
    (heq : Ta.epsilon = Th.epsilon) :
    let L := Real.log ((19/125 : ℝ) / (Ta.epsilon : ℝ))
    let C := (36 / (1863 / 56000 : ℝ)^2)
    let lossA := lowerGainFullThreeIntegral Sa - lowerGainIdealThreeIntegral Ta +
      (lowerGainFullFourIntegral Sa - lowerGainIdealFourIntegral Ta) +
      (lowerGainFullFiveIntegral Sa - lowerGainIdealFiveIntegral Ta)
    let lossH := lowerGainFullThreeIntegral Sh - lowerGainIdealThreeIntegral Th +
      (lowerGainFullFourIntegral Sh - lowerGainIdealFourIntegral Th) +
      (lowerGainFullFiveIntegral Sh - lowerGainIdealFiveIntegral Th)
    0 ≤ 3 * lossA + lossH ∧
      3 * lossA + lossH ≤
        12 * C * (Ta.epsilon : ℝ) * f075LogTailPolynomial 5 L := by
  have he : 0 < (Ta.epsilon : ℝ) := by exact_mod_cast Ta.epsilon_pos
  have heh : (Ta.epsilon : ℝ) ≤ 19/125 :=
    (show (Ta.epsilon : ℝ) < (startCutoff Ta.start : ℝ) by
      exact_mod_cast Ta.epsilon_lt_start).le.trans (f089_start_le Ta)
  have hL : 0 ≤ Real.log ((19/125 : ℝ) / (Ta.epsilon : ℝ)) :=
    Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using heh))
  obtain ⟨a3l,a3u⟩ := f075_three_cutoff_explicit Sa Ta ha
  obtain ⟨a4l,a4u⟩ := f075_four_cutoff_explicit Sa Ta ha
  obtain ⟨a5l,a5u⟩ := f075_five_cutoff_explicit Sa Ta ha
  obtain ⟨h3l,h3u⟩ := f075_three_cutoff_explicit Sh Th hh
  obtain ⟨h4l,h4u⟩ := f075_four_cutoff_explicit Sh Th hh
  obtain ⟨h5l,h5u⟩ := f075_five_cutoff_explicit Sh Th hh
  rw [← heq] at h3u h4u h5u
  unfold f075LogTailMass at a3u a4u a5u h3u h4u h5u
  have hw := f075_six_log_tail_weighted_bound
    (C := 36 / (1863 / 56000 : ℝ)^2) (epsilon := (Ta.epsilon : ℝ))
    (by positivity) he.le hL
  dsimp only
  refine ⟨by linarith only [a3l,a4l,a5l,h3l,h4l,h5l], ?_⟩
  apply le_trans _ hw
  nlinarith only [a3u,a4u,a5u,h3u,h4u,h5u]



/-- The explicit six-gain upper bound in the common-cutoff parameter.
Its argument is the original rational cutoff, not a new mesh size. -/
def f075SixCutoffBudget (epsilon : ℝ) : ℝ :=
  12 * (36 / (1863 / 56000 : ℝ)^2) * epsilon *
    f075LogTailPolynomial 5 (Real.log ((19/125 : ℝ) / epsilon))

theorem f075_sixCutoffBudget_tendsto_zero :
    Tendsto f075SixCutoffBudget (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (f075_logTailPrimitive_tendsto_zero 4
    (h := (19/125 : ℝ)) (by norm_num)).const_mul
      (12 * (36 / (1863 / 56000 : ℝ)^2))
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
  have hu' : 0 < u := hu
  unfold f075SixCutoffBudget
  rw [Real.log_div (by norm_num : (19/125 : ℝ) ≠ 0) hu'.ne']
  ring

/-- The exact pre-existing rational cutoff sequence tends to zero from
above. Positivity is retained in the filter, rather than extending the
tail estimate to nonpositive cutoffs. -/
theorem f075_cutoffStart_tendsto_zero_right (s : LowerStart) :
    Tendsto (fun n : ℕ => ((lowerGainCutoffStart s n).epsilon : ℝ))
      atTop (𝓝[>] (0 : ℝ)) := by
  change Tendsto _ _ (𝓝 (0 : ℝ) ⊓ Filter.principal (Ioi 0))
  apply tendsto_inf.2
  refine ⟨tendsto_lowerGainCutoffStart_epsilon s, ?_⟩
  exact tendsto_principal.2 (Eventually.of_forall
    (fun n => lowerGainCutoffStart_epsilon_pos s n))

/-- One quantitative budget index is chosen before either coarse table.
Every later common cutoff satisfies both the explicit budget and the
actual six-gain approximation on the original ideal domains. -/
theorem exists_f075_explicit_cutoff_index
    (Sa Sh : CompactStart) (eta : ℝ) (heta : 0 < eta) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      let Ta := lowerGainCutoffStart Sa.start n
      let Th := lowerGainCutoffStart Sh.start n
      f075SixCutoffBudget (Ta.epsilon : ℝ) < eta ∧
      |(3 * (lowerGainIdealThreeIntegral Ta + lowerGainIdealFourIntegral Ta +
               lowerGainIdealFiveIntegral Ta) +
             (lowerGainIdealThreeIntegral Th + lowerGainIdealFourIntegral Th +
               lowerGainIdealFiveIntegral Th)) -
        (3 * (lowerGainFullThreeIntegral Sa + lowerGainFullFourIntegral Sa +
               lowerGainFullFiveIntegral Sa) +
             (lowerGainFullThreeIntegral Sh + lowerGainFullFourIntegral Sh +
               lowerGainFullFiveIntegral Sh))| < eta := by
  have ht := f075_sixCutoffBudget_tendsto_zero.comp
    (f075_cutoffStart_tendsto_zero_right Sa.start)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      f075SixCutoffBudget ((lowerGainCutoffStart Sa.start n).epsilon : ℝ) < eta :=
    ht.eventually (gt_mem_nhds heta)
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp hsmall
  refine ⟨n0, ?_⟩
  intro n hn
  let Ta := lowerGainCutoffStart Sa.start n
  let Th := lowerGainCutoffStart Sh.start n
  have hb := hn0 n hn
  obtain ⟨hpos, hbound⟩ := f075_six_actual_cutoff_explicit Sa Sh Ta Th rfl rfl rfl
  change f075SixCutoffBudget (Ta.epsilon : ℝ) < eta at hb
  unfold f075SixCutoffBudget at hb
  dsimp only
  refine ⟨hn0 n hn, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [hbound, hb]
  · linarith only [hpos, heta]


/-- Approximate the six full original-history integrals by one common
finite policy.  Choose the common positive cutoff first, then use the
accepted grouped compact limit with a prescribed rho ceiling. Its arithmetic N limit is
returned unchanged.  No original numerical certificate is assumed or
manufactured by this finite-approximation statement. -/
theorem exists_f075_common_full_limit_with_wall
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (rhoMax : ℝ) (hRhoMax : 0 < rhoMax)
    (eta wallEta : ℝ) (heta : 0 < eta) (hwallEta : 0 < wallEta) :
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
      Ta.start = Sa.start ∧ Th.start = Sh.start ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧ rho ≤ rhoMax ∧
      logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
      logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
      (∃ Nwall : ℕ, 2 ≤ Nwall ∧ ∀ N : ℕ, Nwall ≤ N →
        3 * f075HistoricalMissMass Ta m rho N + f075HistoricalMissMass Th m rho N < wallEta) ∧
      |(3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
              lowerGainFiveIntegral Ta m e rho) +
            (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
              lowerGainFiveIntegral Th m e rho)) -
        (3 * (lowerGainFullThreeIntegral Sa + lowerGainFullFourIntegral Sa +
              lowerGainFullFiveIntegral Sa) +
            (lowerGainFullThreeIntegral Sh + lowerGainFullFourIntegral Sh +
              lowerGainFullFiveIntegral Sh))| < eta ∧
      Tendsto (fun N : ℕ =>
        (3 * (actualLowerStageGain Ta m e rho (417 / 5000) 2 N +
              actualLowerStageGain Ta m e rho (417 / 5000) 3 N +
              actualLowerStageGain Ta m e rho (417 / 5000) 4 N) +
            (actualLowerStageGain Th m e rho (19 / 125) 2 N +
              actualLowerStageGain Th m e rho (19 / 125) 3 N +
              actualLowerStageGain Th m e rho (19 / 125) 4 N)) *
          Real.log (N : ℝ) / singularSeries N)
        (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
        (𝓝 (3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
                  lowerGainFiveIntegral Ta m e rho) +
                (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
                  lowerGainFiveIntegral Th m e rho))) := by
  let Ta : ℕ → CompactStart := fun n => lowerGainCutoffStart Sa.start n
  let Th : ℕ → CompactStart := fun n => lowerGainCutoffStart Sh.start n
  let fullValue : ℝ :=
    3 * (lowerGainFullThreeIntegral Sa + lowerGainFullFourIntegral Sa +
          lowerGainFullFiveIntegral Sa) +
        (lowerGainFullThreeIntegral Sh + lowerGainFullFourIntegral Sh +
          lowerGainFullFiveIntegral Sh)
  obtain ⟨n, hnAll⟩ := exists_f075_explicit_cutoff_index Sa Sh (eta / 2) (by positivity)
  obtain ⟨_, hn⟩ := hnAll n le_rfl
  have hTa : (Ta n).start = .first := hSa
  have hTh : (Th n).start = .second := hSh
  have hepsSmall (s : LowerStart) :
      ((lowerGainCutoffStart s n).epsilon : ℝ) ≤ 1 / 100 := by
    rw [lowerGainCutoffStart_epsilon_real s n]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  obtain ⟨m, e, rho, he, hrho, hrhoMax, hrhoCeiling, hma, hmh, hwall, hcompact, hN⟩ :=
    exists_originalLowerGain_common_compact_limit_below
      (Ta n) (Th n) hTa hTh rhoMax hRhoMax (eta / 2) wallEta (by positivity) hwallEta
  refine ⟨Ta n, Th n, m, e, rho, rfl, rfl, rfl,
    hepsSmall Sa.start, hepsSmall Sh.start,
    he, hrho, hrhoMax, hrhoCeiling, hma, hmh, hwall, ?_, hN⟩
  let finiteValue : ℝ :=
    3 * (lowerGainThreeIntegral (Ta n) m e rho + lowerGainFourIntegral (Ta n) m e rho +
          lowerGainFiveIntegral (Ta n) m e rho) +
        (lowerGainThreeIntegral (Th n) m e rho + lowerGainFourIntegral (Th n) m e rho +
          lowerGainFiveIntegral (Th n) m e rho)
  let compactValue : ℝ :=
    3 * (lowerGainIdealThreeIntegral (Ta n) + lowerGainIdealFourIntegral (Ta n) +
          lowerGainIdealFiveIntegral (Ta n)) +
        (lowerGainIdealThreeIntegral (Th n) + lowerGainIdealFourIntegral (Th n) +
          lowerGainIdealFiveIntegral (Th n))
  change |finiteValue - fullValue| < eta
  change |finiteValue - compactValue| < eta / 2 at hcompact
  change |compactValue - fullValue| < eta / 2 at hn
  calc
    |finiteValue - fullValue| ≤
        |finiteValue - compactValue| + |compactValue - fullValue| :=
      abs_sub_le _ _ _
    _ < eta / 2 + eta / 2 := add_lt_add hcompact hn
    _ = eta := by ring


/-- Backwards-compatible projection; the stronger selector also pays the
historical wall on exactly the same chosen parameters. -/
theorem exists_originalLowerGain_common_full_limit
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (rhoMax : ℝ) (hRhoMax : 0 < rhoMax)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
      Ta.start = Sa.start ∧ Th.start = Sh.start ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧ rho ≤ rhoMax ∧
      logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
      logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
      |(3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
              lowerGainFiveIntegral Ta m e rho) +
            (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
              lowerGainFiveIntegral Th m e rho)) -
        (3 * (lowerGainFullThreeIntegral Sa + lowerGainFullFourIntegral Sa +
              lowerGainFullFiveIntegral Sa) +
            (lowerGainFullThreeIntegral Sh + lowerGainFullFourIntegral Sh +
              lowerGainFullFiveIntegral Sh))| < eta ∧
      Tendsto (fun N : ℕ =>
        (3 * (actualLowerStageGain Ta m e rho (417 / 5000) 2 N +
              actualLowerStageGain Ta m e rho (417 / 5000) 3 N +
              actualLowerStageGain Ta m e rho (417 / 5000) 4 N) +
            (actualLowerStageGain Th m e rho (19 / 125) 2 N +
              actualLowerStageGain Th m e rho (19 / 125) 3 N +
              actualLowerStageGain Th m e rho (19 / 125) 4 N)) *
          Real.log (N : ℝ) / singularSeries N)
        (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
        (𝓝 (3 * (lowerGainThreeIntegral Ta m e rho + lowerGainFourIntegral Ta m e rho +
                  lowerGainFiveIntegral Ta m e rho) +
                (lowerGainThreeIntegral Th m e rho + lowerGainFourIntegral Th m e rho +
                  lowerGainFiveIntegral Th m e rho))) := by
  obtain ⟨Ta, Th, m, e, rho, hTa, hTh, heps, hea, heh, he, hrho,
    hrhoMax, hrhoCeiling, hma, hmh, _hwall, hcompact, hN⟩ :=
    exists_f075_common_full_limit_with_wall Sa Sh hSa hSh rhoMax hRhoMax
      eta eta heta heta
  exact ⟨Ta, Th, m, e, rho, hTa, hTh, heps, hea, heh, he, hrho,
    hrhoMax, hrhoCeiling, hma, hmh, hcompact, hN⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
