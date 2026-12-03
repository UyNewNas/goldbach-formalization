import ImbalancedChen.P5U6ManuscriptAdoptedIntegral
import ImbalancedChen.ActualPrimeIcoCellTestFunctions

/-! Prime-harmonic transport for the F084 adopted integral on the original
physical residual. The arithmetic sum keeps the closed residual gate,
the two prime intervals, and the original table's knot values. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
open OriginalU2CoupledRecurrenceSourceOnly (L continuousOn_L)
open Part5OriginalUpsilon5CausalDictionary (FloorAtom floorAtomSet floorGrid
  floorAtomValue floorStep adoptedH248Floor adoptedH248Numerators measurableSet_floorAtomSet)

private abbrev Form := Point →L[ℝ] ℝ
private def p₀ : Form := ContinuousLinearMap.proj (0 : Fin 2)
private def p₁ : Form := ContinuousLinearMap.proj (1 : Fin 2)
def manuscriptRowForms : Fin 5 → Form := ![-p₀, p₀, -p₁, p₁, p₀ + (5 / 2 : ℝ) • p₁]
def manuscriptRowCaps : Fin 5 → ℝ := ![-a, h, -h, d, 57 / 64 - 2 * a]

theorem manuscriptRowForms_ne_zero (j : Fin 5) : manuscriptRowForms j ≠ 0 := by
  intro hj
  have h0 := congrArg (fun U : Form => U ![1, 0]) hj
  have h1 := congrArg (fun U : Form => U ![0, 1]) hj
  fin_cases j <;> norm_num [manuscriptRowForms, p₀, p₁] at *

theorem manuscriptAdoptedDomain_le_rowCaps {x : Point} (hx : x ∈ manuscriptAdoptedDomain) :
    ∀ j, manuscriptRowForms j x ≤ manuscriptRowCaps j := by
  have ht := mem_manuscriptAdoptedDomain_iff.mp hx
  have hc := mem_currentChenUpsilon6LogRectangle.mp ht.1
  intro j
  fin_cases j
  · simpa [manuscriptRowForms, manuscriptRowCaps, p₀, a] using hc.1
  · simpa [manuscriptRowForms, manuscriptRowCaps, p₀, h] using hc.2.1.le
  · simpa [manuscriptRowForms, manuscriptRowCaps, p₁, h] using hc.2.2.1
  · simpa [manuscriptRowForms, manuscriptRowCaps, p₁, d] using hc.2.2.2.le
  · simpa [manuscriptRowForms, manuscriptRowCaps, p₀, p₁] using ht.2

theorem manuscriptAdoptedDomain_of_lt_rowCaps {x : Point}
    (hx : ∀ j, manuscriptRowForms j x < manuscriptRowCaps j) : x ∈ manuscriptAdoptedDomain := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  change -x 0 < -a at h0
  change x 0 < h at h1
  change -x 1 < -h at h2
  change x 1 < d at h3
  change x 0 + (5 / 2) * x 1 < 57 / 64 - 2 * a at h4
  exact mem_manuscriptAdoptedDomain_iff.mpr
    ⟨mem_currentChenUpsilon6LogRectangle.mpr ⟨(neg_lt_neg_iff.mp h0).le, h1, (neg_lt_neg_iff.mp h2).le, h3⟩, h4.le⟩

theorem manuscriptAdoptedDomain_subset_bandCube :
    manuscriptAdoptedDomain ⊆ logPrimeBox (fun _ : Fin 2 => a) (fun _ => d) := by
  intro x hx
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx.1
  apply mem_logPrimeBox.mpr
  intro i
  fin_cases i
  · exact ⟨hc.1, hc.2.1.trans (by norm_num [h, d])⟩
  · exact ⟨(by norm_num [a, h] : a ≤ h).trans hc.2.2.1, hc.2.2.2⟩

private def cappedResidual (x : Point) : ℝ :=
  max (2 * a) (min (1 / 2 - x 1 / 2 - x 0) (57 / 64 - 5 / 2 * x 1 - x 0))

private theorem continuous_cappedResidual : Continuous cappedResidual := by
  unfold cappedResidual
  fun_prop

private theorem cappedResidual_pos (x : Point) : 0 < cappedResidual x :=
  (by norm_num [a] : 0 < 2 * a).trans_le (le_max_left _ _)

private theorem cappedResidual_eq {x : Point} (hx : x ∈ manuscriptAdoptedDomain) :
    cappedResidual x = residual x := by
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx.1
  unfold cappedResidual
  rw [← residual_eq_min_of_sixth hc.1 hc.2.2.1, max_eq_right]
  exact (le_div_iff₀ (by norm_num [a] : 0 < a)).mp hx.2

private def ordinaryTest (x : Point) : ℝ :=
  4 * L (cappedResidual x / a) / cappedResidual x

private def correctionTest (x : Point) : ℝ := 4 / cappedResidual x

private theorem continuous_ordinaryTest : Continuous ordinaryTest := by
  unfold ordinaryTest
  have hL : Continuous (fun x : Point => L (cappedResidual x / a)) :=
    continuousOn_L.comp_continuous (continuous_cappedResidual.div_const _)
      (fun x => (le_div_iff₀ (by norm_num [a] : 0 < a)).mpr (le_max_left _ _))
  exact (continuous_const.mul hL).div continuous_cappedResidual (fun x => (cappedResidual_pos x).ne')

private theorem continuous_correctionTest : Continuous correctionTest :=
  continuous_const.div continuous_cappedResidual (fun x => (cappedResidual_pos x).ne')

private def primeTest (N : ℕ) (R : Set Point) (f : Point → ℝ) : ℝ :=
  actualPrimeBoxTestSum N (fun _ => a) (fun _ => d) (R.indicator f)

private theorem tendsto_box_add_gates {n : ℕ} (extra : Fin n → Form) (caps : Fin n → ℝ)
    (hne : ∀ i, extra i ≠ 0) (R : Set Point) (hm : MeasurableSet R)
    (hlo : ∀ x, x ∈ manuscriptAdoptedDomain → (∀ i, extra i x < caps i) → x ∈ R)
    (hhi : ∀ x ∈ R, x ∈ manuscriptAdoptedDomain ∧ (∀ i, extra i x ≤ caps i))
    (f : Point → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => primeTest N R f) atTop
      (𝓝 (∫ x in R, f x * ∏ i : Fin 2, 1 / x i)) := by
  have hn : ∀ i, Fin.append manuscriptRowForms extra i ≠ 0 := by
    rw [Fin.forall_fin_add]
    simpa only [Fin.append_left, Fin.append_right] using ⟨manuscriptRowForms_ne_zero, hne⟩
  have houter : R ⊆ logPrimeBox (fun _ : Fin 2 => a) (fun _ => d) :=
    fun x hx => manuscriptAdoptedDomain_subset_bandCube (hhi x hx).1
  have hlim := tendsto_actualPrimeBoxTestSum_cube_affineSandwich
    (by norm_num [a] : 0 < a) (by norm_num [a, d] : a < d)
    (Fin.append manuscriptRowForms extra) (Fin.append manuscriptRowCaps caps) hn R hm ?_ ?_ f hf.continuousOn
  · simpa only [primeTest, inter_eq_right.mpr houter] using hlim
  · intro x hx
    change (∀ i, Fin.append manuscriptRowForms extra i x < Fin.append manuscriptRowCaps caps i) at hx
    rw [Fin.forall_fin_add] at hx
    simp only [Fin.append_left, Fin.append_right] at hx
    exact hlo x (manuscriptAdoptedDomain_of_lt_rowCaps hx.1) hx.2
  · intro x hx
    rw [Fin.forall_fin_add]
    simpa only [Fin.append_left, Fin.append_right] using
      ⟨manuscriptAdoptedDomain_le_rowCaps (hhi x hx).1, (hhi x hx).2⟩

private theorem tendsto_manuscriptOrdinaryHarmonic :
    Tendsto (fun N : ℕ => primeTest N manuscriptAdoptedDomain ordinaryTest) atTop
      (𝓝 (∫ x in manuscriptAdoptedDomain, L (argument x) * manuscriptWeight x)) := by
  have hlim := tendsto_box_add_gates (Fin.elim0 : Fin 0 → Form) Fin.elim0
    (fun i => Fin.elim0 i) manuscriptAdoptedDomain measurableSet_manuscriptAdoptedDomain
    (fun _ hx _ => hx) (fun _ hx => ⟨hx, fun i => Fin.elim0 i⟩) ordinaryTest continuous_ordinaryTest
  convert hlim using 2
  apply setIntegral_congr_fun measurableSet_manuscriptAdoptedDomain
  intro x hx
  unfold ordinaryTest manuscriptWeight argument
  dsimp only
  rw [Fin.prod_univ_two, cappedResidual_eq hx]
  ring

private def branchSet (b : Bool) : Set Point :=
  if b then {x | x 1 < VariableEnvelope.mu} else {x | VariableEnvelope.mu ≤ x 1}

private theorem measurableSet_branchSet (b : Bool) : MeasurableSet (branchSet b) := by
  cases b
  · exact (isClosed_le continuous_const (continuous_apply 1)).measurableSet
  · exact (isOpen_lt (continuous_apply 1) continuous_const).measurableSet

private def branchForm (b : Bool) : Form := if b then p₁ else -p₁
private def branchCap (b : Bool) : ℝ := if b then VariableEnvelope.mu else -VariableEnvelope.mu
private def residualForm (b : Bool) : Form := p₀ + (if b then (1 / 2 : ℝ) else 5 / 2) • p₁
private def residualCap (b : Bool) : ℝ := if b then 1 / 2 else 57 / 64

private theorem branchForm_ne (b : Bool) : branchForm b ≠ 0 := by
  intro hb
  have he := congrArg (fun U : Form => U ![0, 1]) hb
  cases b <;> norm_num [branchForm, p₁] at he

private theorem residualForm_ne (b : Bool) : residualForm b ≠ 0 := by
  intro hb
  have he := congrArg (fun U : Form => U ![1, 0]) hb
  cases b <;> norm_num [residualForm, p₀, p₁] at he

private theorem mem_branch_of_lt {b : Bool} {x : Point}
    (hx : branchForm b x < branchCap b) : x ∈ branchSet b := by
  cases b
  · exact (by simpa [branchForm, branchCap, p₁] using hx : VariableEnvelope.mu < x 1).le
  · simpa [branchSet, branchForm, branchCap, p₁] using hx

private theorem branch_le_of_mem {b : Bool} {x : Point} (hx : x ∈ branchSet b) :
    branchForm b x ≤ branchCap b := by
  cases b
  · simpa [branchForm, branchCap, p₁] using (show VariableEnvelope.mu ≤ x 1 from hx)
  · simpa [branchForm, branchCap, p₁] using (show x 1 < VariableEnvelope.mu from hx).le

private theorem residual_eq_branch {b : Bool} {x : Point} (hx : x ∈ manuscriptAdoptedDomain)
    (hb : x ∈ branchSet b) : residual x = residualCap b - residualForm b x := by
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx.1
  unfold residual
  rw [physicalLevel_eq_v_of_sixth hc.1 hc.2.2.1]
  cases b
  · rw [VariableEnvelope.v_eq_C (show VariableEnvelope.mu ≤ x 1 from hb)]
    simp [residualCap, residualForm, p₀, p₁, VariableEnvelope.C]
    ring
  · rw [VariableEnvelope.v_eq_A (show x 1 < VariableEnvelope.mu from hb).le]
    simp [residualCap, residualForm, p₀, p₁, VariableEnvelope.A]
    ring

private def atomDomain (q : FloorAtom) : Set Point :=
  manuscriptAdoptedDomain ∩ argument ⁻¹' floorAtomSet q

private theorem measurableSet_atomDomain (q : FloorAtom) : MeasurableSet (atomDomain q) := by
  have he : atomDomain q = manuscriptAdoptedDomain ∩
      (fun x => cappedResidual x / a) ⁻¹' floorAtomSet q := by
    ext x
    constructor <;> rintro ⟨hx, hq⟩ <;> refine ⟨hx, ?_⟩
    · simpa [cappedResidual_eq hx, argument] using hq
    · simpa [argument, ← cappedResidual_eq hx] using hq
  rw [he]
  exact measurableSet_manuscriptAdoptedDomain.inter
    ((measurableSet_floorAtomSet q).preimage (continuous_cappedResidual.div_const _).measurable)

private def atomLower : FloorAtom → ℝ
  | Sum.inl i => floorGrid i.val
  | Sum.inr j => floorGrid j.val

private def atomUpper : FloorAtom → ℝ
  | Sum.inl i => floorGrid (i.val + 1)
  | Sum.inr j => floorGrid j.val

private def atomForms (b : Bool) : Fin 3 → Form :=
  ![branchForm b, residualForm b, -residualForm b]

private def atomCaps (b : Bool) (q : FloorAtom) : Fin 3 → ℝ :=
  ![branchCap b, residualCap b - a * atomLower q, a * atomUpper q - residualCap b]

private theorem atomForms_ne (b : Bool) (i : Fin 3) : atomForms b i ≠ 0 := by
  fin_cases i
  · exact branchForm_ne b
  · exact residualForm_ne b
  · exact neg_ne_zero.mpr (residualForm_ne b)

private theorem atom_bounds_of_mem {q : FloorAtom} {s : ℝ} (hs : s ∈ floorAtomSet q) :
    atomLower q ≤ s ∧ s ≤ atomUpper q := by
  cases q with
  | inl i => exact ⟨hs.2.1.le, hs.2.2.le⟩
  | inr j =>
    have he : s = floorGrid j.val := hs.2
    exact ⟨he.ge, he.le⟩

private theorem mem_atom_of_bounds {q : FloorAtom} {s : ℝ} (hs : s ∈ Icc (2 : ℝ) 5)
    (hl : atomLower q < s) (hu : s < atomUpper q) : s ∈ floorAtomSet q := by
  cases q with
  | inl i => exact ⟨hs, hl, hu⟩
  | inr j => exact (lt_asymm hl hu).elim

private theorem strict_atom_forms_mem {b : Bool} {q : FloorAtom} {x : Point}
    (hx : x ∈ manuscriptAdoptedDomain) (hf : ∀ i, atomForms b i x < atomCaps b q i) :
    x ∈ atomDomain q ∩ branchSet b := by
  have hb := mem_branch_of_lt (show branchForm b x < branchCap b from hf 0)
  have ha : 0 < a := by norm_num [a]
  refine ⟨⟨hx, mem_atom_of_bounds (manuscriptAdoptedDomain_argument_mem hx) ?_ ?_⟩, hb⟩
  · have h1 : residualForm b x < residualCap b - a * atomLower q := hf 1
    unfold argument
    rw [lt_div_iff₀ ha, residual_eq_branch hx hb]
    linarith only [h1]
  · have h2 : -(residualForm b x) < a * atomUpper q - residualCap b := hf 2
    unfold argument
    rw [div_lt_iff₀ ha, residual_eq_branch hx hb]
    linarith only [h2]

private theorem atom_forms_le_of_mem {b : Bool} {q : FloorAtom} {x : Point}
    (hx : x ∈ atomDomain q ∩ branchSet b) : ∀ i, atomForms b i x ≤ atomCaps b q i := by
  have ha : 0 < a := by norm_num [a]
  have hb := branch_le_of_mem hx.2
  obtain ⟨hl, hu⟩ := atom_bounds_of_mem hx.1.2
  unfold argument at hl hu
  rw [le_div_iff₀ ha, residual_eq_branch hx.1.1 hx.2] at hl
  rw [div_le_iff₀ ha, residual_eq_branch hx.1.1 hx.2] at hu
  intro i
  fin_cases i
  · exact hb
  · change residualForm b x ≤ residualCap b - a * atomLower q
    linarith only [hl]
  · change -(residualForm b x) ≤ a * atomUpper q - residualCap b
    linarith only [hu]

private theorem tendsto_atom_branch (b : Bool) (q : FloorAtom) :
    Tendsto (fun N : ℕ => primeTest N (atomDomain q ∩ branchSet b) correctionTest) atTop
      (𝓝 (∫ x in atomDomain q ∩ branchSet b, manuscriptWeight x)) := by
  have hm := (measurableSet_atomDomain q).inter (measurableSet_branchSet b)
  have hlim := tendsto_box_add_gates (atomForms b) (atomCaps b q) (atomForms_ne b)
    (atomDomain q ∩ branchSet b) hm (fun _ hx hstrict => strict_atom_forms_mem hx hstrict)
    (fun _ hx => ⟨hx.1.1, atom_forms_le_of_mem hx⟩) correctionTest continuous_correctionTest
  convert hlim using 2
  apply setIntegral_congr_fun hm
  intro x hx
  unfold correctionTest manuscriptWeight
  dsimp only
  rw [Fin.prod_univ_two, cappedResidual_eq hx.1.1]
  ring

private theorem integrableOn_weight :
    IntegrableOn manuscriptWeight manuscriptAdoptedDomain := by
  let K : Set Point := Icc (fun _ => a) (fun _ => d)
  have hsub : manuscriptAdoptedDomain ⊆ K := by
    intro x hx
    have hbox := mem_logPrimeBox.mp (manuscriptAdoptedDomain_subset_bandCube hx)
    exact ⟨fun i => (hbox i).1, fun i => (hbox i).2.le⟩
  have hrecip (i : Fin 2) : ContinuousOn (fun x : Point => 1 / x i) K :=
    continuousOn_const.div (continuous_apply i).continuousOn fun x hx =>
      ((by norm_num [a] : 0 < a).trans_le (hx.1 i)).ne'
  have hcon := (continuous_correctionTest.continuousOn.mul ((hrecip 0).mul (hrecip 1))
    ).integrableOn_compact (μ := volume) (K := K) isCompact_Icc
  apply (hcon.mono_set hsub).congr_fun _ measurableSet_manuscriptAdoptedDomain
  intro x hx
  unfold manuscriptWeight correctionTest
  simp only [Pi.mul_apply]
  rw [cappedResidual_eq hx]
  ring

private theorem primeTest_split_branches (N : ℕ) (R : Set Point) (f : Point → ℝ) :
    primeTest N R f =
      primeTest N (R ∩ branchSet true) f + primeTest N (R ∩ branchSet false) f := by
  classical
  unfold primeTest actualPrimeBoxTestSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  let x := actualPrimeTupleLog N p
  change _ * R.indicator f x =
    _ * (R ∩ branchSet true).indicator f x + _ * (R ∩ branchSet false).indicator f x
  by_cases hR : x ∈ R <;> by_cases hb : x 1 < VariableEnvelope.mu <;> simp [branchSet, hR, hb, le_of_not_gt]

private theorem tendsto_atom (q : FloorAtom) :
    Tendsto (fun N : ℕ => primeTest N (atomDomain q) correctionTest) atTop
      (𝓝 (∫ x in atomDomain q, manuscriptWeight x)) := by
  let A := atomDomain q ∩ branchSet true
  let B := atomDomain q ∩ branchSet false
  have hu : atomDomain q = A ∪ B := by
    ext x
    by_cases hb : x 1 < VariableEnvelope.mu <;> simp [A, B, branchSet, hb, le_of_not_gt]
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_le_of_gt (show x 1 < VariableEnvelope.mu from hx.2)) hy.2
  have hi : (∫ x in atomDomain q, manuscriptWeight x) =
      (∫ x in A, manuscriptWeight x) + ∫ x in B, manuscriptWeight x := by
    conv_lhs => rw [hu]
    apply setIntegral_union hd ((measurableSet_atomDomain q).inter (measurableSet_branchSet false))
    · exact integrableOn_weight.mono_set fun _ hx => hx.1.1
    · exact integrableOn_weight.mono_set fun _ hx => hx.1.1
  have hlim := (tendsto_atom_branch true q).add (tendsto_atom_branch false q)
  rw [hi]
  convert hlim using 1
  exact funext fun N => primeTest_split_branches N (atomDomain q) correctionTest

/-- Actual reciprocal-prime sum over the literal half-open sixth rectangle
and its closed residual gate. The summand uses the installed H248 floor. -/
def manuscriptPrimeHarmonic (N : ℕ) : ℝ :=
  primeTest N manuscriptAdoptedDomain (fun x =>
    4 * (L (argument x) + adoptedH248Floor (argument x)) / residual x)

private theorem test_split_atoms (x : Point) :
    manuscriptAdoptedDomain.indicator
      (fun y => 4 * (L (argument y) + adoptedH248Floor (argument y)) / residual y) x =
      manuscriptAdoptedDomain.indicator ordinaryTest x +
        ∑ q : FloorAtom, floorAtomValue adoptedH248Numerators q *
          (atomDomain q).indicator correctionTest x := by
  classical
  by_cases hx : x ∈ manuscriptAdoptedDomain
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    have hfloor : ∀ q : FloorAtom,
        (floorAtomSet q).indicator (fun _ => floorAtomValue adoptedH248Numerators q) (argument x) *
          correctionTest x =
        floorAtomValue adoptedH248Numerators q * (atomDomain q).indicator correctionTest x := by
      intro q
      by_cases hq : argument x ∈ floorAtomSet q <;> simp [hq, hx, atomDomain]
    rw [← Finset.sum_congr rfl (fun q _ => hfloor q), ← Finset.sum_mul,
      ← show adoptedH248Floor (argument x) =
        ∑ q : FloorAtom,
          (floorAtomSet q).indicator (fun _ => floorAtomValue adoptedH248Numerators q) (argument x)
        from rfl]
    unfold ordinaryTest correctionTest
    rw [cappedResidual_eq hx]
    change 4 * (L (argument x) + adoptedH248Floor (argument x)) / residual x = _
    unfold argument
    ring
  · have hq (q : FloorAtom) : x ∉ atomDomain q := fun hq => hx hq.1
    simp [hx, hq]

private theorem manuscriptPrimeHarmonic_eq (N : ℕ) :
    manuscriptPrimeHarmonic N = primeTest N manuscriptAdoptedDomain ordinaryTest +
      ∑ q : FloorAtom, floorAtomValue adoptedH248Numerators q *
        primeTest N (atomDomain q) correctionTest := by
  classical
  unfold manuscriptPrimeHarmonic primeTest actualPrimeBoxTestSum
  simp_rw [test_split_atoms]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- The actual arithmetic harmonic sum converges to the original F084
adopted integral. The floor knots are kept on the finite side. -/
theorem tendsto_manuscriptPrimeHarmonic :
    Tendsto manuscriptPrimeHarmonic atTop (𝓝 manuscriptAdoptedIntegral) := by
  rw [manuscriptAdoptedIntegral_eq_floor_sum]
  have hcor : Tendsto (fun N : ℕ => ∑ q : FloorAtom, floorAtomValue adoptedH248Numerators q *
      primeTest N (atomDomain q) correctionTest) atTop
      (𝓝 (∑ q : FloorAtom, floorAtomValue adoptedH248Numerators q *
        ∫ x in atomDomain q, manuscriptWeight x)) :=
    tendsto_finsetSum _ (fun q _ => (tendsto_atom q).const_mul _)
  have hfun := funext manuscriptPrimeHarmonic_eq
  rw [hfun]
  exact tendsto_manuscriptOrdinaryHarmonic.add hcor

/-- The actual pairs use the two disjoint prime intervals and the manuscript
cutoff on their logarithmic coordinates. -/
def manuscriptPrimePairs (N : ℕ) : Finset (Fin 2 → ℕ) :=
  (actualPrimeBoxTuples N ![a, h] ![h, d]).filter
    (fun p => 2 ≤ argument (actualPrimeTupleLog N p))

theorem mem_manuscriptPrimePairs_iff {N : ℕ} (hN : 1 < N) {p : Fin 2 → ℕ} :
    p ∈ manuscriptPrimePairs N ↔
      (∀ i, (p i).Prime ∧ ¬p i ∣ N) ∧ actualPrimeTupleLog N p ∈ manuscriptAdoptedDomain := by
  unfold manuscriptPrimePairs
  rw [Finset.mem_filter, mem_actualPrimeBoxTuples_log_iff hN]
  change (_ ∧ _ ) ∧ _ ↔ _ ∧
    (actualPrimeTupleLog N p ∈ currentChenUpsilon6LogRectangle ∧ _)
  exact and_assoc

theorem manuscriptPrimeHarmonic_eq_totient_sum {N : ℕ} (hN : 1 < N) :
    manuscriptPrimeHarmonic N =
      ∑ p ∈ manuscriptPrimePairs N,
        let x := actualPrimeTupleLog N p
        (4 * (L (argument x) + adoptedH248Floor (argument x)) / residual x) /
          (Nat.totient (p 0 * p 1) : ℝ) := by
  classical
  have hsub : manuscriptPrimePairs N ⊆
      actualPrimeBoxTuples N (fun _ : Fin 2 => a) (fun _ => d) := by
    intro p hp
    obtain ⟨hp, hx⟩ := (mem_manuscriptPrimePairs_iff hN).mp hp
    exact (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr ⟨hp, manuscriptAdoptedDomain_subset_bandCube hx⟩
  unfold manuscriptPrimeHarmonic primeTest actualPrimeBoxTestSum
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro p hp
    have hx := ((mem_manuscriptPrimePairs_iff hN).mp hp).2
    have hcoords := mem_currentChenUpsilon6LogRectangle.mp hx.1
    have hne : p 0 ≠ p 1 := by
      intro he
      have hx' : actualPrimeTupleLog N p 0 = actualPrimeTupleLog N p 1 :=
        congrArg (fun q : ℕ => Real.log (q : ℝ) / Real.log (N : ℝ)) he
      exact (lt_irrefl _ (hx' ▸ hcoords.2.1.trans_le hcoords.2.2.1))
    have hinj : Function.Injective p := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne hij).elim
      · exact (hne hij.symm).elim
      · rfl
    rw [indicator_of_mem hx, ← actualPrimeBoxTuple_reciprocalTotient (hsub hp) hinj,
      Fin.prod_univ_two]
    simp only [div_eq_mul_inv, one_mul, mul_comm]
  · intro p hp hn
    rw [indicator_of_notMem, mul_zero]
    intro hx
    exact hn ((mem_manuscriptPrimePairs_iff hN).mpr
      ⟨((mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp).1, hx⟩)

private def toPrimePair : (Fin 2 → ℕ) ↪ ℕ × ℕ where
  toFun p := (p 0, p 1)
  inj' := by
    intro p q he
    funext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he

private theorem manuscriptPrimePairs_subset_selector {N : ℕ} (hN : 1 < N)
    {p : Fin 2 → ℕ} (hp : p ∈ manuscriptPrimePairs N) :
    toPrimePair p ∈ chenY6PrimeSelector N
      ((N : ℝ) ^ a) ((N : ℝ) ^ h) ((N : ℝ) ^ d) := by
  have ht := mem_actualPrimeBoxTuples_iff.mp (Finset.mem_filter.mp hp).1
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hD : (N : ℝ) ^ d < N := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hNr (by norm_num [d] : d < 1)
  have hh : (N : ℝ) ^ h < N :=
    (Real.rpow_lt_rpow_of_exponent_lt hNr (by norm_num [h, d] : h < d)).trans hD
  have hcarrier (i : Fin 2) (hi : p i < N) : p i ∈ chenAdditivePrimeCarrier N :=
    mem_chenAdditivePrimeCarrier.mpr
      ⟨hi, (ht i).1, (ht i).1.coprime_iff_not_dvd.mpr (ht i).2.1⟩
  unfold chenY6PrimeSelector
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr
    ⟨hcarrier 0 (by exact_mod_cast (ht 0).2.2.2.trans hh),
      hcarrier 1 (by exact_mod_cast (ht 1).2.2.2.trans hD)⟩,
    (ht 0).2.2.1, (ht 0).2.2.2, (ht 1).2.2.1, (ht 1).2.2.2⟩

/-- The same cutoff-selected pairs embed in the actual sixth positive
count, with the original mask applied to each literal pair. -/
theorem manuscriptPrimePairs_quotient_count_le_Upsilon6 {N : ℕ} (hN : 1 < N)
    (E : ℕ × ℕ → Prop) :
    (∑ p ∈ (manuscriptPrimePairs N).filter (fun p => ¬ E (p 0, p 1)),
      ((chenSiftedQuotientPrimeSource N (p 0 * p 1) ((N : ℝ) ^ a)).card : ℝ)) ≤
        currentChenUpsilon6 N E := by
  classical
  let T := (manuscriptPrimePairs N).filter (fun p => ¬ E (p 0, p 1))
  have hsub : T.map toPrimePair ⊆ (chenY6PrimeSelector N
      ((N : ℝ) ^ a) ((N : ℝ) ^ h) ((N : ℝ) ^ d)).filter (fun t => ¬ E t) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hp, hmask⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨manuscriptPrimePairs_subset_selector hN hp, hmask⟩
  rw [currentChenUpsilon6_eq_siftedQuotientPrimeSource]
  calc
    _ = ∑ t ∈ T.map toPrimePair,
        ((chenSiftedQuotientPrimeSource N (t.1 * t.2) ((N : ℝ) ^ a)).card : ℝ) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)

end

end ImbalancedChen.P5U6CausalLevelGeometry
