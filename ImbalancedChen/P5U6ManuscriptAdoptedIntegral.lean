import ImbalancedChen.P5U6OriginalOrdinaryKernelBound
import ImbalancedChen.Part5OriginalUpsilon5FloorKernel

/-! The F084 sixth-pair integral with the deployed H248 lookup at the
manuscript physical residual. The lookup's arithmetic license is separate. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

open Set MeasureTheory
open scoped BigOperators
open OriginalU2CoupledRecurrenceSourceOnly (L continuousOn_L)
open Part5OriginalUpsilon5CausalDictionary (adoptedH248Floor adoptedH248Numerators
  floorStep FloorAtom floorAtomSet floorAtomValue measurableSet_floorAtomSet)

noncomputable section

/-- The first candidate wins throughout the enhanced part of the original
sixth rectangle, so the cap reduces to the same single-prefix cap on both
sides of the switch. -/
theorem physicalLevel_eq_v_of_sixth {u t : ℝ} (hu : a ≤ u) (ht : h ≤ t) :
    physicalLevel u t = VariableEnvelope.v t := by
  by_cases hm : t < VariableEnvelope.mu
  · rw [physicalLevel, if_pos hm, max_eq_left]
    rw [VariableEnvelope.v_eq_A hm.le]
    apply max_le
    · rw [VariableEnvelope.v_eq_min]
      apply (min_le_right _ _).trans
      norm_num [VariableEnvelope.C, VariableEnvelope.A, a, h] at hu ht ⊢
      linarith only [hu, ht]
    · norm_num [VariableEnvelope.A, VariableEnvelope.B, VariableEnvelope.cap, a, h] at ht ⊢
      linarith only [ht]
  · exact if_neg hm

private def affineResidual (x : Point) : ℝ :=
  min (1 / 2 - x 1 / 2 - x 0) (57 / 64 - 5 / 2 * x 1 - x 0)

private theorem continuous_affineResidual : Continuous affineResidual := by
  unfold affineResidual
  fun_prop

/-- The two affine planes give the original residual throughout the closed
sixth rectangle, including the cap switch. -/
theorem residual_eq_min_of_sixth {x : Point} (hu : a ≤ x 0) (ht : h ≤ x 1) :
    residual x = min (1 / 2 - x 1 / 2 - x 0) (57 / 64 - 5 / 2 * x 1 - x 0) := by
  unfold residual
  rw [physicalLevel_eq_v_of_sixth hu ht, VariableEnvelope.v_eq_min]
  calc
    _ = min (VariableEnvelope.A (x 1) - x 0 - x 1)
        (VariableEnvelope.C (x 1) - x 0 - x 1) := by simp only [min_sub_sub_right]
    _ = _ := by
      congr 1 <;> simp only [VariableEnvelope.A, VariableEnvelope.C] <;> ring

/-- Full original sixth rectangle with its actual cutoff-square guard. -/
def manuscriptAdoptedDomain : Set Point :=
  currentChenUpsilon6LogRectangle ∩ {x | 2 ≤ argument x}

def manuscriptWeight (x : Point) : ℝ := 4 / (residual x * x 0 * x 1)

/-- The installed lower table is evaluated at the actual residual argument. -/
def manuscriptAdoptedKernel (x : Point) : ℝ :=
  4 * (L (argument x) + adoptedH248Floor (argument x)) / (residual x * x 0 * x 1)

def manuscriptAdoptedIntegral : ℝ :=
  ∫ x in manuscriptAdoptedDomain, manuscriptAdoptedKernel x

/-- The left walls of the half-open arithmetic rectangle have no effect
on the strict manuscript integral. -/
theorem manuscriptAdoptedIntegral_eq_strict :
    manuscriptAdoptedIntegral =
      ∫ x in {x : Point | a < x 0 ∧ x 0 < h ∧ h < x 1 ∧ x 1 < d ∧ 2 ≤ argument x},
        manuscriptAdoptedKernel x := by
  unfold manuscriptAdoptedIntegral
  apply setIntegral_congr_set
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure ℝ)) 0 a,
    Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure ℝ)) 1 h] with x hu ht
  apply propext
  change x ∈ currentChenUpsilon6LogRectangle ∧ 2 ≤ argument x ↔ _
  rw [mem_currentChenUpsilon6LogRectangle]
  constructor
  · rintro ⟨⟨ha, huh, hh, htd⟩, hs⟩
    exact ⟨lt_of_le_of_ne ha (Ne.symm hu), huh, lt_of_le_of_ne hh (Ne.symm ht), htd, hs⟩
  · rintro ⟨ha, huh, hh, htd, hs⟩
    exact ⟨⟨ha.le, huh, hh.le, htd⟩, hs⟩

theorem manuscriptAdoptedDomain_argument_mem {x : Point} (hx : x ∈ manuscriptAdoptedDomain) :
    argument x ∈ Icc (2 : ℝ) 5 := by
  refine ⟨hx.2, ?_⟩
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx.1
  unfold argument
  rw [div_le_iff₀ (by norm_num [a] : 0 < a), residual_eq_min_of_sixth hc.1 hc.2.2.1]
  apply (min_le_left _ _).trans
  dsimp [a]
  linarith only [hc.1, hc.2.2.1]

private def compactDomain : Set Point :=
  Icc ![a, h] ![h, d] ∩ {x | 2 ≤ affineResidual x / a}

private theorem measurableSet_rectangle : MeasurableSet currentChenUpsilon6LogRectangle :=
  measurableSet_logPrimeBox _ _

theorem measurableSet_manuscriptAdoptedDomain : MeasurableSet manuscriptAdoptedDomain := by
  have he : manuscriptAdoptedDomain =
      currentChenUpsilon6LogRectangle ∩ {x | 2 ≤ affineResidual x / a} := by
    ext x
    constructor <;> rintro ⟨hx, hs⟩ <;> refine ⟨hx, ?_⟩
    all_goals
      have hc := mem_currentChenUpsilon6LogRectangle.mp hx
      have hr := residual_eq_min_of_sixth (x := x) hc.1 hc.2.2.1
      simpa only [argument, hr, affineResidual, mem_ofPred_eq] using hs
  rw [he]
  exact measurableSet_rectangle.inter
    (isClosed_le continuous_const (continuous_affineResidual.div_const _)).measurableSet

private theorem manuscriptAdoptedDomain_subset_compact : manuscriptAdoptedDomain ⊆ compactDomain := by
  rintro x ⟨hx, hs⟩
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hc.1
    · exact hc.2.2.1
  · intro i
    fin_cases i
    · exact hc.2.1.le
    · exact hc.2.2.2.le
  · simpa only [argument, residual_eq_min_of_sixth (x := x) hc.1 hc.2.2.1,
      affineResidual, mem_ofPred_eq] using hs

private theorem compact_compactDomain : IsCompact compactDomain :=
  isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_affineResidual.div_const _))

private theorem residual_eq_affine {x : Point} (hx : x ∈ manuscriptAdoptedDomain) :
    residual x = affineResidual x := by
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx.1
  exact residual_eq_min_of_sixth hc.1 hc.2.2.1

private def affineWeight (x : Point) : ℝ := 4 / (affineResidual x * x 0 * x 1)

private theorem continuousOn_affineWeight : ContinuousOn affineWeight compactDomain := by
  apply continuousOn_const.div
    ((continuous_affineResidual.mul (continuous_apply 0)).mul (continuous_apply 1)).continuousOn
  intro x hx
  have ha : 0 < a := by norm_num [a]
  have hr : 0 < affineResidual x := (mul_pos (by norm_num) ha).trans_le ((le_div_iff₀ ha).mp hx.2)
  have hu : 0 < x 0 := ha.trans_le (hx.1.1 0)
  have ht : 0 < x 1 := (by norm_num [h] : 0 < h).trans_le (hx.1.1 1)
  exact (mul_pos (mul_pos hr hu) ht).ne'

private theorem integrableOn_manuscriptWeight :
    IntegrableOn manuscriptWeight manuscriptAdoptedDomain := by
  apply ((continuousOn_affineWeight.integrableOn_compact compact_compactDomain).mono_set
    manuscriptAdoptedDomain_subset_compact).congr_fun _ measurableSet_manuscriptAdoptedDomain
  intro x hx
  simp only [affineWeight, manuscriptWeight, residual_eq_affine hx]

private theorem integrableOn_ord :
    IntegrableOn (fun x => L (argument x) * manuscriptWeight x) manuscriptAdoptedDomain := by
  have hc : ContinuousOn (fun x => L (affineResidual x / a)) compactDomain :=
    continuousOn_L.comp (continuous_affineResidual.div_const _).continuousOn (fun _ hx => hx.2)
  apply (((hc.mul continuousOn_affineWeight).integrableOn_compact compact_compactDomain).mono_set
    manuscriptAdoptedDomain_subset_compact).congr_fun _ measurableSet_manuscriptAdoptedDomain
  intro x hx
  simp only [Pi.mul_apply, affineWeight, manuscriptWeight, argument, residual_eq_affine hx]

private theorem measurableSet_atom_on_domain (b : FloorAtom) :
    MeasurableSet (manuscriptAdoptedDomain ∩ argument ⁻¹' floorAtomSet b) := by
  have he : manuscriptAdoptedDomain ∩ argument ⁻¹' floorAtomSet b =
      manuscriptAdoptedDomain ∩ (fun x => affineResidual x / a) ⁻¹' floorAtomSet b := by
    ext x
    constructor <;> rintro ⟨hx, hb⟩ <;> refine ⟨hx, ?_⟩ <;>
      simpa only [mem_preimage, argument, residual_eq_affine hx] using hb
  rw [he]
  exact measurableSet_manuscriptAdoptedDomain.inter
    ((measurableSet_floorAtomSet b).preimage (continuous_affineResidual.div_const _).measurable)

private def atomTerm (b : FloorAtom) (x : Point) : ℝ :=
  floorAtomValue adoptedH248Numerators b *
    (manuscriptAdoptedDomain ∩ argument ⁻¹' floorAtomSet b).indicator manuscriptWeight x

private theorem integrableOn_atomTerm (b : FloorAtom) :
    IntegrableOn (atomTerm b) manuscriptAdoptedDomain :=
  (integrableOn_manuscriptWeight.indicator (measurableSet_atom_on_domain b)).const_mul _

private theorem kernel_eq_ordinary_add_atoms {x : Point} (hx : x ∈ manuscriptAdoptedDomain) :
    manuscriptAdoptedKernel x = L (argument x) * manuscriptWeight x +
      ∑ b : FloorAtom, atomTerm b x := by
  have hfloor : adoptedH248Floor (argument x) * manuscriptWeight x = ∑ b : FloorAtom, atomTerm b x := by
    unfold adoptedH248Floor floorStep
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : argument x ∈ floorAtomSet b <;> simp [atomTerm, hx, hb]
  rw [← hfloor]
  unfold manuscriptAdoptedKernel manuscriptWeight
  ring

theorem integrableOn_manuscriptAdoptedKernel :
    IntegrableOn manuscriptAdoptedKernel manuscriptAdoptedDomain :=
  (integrableOn_ord.add (integrable_finsetSum _ (fun b _ => integrableOn_atomTerm b))).congr_fun
    (fun _ hx => (kernel_eq_ordinary_add_atoms hx).symm) measurableSet_manuscriptAdoptedDomain

/-- The original sixth integral separates into its actual continuous term
and the finite installed floor, with all cell and knot pullbacks present. -/
theorem manuscriptAdoptedIntegral_eq_floor_sum :
    manuscriptAdoptedIntegral =
      (∫ x in manuscriptAdoptedDomain, L (argument x) * manuscriptWeight x) +
      ∑ b : FloorAtom, floorAtomValue adoptedH248Numerators b *
        ∫ x in manuscriptAdoptedDomain ∩ argument ⁻¹' floorAtomSet b, manuscriptWeight x := by
  unfold manuscriptAdoptedIntegral
  have h := setIntegral_congr_fun (μ := volume) measurableSet_manuscriptAdoptedDomain
    (fun _ hx => kernel_eq_ordinary_add_atoms hx)
  rw [h, integral_add integrableOn_ord (integrable_finsetSum _ (fun b _ => integrableOn_atomTerm b)),
    integral_finsetSum _ (fun b _ => integrableOn_atomTerm b)]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  change (∫ x in manuscriptAdoptedDomain, floorAtomValue adoptedH248Numerators b *
    (manuscriptAdoptedDomain ∩ argument ⁻¹' floorAtomSet b).indicator manuscriptWeight x) = _
  rw [integral_const_mul, setIntegral_indicator (measurableSet_atom_on_domain b),
    inter_eq_right.mpr inter_subset_left]

/-- The cutoff is a single affine wall on the whole sixth rectangle. -/
theorem mem_manuscriptAdoptedDomain_iff {x : Point} :
    x ∈ manuscriptAdoptedDomain ↔ x ∈ currentChenUpsilon6LogRectangle ∧
      x 0 + (5 / 2) * x 1 ≤ 57 / 64 - 2 * a := by
  change x ∈ currentChenUpsilon6LogRectangle ∧ 2 ≤ argument x ↔ _
  apply and_congr_right
  intro hx
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx
  have hfirst : 2 * a ≤ 1 / 2 - x 1 / 2 - x 0 := by
    dsimp [a]
    linarith only [hc.2.1, hc.2.2.2]
  unfold argument
  rw [le_div_iff₀ (by norm_num [a] : 0 < a), residual_eq_min_of_sixth hc.1 hc.2.2.1,
    le_min_iff, and_iff_right hfirst]
  constructor <;> intro hh <;> linarith only [hh]

/-- The literal two-coordinate quadrature for F084, with the upper
boundary of each inner integral given by the original residual gate. -/
theorem manuscriptAdoptedIntegral_eq_nested :
    manuscriptAdoptedIntegral =
      ∫ u in Ico a h,
        ∫ t in Ico h d ∩ Iic ((2 / 5) * (57 / 64 - u - 2 * a)),
          manuscriptAdoptedKernel ![u, t] := by
  let f := manuscriptAdoptedDomain.indicator manuscriptAdoptedKernel
  have hf : Integrable f :=
    integrableOn_manuscriptAdoptedKernel.integrable_indicator measurableSet_manuscriptAdoptedDomain
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have he : MeasurePreserving e := volume_preserving_piFinTwo _
  have hp : Integrable (fun p : ℝ × ℝ => f (e.symm p)) :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hvec (u t : ℝ) : e.symm (u, t) = ![u, t] := by
    ext i
    fin_cases i <;> rfl
  have hmem (u t : ℝ) : (![u, t] : Point) ∈ manuscriptAdoptedDomain ↔
      u ∈ Ico a h ∧ t ∈ Ico h d ∩ Iic ((2 / 5) * (57 / 64 - u - 2 * a)) := by
    rw [mem_manuscriptAdoptedDomain_iff, mem_currentChenUpsilon6LogRectangle]
    change ((a ≤ u ∧ u < h ∧ h ≤ t ∧ t < d) ∧
      u + (5 / 2) * t ≤ 57 / 64 - 2 * a) ↔
      (a ≤ u ∧ u < h) ∧ (h ≤ t ∧ t < d) ∧ t ≤ (2 / 5) * (57 / 64 - u - 2 * a)
    constructor
    · rintro ⟨⟨hu, huh, ht, htd⟩, hw⟩
      exact ⟨⟨hu, huh⟩, ⟨ht, htd⟩, by linarith only [hw]⟩
    · rintro ⟨⟨hu, huh⟩, ⟨ht, htd⟩, hw⟩
      exact ⟨⟨hu, huh, ht, htd⟩, by linarith only [hw]⟩
  calc
    _ = ∫ x, f x := (integral_indicator measurableSet_manuscriptAdoptedDomain).symm
    _ = ∫ p : ℝ × ℝ, f (e.symm p) := (he.symm.integral_comp' f).symm
    _ = ∫ u : ℝ, ∫ t : ℝ, f (e.symm (u, t)) := integral_prod _ hp
    _ = ∫ u : ℝ, ∫ t : ℝ, f ![u, t] := by simp only [hvec]
    _ = _ := by
      rw [← integral_indicator measurableSet_Ico]
      apply integral_congr_ae
      filter_upwards with u
      by_cases hu : u ∈ Ico a h
      · rw [indicator_of_mem hu, ← integral_indicator (measurableSet_Ico.inter measurableSet_Iic)]
        apply integral_congr_ae
        filter_upwards with t
        change manuscriptAdoptedDomain.indicator manuscriptAdoptedKernel ![u, t] =
          (Ico h d ∩ Iic ((2 / 5) * (57 / 64 - u - 2 * a))).indicator
            (fun z => manuscriptAdoptedKernel ![u, z]) t
        by_cases ht : t ∈ Ico h d ∩ Iic ((2 / 5) * (57 / 64 - u - 2 * a))
        · rw [indicator_of_mem ((hmem u t).2 ⟨hu, ht⟩), indicator_of_mem ht]
        · rw [indicator_of_notMem (fun hx => ht ((hmem u t).1 hx).2), indicator_of_notMem ht]
      · rw [indicator_of_notMem hu]
        calc
          _ = ∫ _ : ℝ, (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards with t
            exact indicator_of_notMem (fun hx => hu ((hmem u t).mp hx).1) _
          _ = 0 := integral_zero _ _

end
end ImbalancedChen.P5U6CausalLevelGeometry
