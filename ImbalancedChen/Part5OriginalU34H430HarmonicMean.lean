import ImbalancedChen.Part5OriginalU34H430IntegralOrder
import ImbalancedChen.CurrentChenSinglePrimeHarmonicMean
import ImbalancedChen.ActualPrimeIcoCellTestFunctions

/-! The genuine H248 and H430 upper coefficients have harmonic limits on the
original single-prime bands. The finite table is integrated by its
actual closed-knot atoms; the positive-width clamp is not discarded. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34

noncomputable section
open Set MeasureTheory Filter Topology
open Part5OriginalUpsilon5CausalDictionary (a FloorAtom floorAtomSet floorAtomValue)
open scoped BigOperators Classical

def coordinate (N p : ℕ) : ℝ := Real.log (p:ℝ) / Real.log (N:ℝ)

private def band (N : ℕ) (U : ℝ) :=
  chenSinglePrimeSelector N ((N:ℝ)^a) ((N:ℝ)^U)

/-- Each prime is counted with its original reciprocal totient and
the coordinate factor converting the harmonic measure dt/t to dt. -/
def nativeHarmonic (N : ℕ) (U : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ p ∈ band N U, (1/(Nat.totient p:ℝ)) * (coordinate N p * f (coordinate N p))
  map_add' f g := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring

private theorem coordinate_mem {N p : ℕ} (hN : 2 ≤ N) {U : ℝ} (_hU : U ≤ 1/3)
    (hp : p ∈ band N U) : coordinate N p ∈ Ico a U := by
  have hprime := (mem_chenAdditivePrimeCarrier.mp (Finset.mem_filter.mp hp).1).2.1
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N:ℝ) := zero_lt_one.trans hN1
  have hlog := Real.log_pos hN1
  have hb := (Finset.mem_filter.mp hp).2
  change (N:ℝ)^a ≤ (p:ℝ) ∧ (p:ℝ) < (N:ℝ)^U at hb
  constructor
  · apply (le_div_iff₀ hlog).mpr
    have h := Real.log_le_log (Real.rpow_pos_of_pos hN0 a) hb.1
    rwa [Real.log_rpow hN0] at h
  · apply (div_lt_iff₀ hlog).mpr
    have h := Real.log_lt_log hp0 hb.2
    rwa [Real.log_rpow hN0] at h

private theorem scalar_integral_dictionary (U : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Ico a U) (f : ℝ → ℝ) :
    (∫ x in logPrimeBox (fun _ : Fin 1 => a) (fun _ => U) ∩
        (fun x : Fin 1 → ℝ => x 0) ⁻¹' S, (x 0 * f (x 0)) * ∏ i, 1 / x i) =
      ∫ t in S, f t := by
  let R := logPrimeBox (fun _ : Fin 1 => a) (fun _ => U) ∩
    (fun x : Fin 1 → ℝ => x 0) ⁻¹' S
  let F := fun x : Fin 1 → ℝ => (x 0 * f (x 0)) * ∏ i, 1 / x i
  have hR : MeasurableSet R := (measurableSet_logPrimeBox _ _).inter
    (hS.preimage (continuous_apply 0).measurable)
  let E := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hE : MeasurePreserving E := volume_preserving_piUnique _
  have hx (t : ℝ) (i : Fin 1) : E.symm t i = t := by
    fin_cases i
    rfl
  have hm (t : ℝ) : E.symm t ∈ R ↔ t ∈ S := by
    simp only [R, mem_inter_iff, mem_preimage, hx]
    constructor
    · exact And.right
    · intro ht
      exact ⟨mem_logPrimeBox.mpr (fun i => by rw [hx]; exact ⟨(hsub ht).1, (hsub ht).2⟩), ht⟩
  change (∫ x in R, F x) = _
  calc
    _ = ∫ x, R.indicator F x := (integral_indicator hR).symm
    _ = ∫ t : ℝ, R.indicator F (E.symm t) :=
      (hE.symm.integral_comp' (R.indicator F)).symm
    _ = ∫ t, S.indicator f t := by
      apply integral_congr_ae
      filter_upwards [] with t
      by_cases ht : t ∈ S
      · rw [indicator_of_mem (hm t |>.mpr ht), indicator_of_mem ht]
        simp only [F, hx, Fin.prod_univ_one]
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num [a]) (hsub ht).1
        field_simp [ht0.ne']
      · rw [indicator_of_notMem (mt (hm t).mp ht), indicator_of_notMem ht]
    _ = _ := integral_indicator hS

/-- Any measurable ordered interval inside the literal prime band can
retain either endpoint, both or neither. Singleton intervals are allowed. -/
private theorem interval_limit (U : ℝ) (hU : a < U) (hUhi : U ≤ 1/3)
    (S : Set ℝ) (hS : MeasurableSet S) (ho : OrdConnected S) (hsub : S ⊆ Ico a U)
    (f : ℝ → ℝ) (hf : ContinuousOn f coordinateInterval) :
    Tendsto (fun N : ℕ => nativeHarmonic N U (S.indicator f)) atTop
      (𝓝 (∫ t in S, f t)) := by
  by_cases hn : S.Nonempty
  · have hb : BddBelow S := ⟨a, fun t ht => (hsub ht).1⟩
    have ht : BddAbove S := ⟨U, fun t ht => (hsub ht).2.le⟩
    have hlo : Ioo (sInf S) (sSup S) ⊆ S := by
      intro x hx
      obtain ⟨l, hl, hlt⟩ := exists_lt_of_csInf_lt hn hx.1
      obtain ⟨u, hu, hut⟩ := exists_lt_of_lt_csSup hn hx.2
      exact ho.out hl hu ⟨hlt.le,hut.le⟩
    let L : Fin 2 → (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ![-(ContinuousLinearMap.proj (0:Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ),
        ContinuousLinearMap.proj (0:Fin 1)]
    let c : Fin 2 → ℝ := ![-sInf S,sSup S]
    let R := (fun x : Fin 1 → ℝ => x 0) ⁻¹' S
    have hL : ∀ j, L j ≠ 0 := by
      intro j h
      have he := congrArg (fun F : (Fin 1 → ℝ) →L[ℝ] ℝ => F ![1]) h
      fin_cases j <;> norm_num [L] at he
    have hR : MeasurableSet R := hS.preimage (continuous_apply 0).measurable
    have hstrict : primeAffineGateRegion L c ⊆ R := by
      intro x hx
      have h0 := hx 0
      have h1 := hx 1
      change -(x 0) < -sInf S at h0
      change x 0 < sSup S at h1
      exact hlo ⟨by linarith only [h0],h1⟩
    have hweak : ∀ x ∈ R, ∀ j, L j x ≤ c j := by
      intro x hx j
      change x 0 ∈ S at hx
      fin_cases j
      · change -(x 0) ≤ -sInf S
        exact neg_le_neg (csInf_le hb hx)
      · change x 0 ≤ sSup S
        exact le_csSup ht hx
    let g : (Fin 1 → ℝ) → ℝ := fun x => x 0 * f (x 0)
    have hg : ContinuousOn g (univ.pi (fun _ : Fin 1 => Icc a U)) := by
      apply (continuous_apply 0).continuousOn.mul
      exact hf.comp (continuous_apply 0).continuousOn (fun x hx =>
        ⟨(hx 0 (mem_univ _)).1, (hx 0 (mem_univ _)).2.trans hUhi⟩)
    have hlim := tendsto_actualPrimeBoxTestSum_cube_affineSandwich
      (by norm_num [a] : 0 < a) hU L c hL R hR hstrict hweak g hg
    change Tendsto (fun N => actualPrimeBoxTestSum N (fun _ : Fin 1 => a) (fun _ => U)
      (R.indicator g)) atTop (𝓝 (∫ x in logPrimeBox (fun _ : Fin 1 => a) (fun _ => U) ∩ R,
        g x * ∏ i, 1 / x i)) at hlim
    rw [show (∫ x in logPrimeBox (fun _ : Fin 1 => a) (fun _ => U) ∩ R,
        g x * ∏ i, 1 / x i) = ∫ t in S, f t from scalar_integral_dictionary U S hS hsub f] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
    have heq := currentChenSinglePrime_harmonic_eq_actualPrimeBox hN U hUhi (R.indicator g)
    change (∑ p ∈ band N U, (1/(Nat.totient p:ℝ)) * R.indicator g (actualPrimeTupleLog N ![p])) = _ at heq
    change _ = actualPrimeBoxTestSum N (fun _ : Fin 1 => a) (fun _ => U) (R.indicator g) at heq
    rw [← heq]
    change (∑ p ∈ band N U, (1/(Nat.totient p:ℝ)) * (R.indicator g (actualPrimeTupleLog N ![p]))) =
      ∑ p ∈ band N U, (1/(Nat.totient p:ℝ)) * (coordinate N p * S.indicator f (coordinate N p))
    apply Finset.sum_congr rfl
    intro p hp
    have he : actualPrimeTupleLog N ![p] 0 = coordinate N p := rfl
    by_cases hm : coordinate N p ∈ S
    · have hm' : actualPrimeTupleLog N ![p] ∈ R := by change coordinate N p ∈ S; exact hm
      simp only [indicator_of_mem hm,indicator_of_mem hm',g,he]
    · have hm' : actualPrimeTupleLog N ![p] ∉ R := by change coordinate N p ∉ S; exact hm
      simp only [indicator_of_notMem hm,indicator_of_notMem hm',mul_zero]
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hn
    subst S
    have he : (∅ : Set ℝ).indicator f = (0 : ℝ → ℝ) := by
      funext t
      simp
    rw [show (∫ t in (∅ : Set ℝ), f t) = 0 by simp]
    simp only [he,map_zero]
    exact tendsto_const_nhds

private theorem floorAtom_ordConnected (k : FloorAtom) : OrdConnected (floorAtomSet k) := by
  cases k <;> unfold floorAtomSet <;> infer_instance

private theorem rootAtom_ordConnected {r : ℝ → ℝ} (hr : Antitone r) (k : FloorAtom) :
    OrdConnected (rootAtom (fun t => r t / a) k) := by
  apply (floorAtom_ordConnected k).preimage_anti
  intro x y hxy
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (hr hxy) (by norm_num [a]))

/-- Exact table transport, not a continuous approximation to the table.
In particular a constant clamped knot retains its full interval mass. -/
theorem tendsto_branch_nativeHarmonic (nums : Fin 200 → ℤ) (r : ℝ → ℝ)
    (hr : Continuous r) (ha : Antitone r)
    (hR : ∀ t ∈ coordinateInterval, (11/192:ℝ) ≤ r t ∧ r t ≤ 1/2)
    (U : ℝ) (hU : a < U) (hUhi : U ≤ 1/3)
    (S : Set ℝ) (hS : MeasurableSet S) (ho : OrdConnected S) (hsub : S ⊆ Ico a U) :
    Tendsto (fun N => nativeHarmonic N U (S.indicator (branchCoefficient nums r))) atTop
      (𝓝 (∫ t in S, branchCoefficient nums r t)) := by
  let O := fun t => upperAmplitude (rootArgument r t) * branchWeight r t
  let P := fun t => r t / a
  let W := branchWeight r
  let A := fun k : FloorAtom => S ∩ rootAtom P k
  have hsC : S ⊆ coordinateInterval := fun t ht => ⟨(hsub ht).1, (hsub ht).2.le.trans hUhi⟩
  have hO := interval_limit U hU hUhi S hS ho hsub O (continuousOn_branchOrdinary hr hR)
  have hA (k : FloorAtom) : MeasurableSet (A k) := hS.inter
    (measurableSet_rootAtom (hr.div_const a).measurable k)
  have hW := continuousOn_branchWeight hr hR
  have hlim (k : FloorAtom) :=
    interval_limit U hU hUhi (A k) (hA k)
      (ho.inter (rootAtom_ordConnected ha k)) (fun t ht => hsub ht.1) W hW
  have hsum := tendsto_finsetSum (Finset.univ : Finset FloorAtom) (fun k _ =>
    (tendsto_const_nhds (x := floorAtomValue nums k)).mul (hlim k))
  have hf : S.indicator (branchCoefficient nums r) =
      S.indicator O - ∑ k : FloorAtom, floorAtomValue nums k • (A k).indicator W := by
    funext t
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    by_cases ht : t ∈ S
    · simp only [indicator_of_mem ht, branchCoefficient, O,W]
      have he (k : FloorAtom) : (A k).indicator (branchWeight r) t =
          (rootAtom P k).indicator (branchWeight r) t := by
        by_cases hk : t ∈ rootAtom P k
        · simp only [indicator_of_mem hk,indicator_of_mem (show t ∈ A k from ⟨ht,hk⟩)]
        · simp only [indicator_of_notMem hk,indicator_of_notMem (show t ∉ A k from fun h => hk h.2)]
      simp_rw [he]
      rw [← upperRoot_mul_eq_finite_sum nums P (branchWeight r) t]
      dsimp [P]
      ring
    · simp only [indicator_of_notMem ht,zero_sub]
      have hz : (∑ k : FloorAtom, floorAtomValue nums k * (A k).indicator W t) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [indicator_of_notMem (show t ∉ A k from fun h => ht h.1),mul_zero]
      rw [hz,neg_zero]
  have hiO : IntegrableOn O S := ((continuousOn_branchOrdinary hr hR).integrableOn_compact
    isCompact_Icc).mono_set hsC
  have hiW : IntegrableOn W S := (integrableOn_branchWeight hr hR).mono_set hsC
  have hiT := integrableOn_upperRoot_mul nums (hr.div_const a).measurable hS hiW
  have hI : (∫ t in S, branchCoefficient nums r t) =
      (∫ t in S, O t) - ∑ k : FloorAtom, floorAtomValue nums k * ∫ t in A k, W t := by
    calc
      _ = ∫ t in S, O t - upperRoot nums (P t) * W t := by
        apply setIntegral_congr_fun hS
        intro t ht
        unfold O P W branchCoefficient
        ring
      _ = _ := by
        rw [integral_sub hiO hiT, upperRoot_integral_finite_fubini nums
          (hr.div_const a).measurable hS hiW]
  rw [hI]
  apply (hO.sub hsum).congr'
  apply Eventually.of_forall
  intro N
  simp only [hf,map_sub,map_sum,map_smul,smul_eq_mul]

private theorem antitone_mainResidual : Antitone mainResidual := by
  have he (t : ℝ) : mainResidual t = min (1/2-t/2) (57/64-5/2*t) := by
    unfold mainResidual
    rw [VariableEnvelope.v_eq_min, ← min_sub_sub_right]
    unfold VariableEnvelope.A VariableEnvelope.C
    congr 1 <;> ring
  intro x y hxy
  rw [he,he]
  exact min_le_min (by linarith) (by linarith)

private theorem antitone_tailResidual : Antitone tailResidual := fun _ _ hxy =>
  sub_le_sub_left hxy _

private theorem tendsto_U3_nativeHarmonic_for_table (nums : Fin 200 → ℤ) :
    let f := (Iio tailCutoff).indicator (branchCoefficient nums mainResidual) +
      (Ici tailCutoff).indicator (branchCoefficient nums tailResidual)
    Tendsto (fun N => nativeHarmonic N (1/3) f) atTop
      (𝓝 (∫ t in Ico a (1/3:ℝ), f t)) := by
  intro f
  let S := Ico a (1/3:ℝ)
  let S0 := S ∩ Iio tailCutoff
  let S1 := S ∩ Ici tailCutoff
  have h0 := tendsto_branch_nativeHarmonic nums mainResidual continuous_mainResidual
    antitone_mainResidual (fun _ ht => mainResidual_bounds ht) (1/3) (by norm_num [a]) le_rfl
    S0 (measurableSet_Ico.inter measurableSet_Iio) (by unfold S0 S; infer_instance) inter_subset_left
  have h1 := tendsto_branch_nativeHarmonic nums tailResidual continuous_tailResidual
    antitone_tailResidual (fun _ ht => tailResidual_bounds ht) (1/3) (by norm_num [a]) le_rfl
    S1 (measurableSet_Ico.inter measurableSet_Ici) (by unfold S1 S; infer_instance) inter_subset_left
  have hi : (∫ t in S, f t) =
      (∫ t in S0, branchCoefficient nums mainResidual t) +
        ∫ t in S1, branchCoefficient nums tailResidual t := by
    dsimp only [f, Pi.add_apply]
    rw [integral_add
      (((integrableOn_branchCoefficient continuous_mainResidual
        (fun _ ht => mainResidual_bounds ht) nums).mono_set Ico_subset_Icc_self).indicator measurableSet_Iio)
      (((integrableOn_branchCoefficient continuous_tailResidual
        (fun _ ht => tailResidual_bounds ht) nums).mono_set Ico_subset_Icc_self).indicator measurableSet_Ici),
      setIntegral_indicator measurableSet_Iio, setIntegral_indicator measurableSet_Ici]
  change Tendsto _ atTop (𝓝 (∫ t in S, f t))
  rw [hi]
  apply (h0.add h1).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  rw [← map_add]
  change (∑ p ∈ band N (1/3), _) = ∑ p ∈ band N (1/3), _
  apply Finset.sum_congr rfl
  intro p hp
  have ht : coordinate N p ∈ S := coordinate_mem hN le_rfl hp
  by_cases h : coordinate N p < tailCutoff
  · simp only [f,Pi.add_apply,indicator_of_mem (show coordinate N p ∈ S0 from ⟨ht,h⟩),
      indicator_of_notMem (show coordinate N p ∉ S1 from fun hn => (not_le.mpr h) hn.2),
      indicator_of_mem (show coordinate N p ∈ Iio tailCutoff from h),
      indicator_of_notMem (show coordinate N p ∉ Ici tailCutoff from not_le.mpr h),add_zero]
  · have hh := le_of_not_gt h
    simp only [f,Pi.add_apply,indicator_of_mem (show coordinate N p ∈ S1 from ⟨ht,hh⟩),
      indicator_of_notMem (show coordinate N p ∉ S0 from fun hn => h hn.2),
      indicator_of_mem (show coordinate N p ∈ Ici tailCutoff from hh),
      indicator_of_notMem (show coordinate N p ∉ Iio tailCutoff from h),zero_add]

private theorem tendsto_U4_nativeHarmonic_for_table (nums : Fin 200 → ℤ) :
    Tendsto (fun N => nativeHarmonic N (59/250) (branchCoefficient nums mainResidual)) atTop
      (𝓝 (∫ t in Ico a (59/250:ℝ), branchCoefficient nums mainResidual t)) := by
  let S := Ico a (59/250:ℝ)
  have h := tendsto_branch_nativeHarmonic nums mainResidual continuous_mainResidual
    antitone_mainResidual (fun _ ht => mainResidual_bounds ht) (59/250)
    (by norm_num [a]) (by norm_num) S measurableSet_Ico (by unfold S; infer_instance) Subset.rfl
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  change (∑ p ∈ band N (59/250), _) = ∑ p ∈ band N (59/250), _
  apply Finset.sum_congr rfl
  intro p hp
  have ht : coordinate N p ∈ S := coordinate_mem hN (by norm_num) hp
  simp only [indicator_of_mem ht]

/-- Original U3 ideal-tail H430 harmonic coefficient limit. -/
theorem tendsto_U3H430_nativeHarmonic :
    Tendsto (fun N => nativeHarmonic N (1/3) U3H430Coefficient) atTop
      (𝓝 (∫ t in Ico a (1/3:ℝ), U3H430Coefficient t)) :=
  tendsto_U3_nativeHarmonic_for_table H430Numerators

/-- Original U4 H430 harmonic coefficient limit. -/
theorem tendsto_U4H430_nativeHarmonic :
    Tendsto (fun N => nativeHarmonic N (59/250) U4H430Coefficient) atTop
      (𝓝 (∫ t in Ico a (59/250:ℝ), U4H430Coefficient t)) :=
  tendsto_U4_nativeHarmonic_for_table H430Numerators

/-- Original U3 ideal-tail H248 harmonic coefficient limit. -/
theorem tendsto_U3H248_nativeHarmonic :
    Tendsto (fun N => nativeHarmonic N (1/3) U3H248Coefficient) atTop
      (𝓝 (∫ t in Ico a (1/3:ℝ), U3H248Coefficient t)) :=
  tendsto_U3_nativeHarmonic_for_table H248Numerators

/-- Original U4 H248 harmonic coefficient limit. -/
theorem tendsto_U4H248_nativeHarmonic :
    Tendsto (fun N => nativeHarmonic N (59/250) U4H248Coefficient) atTop
      (𝓝 (∫ t in Ico a (59/250:ℝ), U4H248Coefficient t)) :=
  tendsto_U4_nativeHarmonic_for_table H248Numerators

end
end ImbalancedChen.Part5UpperTables.OriginalU34
