import ImbalancedChen.P2OriginalCompactPrimitive2DOuter

/-! Exact original fringe outer integral. Fubini averages the already proved
raw/paired fringe minimum under the actual box probability. Enlargement is
paid by the nonnegative proxy, not an extension of the ordered actual cap. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DLogMoments
open P2OriginalCompactPrimitive2DOuter
open P2OriginalCompactPrimitive2DSoundness
open OriginalThirdBoxMomentsSourceOnly
open OriginalU2CoupledRecurrenceSourceOnly
open OriginalThirdCompactPartitionSourceOnly

private theorem factor_bound (s : ℝ) : ‖fbar s‖≤1/2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (actualExtendedThirdLowerFactor_nonneg s)]
  by_cases hs : 2≤s
  · rw [←lower_eq_actual hs]
    exact (lower_le_upper hs).trans (upper_le_half hs)
  · rw [actualExtendedThirdLowerFactor_of_le_two (le_of_not_ge hs)]
    norm_num

private theorem gap_bound (p : Plane) (x y r : ℝ) :
    ‖proxyGap p x y r‖≤1 := by
  unfold proxyGap
  have hn := factor_bound (proxyNew x y r)
  have ho := factor_bound (proxyOld p x y r)
  exact (norm_sub_le _ _).trans (by linarith only [hn,ho])

private theorem gap_joint_cont (p : Plane) :
    Continuous (fun s : ℝ × BoxPoint=>proxyGap p (s.2 0) (s.2 1) s.1) := by
  unfold proxyGap
  apply Continuous.sub
  · apply continuous_actualExtendedThirdLowerFactor.comp
    unfold proxyNew
    fun_prop
  · apply continuous_actualExtendedThirdLowerFactor.comp
    unfold proxyOld oldCoeff
    fun_prop

private theorem avg_eq (R : Rect) (p : Plane) (r : ℝ)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    newAvg R r-oldAvg R p r=∫ t : BoxPoint, proxyGap p (t 0) (t 1) r ∂probability R := by
  have hn : Continuous (fun t : BoxPoint=>fbar (proxyNew (t 0) (t 1) r)) := by
    apply continuous_actualExtendedThirdLowerFactor.comp
    unfold proxyNew
    fun_prop
  have ho : Continuous (fun t : BoxPoint=>fbar (proxyOld p (t 0) (t 1) r)) := by
    apply continuous_actualExtendedThirdLowerFactor.comp
    unfold proxyOld oldCoeff
    fun_prop
  unfold newAvg oldAvg proxyGap
  exact (integral_sub
    (integrable_boxProbability_of_continuousOn _ _ hp hw hn.continuousOn)
    (integrable_boxProbability_of_continuousOn _ _ hp hw ho.continuousOn)).symm

/-- The original fringe inner bound averaged over the true logarithmic
x,y marginal (the auxiliary z coordinate of probability is unused). -/
theorem fringe_avg_sound (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    (∫ r in (left R:ℝ)..(right R:ℝ), newAvg R r-oldAvg R p r)≤
      q80 (fringeCharge R p) := by
  let : IsProbabilityMeasure (probability R) := boxProbability_isProbability _ _ hp hw
  have hz : 0<R.z0 := by exact_mod_cast (show (0:ℝ)<(R.z0:ℝ) from hp 2)
  have hzz : R.z0≤R.z1 := by exact_mod_cast (show (R.z0:ℝ)≤(R.z1:ℝ) from (hw 2).le)
  have hlh : left R≤right R := by
    simpa only [left,right,one_div] using one_div_le_one_div_of_le hz hzz
  have hlhR : (left R:ℝ)≤(right R:ℝ) := by exact_mod_cast hlh
  let ν : Measure ℝ := volume.restrict (Icc (left R:ℝ) (right R:ℝ))
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let g : ℝ→BoxPoint→ℝ := fun r t => proxyGap p (t 0) (t 1) r
  have hgi : Integrable (Function.uncurry g) (ν.prod (probability R)) := by
    apply Integrable.of_bound (C := 1) (gap_joint_cont p).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t=>gap_bound p (t.2 0) (t.2 1) t.1)
  have hswap := integral_integral_swap hgi
  have houter : Integrable (fun t : BoxPoint=>∫ r, g r t ∂ν) (probability R) := by
    exact hgi.integral_prod_right
  have hm : (∫ t : BoxPoint, (∫ r, g r t ∂ν) ∂probability R)≤q80 (fringeCharge R p) := by
    have hh := integral_mono_ae houter (integrable_const (q80 (fringeCharge R p))) (by
      filter_upwards [boxProbability_ae_mem (lower R) (upperPoint R)] with t ht
      have hh := fringe_proxy_sound R p w hc hz hzz
        (show t 0∈Icc (R.x0:ℝ) (R.x1:ℝ) from ⟨ht.1 0,ht.2 0⟩)
        (show t 1∈Icc (R.y0:ℝ) (R.y1:ℝ) from ⟨ht.1 1,ht.2 1⟩)
      change (∫ r in Icc (left R:ℝ) (right R:ℝ),proxyGap p (t 0) (t 1) r)≤_
      rwa [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlhR])
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hh
  rw [intervalIntegral.integral_of_le hlhR,←integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ r, (∫ t, g r t ∂probability R) ∂ν := by
      apply integral_congr_ae
      filter_upwards with r
      exact avg_eq R p r hp hw
    _ = _ := hswap
    _ ≤ _ := hm

/-- Same exact logarithmic mass as core, with the literal fringe minimum. -/
theorem fringe_proxy_physical_sound (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    (∫ t in Icc (lower R) (upperPoint R), proxyKernel p t) ≤
      4*logX R*logY R*q80 (fringeCharge R p) := by
  rw [proxyKernel_integral_eq R p hp hw]
  have hxpos : 0<logX R := Real.log_pos ((one_lt_div (hp 0)).2 (hw 0))
  have hypos : 0<logY R := Real.log_pos ((one_lt_div (hp 1)).2 (hw 1))
  exact mul_le_mul_of_nonneg_left (fringe_avg_sound R p w hc hp hw) (by positivity)

private theorem proxyKernel_nonneg (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    {t : BoxPoint} (ht : t∈Icc (lower R) (upperPoint R)) :
    0≤proxyKernel p t := by
  have hx := (hp 0).trans_le (ht.1 0)
  have hy := (hp 1).trans_le (ht.1 1)
  have hz := (hp 2).trans_le (ht.1 2)
  have hz0 : (0:ℝ)<(R.z0:ℝ) := hp 2
  have hzq : 0<R.z0 := by exact_mod_cast hz0
  have hzz : R.z0≤R.z1 := by exact_mod_cast (show (R.z0:ℝ)≤(R.z1:ℝ) from (hw 2).le)
  have hr : (t 2)⁻¹∈Icc (left R:ℝ) (right R:ℝ) := by
    simp only [left,right,Rat.cast_inv,mem_Icc]
    exact ⟨by simpa only [one_div] using one_div_le_one_div_of_le hz (show t 2≤(R.z1:ℝ) from ht.2 2),
      by simpa only [one_div] using one_div_le_one_div_of_le hz0 (ht.1 2)⟩
  have ha := proxy_arguments R p w hc hzq hzz
    (show t 0∈Icc (R.x0:ℝ) (R.x1:ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1∈Icc (R.y0:ℝ) (R.y1:ℝ) from ⟨ht.1 1,ht.2 1⟩) hr
  have hgap : 0≤proxyGap p (t 0) (t 1) (t 2)⁻¹ :=
    sub_nonneg.mpr (monotone_actualExtendedThirdLowerFactor ha.2.1)
  unfold proxyKernel
  exact mul_nonneg (by unfold boxWeight; positivity) hgap

private theorem proxyKernel_integrable (R : Rect) (p : Plane)
    (hp : ∀i,0<lower R i) :
    IntegrableOn (proxyKernel p) (Icc (lower R) (upperPoint R)) := by
  have hcoord (i : Fin 3) : ContinuousOn (fun t : BoxPoint=>t i) (Icc (lower R) (upperPoint R)) :=
    (continuous_apply i).continuousOn
  have hn (i : Fin 3) (t : BoxPoint) (ht : t∈Icc (lower R) (upperPoint R)) : t i≠0 :=
    ((hp i).trans_le (ht.1 i)).ne'
  have hw : ContinuousOn boxWeight (Icc (lower R) (upperPoint R)) :=
    ((continuousOn_const.div (hcoord 0) (hn 0)).mul
    (continuousOn_const.div (hcoord 1) (hn 1))).mul
    (continuousOn_const.div ((hcoord 2).pow 2) (fun t ht=>pow_ne_zero 2 (hn 2 t ht)))
  have hh : ContinuousOn (fun t : BoxPoint => (((t 2)⁻¹,t) : ℝ × BoxPoint))
      (Icc (lower R) (upperPoint R)) :=
    ((hcoord 2).inv₀ (hn 2)).prodMk continuous_id.continuousOn
  have hg := (gap_joint_cont p).comp_continuousOn hh
  exact ((continuousOn_const.mul hw).mul hg).integrableOn_compact isCompact_Icc

/-- True compact-region contribution on a clipped rectangle. No full-core
or extra geometry assumption is needed; the proxy is nonnegative on
the complement. This is the off-diagonal fringe consumer. -/
theorem ordered_fringe_physical_sound (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    (∫ t in compactRegion ∩ Icc (lower R) (upperPoint R), compactKernel t)≤
      4*logX R*logY R*q80 (fringeCharge R p) := by
  let S := compactRegion ∩ Icc (lower R) (upperPoint R)
  have hs : MeasurableSet S := measurableSet_compactRegion.inter measurableSet_Icc
  have ha : IntegrableOn compactKernel S := integrableOn_compactKernel.mono_set inter_subset_left
  have hpi := proxyKernel_integrable R p hp
  have hsub : S⊆Icc (lower R) (upperPoint R) := inter_subset_right
  have hm := setIntegral_mono_on ha (hpi.mono_set hsub) hs (fun t ht =>
    actual_kernel_le_proxy R p w hc hp ht.2 ht.1.1.1.2.2.1 ht.1.1.1.2.2.2.1)
  have hnn : 0≤ᵐ[volume.restrict (Icc (lower R) (upperPoint R))] proxyKernel p := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact proxyKernel_nonneg R p w hc hp hw ht
  exact hm.trans ((setIntegral_mono_set hpi hnn hsub.eventuallyLE).trans
    (fringe_proxy_physical_sound R p w hc hp hw))

/-- Coordinate transposition of the actual producer plane. Below mu the
six candidates permute; above mu the producer's diagonal plane is constant. -/
def swapPlane (p : Plane) : Plane := ⟨p.a,p.c,p.b,p.d⟩
def swapTent : Tent → Tent
  | .x => .y | .y => .x | .xy => .xy | .xz => .yz | .yz => .xz | .xyz => .xyz
def swapWitness : Witness → Witness
  | .tent s => .tent (swapTent s)
  | .base => .base
  | .above => .above

private theorem swap_upper (R : Rect) (p : Plane)
    (h0 : R.x0=R.y0) (h1 : R.x1=R.y1) :
    P2OriginalCompactPrimitive2DCap.upper R (swapPlane p)=
      P2OriginalCompactPrimitive2DCap.upper R p := by
  simp only [P2OriginalCompactPrimitive2DCap.upper,swapPlane,h0,h1]
  ring

private theorem swap_difference (p q : Plane) :
    swapPlane (difference p q)=difference (swapPlane p) (swapPlane q) := rfl

private theorem swap_rise (s : Tent) : swapPlane (rise s)=rise (swapTent s) := by
  cases s <;> rfl

private theorem swap_fall (s : Tent) : swapPlane (fall s)=fall (swapTent s) := by
  cases s <;> rfl

private theorem swap_base : swapPlane basePlane=basePlane := rfl

/-- The existing cap check transports to the reflected half. The only
above-mu condition is the source's diagonal symmetric coefficient condition;
the source chooses a constant plane there. -/
theorem swap_check (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true) (h0 : R.x0=R.y0) (h1 : R.x1=R.y1)
    (ha : w=.above → p.b=p.c) : check R (swapPlane p) (swapWitness w)=true := by
  have hg := of_decide_eq_true hc
  apply decide_eq_true
  refine ⟨hg.2.1,hg.1,?_,?_⟩
  · rw [swap_upper R p h0 h1]
    exact hg.2.2.1
  · cases w with
    | tent s =>
      change R.x1≤25/128 ∧
        P2OriginalCompactPrimitive2DCap.upper R (difference (swapPlane p) (rise (swapTent s)))≤0 ∧
        P2OriginalCompactPrimitive2DCap.upper R (difference (swapPlane p) (fall (swapTent s)))≤0
      refine ⟨hg.2.2.2.1,?_,?_⟩
      · rw [←swap_rise,←swap_difference,swap_upper R _ h0 h1]
        exact hg.2.2.2.2.1
      · rw [←swap_fall,←swap_difference,swap_upper R _ h0 h1]
        exact hg.2.2.2.2.2
    | base =>
      change R.x1≤25/128 ∧ P2OriginalCompactPrimitive2DCap.upper R (difference (swapPlane p) basePlane)≤0
      refine ⟨hg.2.2.2.1,?_⟩
      rw [←swap_base,←swap_difference,swap_upper R _ h0 h1]
      exact hg.2.2.2.2
    | above =>
      have hb := ha rfl
      have he : swapPlane p=p := by
        cases p
        simp_all [swapPlane]
      rw [he]
      exact hg.2.2.2

-- Reuse the original coordinate-permutation proof, without importing the
-- unrelated ordered-prism Jensen machinery.
def xySwap : BoxPoint ≃ᵐ BoxPoint :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 0 1)
private theorem xySwap_volume_preserving : MeasurePreserving xySwap volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 0 1)

private theorem swap_zero (t : BoxPoint) : xySwap t 0=t 1 := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin 3=>ℝ) (Equiv.swap 0 1) t 0=t 1
  simpa only [Equiv.swap_apply_right] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3=>ℝ)
      (Equiv.swap (0:Fin 3) 1) t (1:Fin 3)

private theorem swap_one (t : BoxPoint) : xySwap t 1=t 0 := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin 3=>ℝ) (Equiv.swap 0 1) t 1=t 0
  simpa only [Equiv.swap_apply_left] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3=>ℝ)
      (Equiv.swap (0:Fin 3) 1) t (0:Fin 3)

private theorem swap_two (t : BoxPoint) : xySwap t 2=t 2 := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin 3=>ℝ) (Equiv.swap 0 1) t 2=t 2
  simpa [Equiv.swap_apply_def] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3=>ℝ)
      (Equiv.swap (0:Fin 3) 1) t (2:Fin 3)

private theorem xy_diagonal_volume_zero :
    volume {t : BoxPoint | t 0=t 1}=0 := by
  let L : BoxPoint →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3=>ℝ) (0:Fin 3)-
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3=>ℝ) (1:Fin 3)
  have hL : L≠0 := by
    intro hz
    have hh := congrArg (fun J : BoxPoint →L[ℝ] ℝ=>J ![1,0,0]) hz
    norm_num [L,Matrix.cons_val_two] at hh
  simpa [L,sub_eq_zero] using affinePrimeWall_volume_zero L hL 0

private theorem swap_mem_box (R : Rect) (h0 : R.x0=R.y0) (h1 : R.x1=R.y1)
    {t : BoxPoint} (ht : xySwap t∈Icc (lower R) (upperPoint R)) :
    t∈Icc (lower R) (upperPoint R) := by
  have hl0 : (lower R) 0=(lower R) 1 := by
    change (R.x0:ℝ)=(R.y0:ℝ)
    rw [h0]
  have hl1 : (upperPoint R) 0=(upperPoint R) 1 := by
    change (R.x1:ℝ)=(R.y1:ℝ)
    rw [h1]
  constructor <;> intro i <;> fin_cases i
  · change lower R 0≤t 0
    rw [hl0]
    simpa only [swap_one] using ht.1 1
  · change lower R 1≤t 1
    rw [←hl0]
    simpa only [swap_zero] using ht.1 0
  · change lower R 2≤t 2
    simpa only [swap_two] using ht.1 2
  · change t 0≤upperPoint R 0
    rw [hl1]
    simpa only [swap_one] using ht.2 1
  · change t 1≤upperPoint R 1
    rw [←hl1]
    simpa only [swap_zero] using ht.2 0
  · change t 2≤upperPoint R 2
    simpa only [swap_two] using ht.2 2

private theorem proxy_swap (p : Plane) (t : BoxPoint) :
    proxyKernel (swapPlane p) (xySwap t)=proxyKernel p t := by
  unfold proxyKernel boxWeight proxyGap
  simp only [swap_zero,swap_one,swap_two]
  have hn : proxyNew (t 1) (t 0) (t 2)⁻¹=proxyNew (t 0) (t 1) (t 2)⁻¹ := by
    unfold proxyNew
    ring
  have ho : proxyOld (swapPlane p) (t 1) (t 0) (t 2)⁻¹=
      proxyOld p (t 0) (t 1) (t 2)⁻¹ := by
    unfold proxyOld oldCoeff C0 swapPlane
    ring
  rw [hn,ho]
  ring

/-- Correct diagonal half rule for the clipped physical region, even
when the selected affine proxy is not symmetric. Compare the actual
ordered half and its measure-preserving reflection to that SAME proxy,
using the transported cap check on the reflection. -/
theorem diagonal_half_proxy_sound (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (h0 : R.x0=R.y0) (h1 : R.x1=R.y1)
    (habove : w=.above → p.b=p.c) :
    (∫ t in compactRegion ∩ Icc (lower R) (upperPoint R),compactKernel t)≤
      (∫ t in Icc (lower R) (upperPoint R),proxyKernel p t)/2 := by
  let U := Icc (lower R) (upperPoint R)
  let S := compactRegion ∩ U
  let T := xySwap ⁻¹' S
  have hs : MeasurableSet S := measurableSet_compactRegion.inter measurableSet_Icc
  have ht : MeasurableSet T := hs.preimage xySwap.measurable
  have hS : S⊆U := inter_subset_right
  have hT : T⊆U := fun t ht => swap_mem_box R h0 h1 ht.2
  have hI := proxyKernel_integrable R p hp
  have ha : IntegrableOn compactKernel S := integrableOn_compactKernel.mono_set inter_subset_left
  have hb : IntegrableOn (compactKernel ∘ xySwap) T :=
    (xySwap_volume_preserving.integrableOn_comp_preimage xySwap.measurableEmbedding).2 ha
  have ha' := setIntegral_mono_on ha (hI.mono_set hS) hs (fun t ht =>
    actual_kernel_le_proxy R p w hc hp ht.2 ht.1.1.1.2.2.1 ht.1.1.1.2.2.2.1)
  have hc' := swap_check R p w hc h0 h1 habove
  have hb' := setIntegral_mono_on hb (hI.mono_set hT) ht (fun t ht => by
    have hst : xySwap t∈S := ht
    have hh := actual_kernel_le_proxy R (swapPlane p) (swapWitness w) hc' hp
      hst.2 hst.1.1.1.2.2.1 hst.1.1.1.2.2.2.1
    rw [proxy_swap] at hh
    exact hh)
  have he : (∫ t in T, (compactKernel ∘ xySwap) t)=∫ t in S, compactKernel t :=
    xySwap_volume_preserving.setIntegral_preimage_emb xySwap.measurableEmbedding compactKernel S
  rw [he] at hb'
  have hd : AEDisjoint volume S T := by
    change volume (S∩T)=0
    apply measure_mono_null _ xy_diagonal_volume_zero
    intro t ht
    have hh : xySwap t∈S := ht.2
    have hxy : xySwap t 1≤xySwap t 0 := hh.1.1.1.2.2.2.1
    rw [swap_one,swap_zero] at hxy
    exact le_antisymm hxy ht.1.1.1.1.2.2.2.1
  have hu : S∪T⊆U := union_subset hS hT
  have hnn : 0≤ᵐ[volume.restrict U] proxyKernel p := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact proxyKernel_nonneg R p w hc hp hw ht
  have hsum : (∫ t in S, proxyKernel p t)+(∫ t in T,proxyKernel p t)≤
      ∫ t in U, proxyKernel p t := by
    rw [←setIntegral_union₀ hd ht.nullMeasurableSet (hI.mono_set hS) (hI.mono_set hT)]
    exact setIntegral_mono_set hI hnn hu.eventuallyLE
  change (∫ t in S,compactKernel t)≤(∫ t in U,proxyKernel p t)/2
  linarith only [ha',hb',hsum]

theorem diagonal_core_physical_sound (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (h0 : R.x0=R.y0) (h1 : R.x1=R.y1) (ha : w=.above → p.b=p.c)
    (hcore : (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (hx : logGuard R.x0 R.x1) (hy : logGuard R.y0 R.y1) :
    (∫ t in compactRegion ∩ Icc (lower R) (upperPoint R),compactKernel t)≤
      2*logX R*logY R*q80 (actualCoreCharge R p) := by
  have hh := diagonal_half_proxy_sound R p w hc hp hw h0 h1 ha
  have hb := core_proxy_physical_sound R p w hc hp hw hcore hx hy
  linarith only [hh,hb]

theorem diagonal_fringe_physical_sound (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (h0 : R.x0=R.y0) (h1 : R.x1=R.y1) (ha : w=.above → p.b=p.c) :
    (∫ t in compactRegion ∩ Icc (lower R) (upperPoint R),compactKernel t)≤
      2*logX R*logY R*q80 (fringeCharge R p) := by
  have hh := diagonal_half_proxy_sound R p w hc hp hw h0 h1 ha
  have hb := fringe_proxy_physical_sound R p w hc hp hw
  linarith only [hh,hb]

/-- Literal branch dispatch of box(), after its zcore split. The original
diagonal coefficient is applied outside the Q80 inner charge. -/
def pieceCharge (R : Rect) (p : Plane) (core : Bool) : ℤ :=
  if core then actualCoreCharge R p else fringeCharge R p

theorem piece_physical_sound (R : Rect) (p : Plane) (w : Witness)
    (diag core : Bool) (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (hcut : (1:ℝ)/100≤(R.z0:ℝ)) (hrho : (R.x1:ℝ)≤thirdPrefixRho)
    (hdiag : diag=true → R.x0=R.y0 ∧ R.x1=R.y1 ∧ (w=.above → p.b=p.c))
    (hoff : diag=false → (R.y1:ℝ)≤(R.x0:ℝ))
    (hcore : core=true → (R.z1:ℝ)≤(R.y0:ℝ) ∧
      (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (hx : logGuard R.x0 R.x1) (hy : logGuard R.y0 R.y1) :
    (∫ t in compactRegion ∩ Icc (lower R) (upperPoint R),compactKernel t)≤
      (if diag then (2:ℝ) else 4)*logX R*logY R*q80 (pieceCharge R p core) := by
  cases diag <;> cases core
  · simpa [pieceCharge] using ordered_fringe_physical_sound R p w hc hp hw
  · simpa [pieceCharge] using ordered_core_physical_sound R p w hc hp hw hcut hrho
      (hoff rfl) (hcore rfl).1 (hcore rfl).2 hx hy
  · obtain ⟨h0,h1,ha⟩ := hdiag rfl
    simpa [pieceCharge] using diagonal_fringe_physical_sound R p w hc hp hw h0 h1 ha
  · obtain ⟨h0,h1,ha⟩ := hdiag rfl
    simpa [pieceCharge] using diagonal_core_physical_sound R p w hc hp hw h0 h1 ha (hcore rfl).2 hx hy

end
end ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter.fringe_avg_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter.fringe_proxy_physical_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter.ordered_fringe_physical_sound

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter.swap_check
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter.diagonal_half_proxy_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter.diagonal_core_physical_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter.diagonal_fringe_physical_sound

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter.piece_physical_sound
