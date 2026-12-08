import ImbalancedChen.P2OriginalCompactPrimitive2DRow10D95
import Batteries.Tactic.OpenPrivate

/-! Original source row11 only. The existing source zcore separates the
core and the two original fringe pieces. Reuse old dyadic cells17/13 at9/7,
the accepted x/y log, diagonal comparison and exact slab split. The same
basePlane is a checked minorant on both slabs, even though the producer's
last fringe piece selects a stronger plane. Sum the two inner charges
before one outer ceiling. No new grid or arbitrary-rectangle API is added. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DOuter
open P2OriginalCompactPrimitive2DFringeOuter
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DRow10D95
open OriginalThirdBoxMomentsSourceOnly
open OriginalThirdCompactPartitionSourceOnly

/- Local access to already compiled suppliers; no public aliases. -/
open private all_cells eval_one from ImbalancedChen.Part4ActualThirdTailBound
open private slab_split from ImbalancedChen.P2OriginalCompactPrimitive2DLeaf

/-- Finite endpoint of the already accepted original cell13 polynomial. -/
theorem d7_endpoint : D10DyadicListCertificate.endValue 13 = 23755025269884529113 := by
  decide +kernel

theorem d7_error : D10DyadicListCertificate.err 13 = 274610945631 := by
  decide +kernel

private theorem d7_scaled_le :
    D10DyadicListCertificate.scaledSource (7) ≤ (23755025544495474744 : ℝ) := by
  have h :=
    all_cells
      13 (by norm_num) (by norm_num) (7) (by
        change (13 : ℝ)/2 ≤ 7 ∧ 7 ≤ (13 : ℝ)/2+1/2
        norm_num)
  change |D10DyadicListCertificate.scaledSource (7) -
    D10DyadicListCertificate.evalList (D10DyadicListCertificate.row 13)
      (2*((7 : ℝ)-(13 : ℝ)/2))| ≤ (D10DyadicListCertificate.err 13 : ℝ) at h
  have hp : D10DyadicListCertificate.evalList (D10DyadicListCertificate.row 13) 1 =
      (23755025269884529113 : ℝ) := by
    rw [eval_one]
    change (D10DyadicListCertificate.endValue 13 : ℝ) = _
    rw [d7_endpoint]
    norm_num
  rw [show 2*((7 : ℝ)-(13 : ℝ)/2)=1 by norm_num, hp, d7_error] at h
  norm_num only [Int.cast_ofNat] at h
  linarith only [(abs_le.mp h).2]

/-- The same actual normalized gap as D10, evaluated at the previously
proved cell13 right endpoint. No new delayed-function table is built. -/
theorem actual_d7_le :
    actualSieveGap (7 : ℝ) / (2*Real.exp Real.eulerMascheroniConstant) ≤
      q80 3393575077785067821 := by
  have hs := d7_scaled_le
  have hscale : (0 : ℝ) < (D10DyadicListCertificate.scale : ℝ) := by
    norm_num [D10DyadicListCertificate.scale]
  have heq : actualSieveGap (7 : ℝ) /
      (2*Real.exp Real.eulerMascheroniConstant) =
        D10DyadicListCertificate.scaledSource (7) /
          ((7 : ℝ)*(D10DyadicListCertificate.scale : ℝ)) := by
    rw [actualSieveGap_eq_source (by norm_num : (2 : ℝ) ≤ 7)]
    dsimp [D10DyadicListCertificate.scaledSource]
    field_simp [hscale.ne', ne_of_gt (Real.exp_pos Real.eulerMascheroniConstant)]
  rw [heq]
  calc
    _ ≤ 23755025544495474744 / ((7 : ℝ)*(D10DyadicListCertificate.scale : ℝ)) :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ ≤ q80 3393575077785067821 := by norm_num [D10DyadicListCertificate.scale,q80]

/-- Finite endpoint of the already accepted original cell17 polynomial. -/
theorem d9_endpoint : D10DyadicListCertificate.endValue 17 = 39073320327008704 := by
  decide +kernel

theorem d9_error : D10DyadicListCertificate.err 17 = 4397801683551 := by
  decide +kernel

private theorem d9_scaled_le :
    D10DyadicListCertificate.scaledSource (9) ≤ (39077718128692255 : ℝ) := by
  have h :=
    all_cells
      17 (by norm_num) (by norm_num) (9) (by
        change (17 : ℝ)/2 ≤ 9 ∧ 9 ≤ (17 : ℝ)/2+1/2
        norm_num)
  change |D10DyadicListCertificate.scaledSource (9) -
    D10DyadicListCertificate.evalList (D10DyadicListCertificate.row 17)
      (2*((9 : ℝ)-(17 : ℝ)/2))| ≤ (D10DyadicListCertificate.err 17 : ℝ) at h
  have hp : D10DyadicListCertificate.evalList (D10DyadicListCertificate.row 17) 1 =
      (39073320327008704 : ℝ) := by
    rw [eval_one]
    change (D10DyadicListCertificate.endValue 17 : ℝ) = _
    rw [d9_endpoint]
    norm_num
  rw [show 2*((9 : ℝ)-(17 : ℝ)/2)=1 by norm_num, hp, d9_error] at h
  norm_num only [Int.cast_ofNat] at h
  linarith only [(abs_le.mp h).2]

/-- The same actual normalized gap as D10, evaluated at the previously
proved cell17 right endpoint. No new delayed-function table is built. -/
theorem actual_d9_le :
    actualSieveGap (9 : ℝ) / (2*Real.exp Real.eulerMascheroniConstant) ≤
      q80 4341968680965807 := by
  have hs := d9_scaled_le
  have hscale : (0 : ℝ) < (D10DyadicListCertificate.scale : ℝ) := by
    norm_num [D10DyadicListCertificate.scale]
  have heq : actualSieveGap (9 : ℝ) /
      (2*Real.exp Real.eulerMascheroniConstant) =
        D10DyadicListCertificate.scaledSource (9) /
          ((9 : ℝ)*(D10DyadicListCertificate.scale : ℝ)) := by
    rw [actualSieveGap_eq_source (by norm_num : (2 : ℝ) ≤ 9)]
    dsimp [D10DyadicListCertificate.scaledSource]
    field_simp [hscale.ne', ne_of_gt (Real.exp_pos Real.eulerMascheroniConstant)]
  rw [heq]
  calc
    _ ≤ 39077718128692255 / ((9 : ℝ)*(D10DyadicListCertificate.scale : ℝ)) :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ ≤ q80 4341968680965807 := by norm_num [D10DyadicListCertificate.scale,q80]

/-- The unchanged original source row11, at fixed DFS position11. -/
def row11 : Rect :=
  ⟨2291/51200,721/12800,2291/51200,721/12800,1/100,721/12800⟩

theorem row11_region :
    leafRegion row11 = compactRegion ∩ Icc (lower row11) (upperPoint row11) := by
  rw [leaf_eq_slab]
  have hz : zmax row11 = (721 : ℚ)/12800 := by norm_num [zmax,row11]
  rw [hz]
  rfl

private theorem row11_inner_literals :
    ⌈(right (withZ row11 (1/100) (2291/51200))-
        left (withZ row11 (1/100) (2291/51200)))*(4341968680965807 : ℚ)⌉ =
        (337161164707034948 : ℤ) ∧
    ⌈(right (withZ row11 (2291/51200) (721/12800))-
        left (withZ row11 (2291/51200) (721/12800)))*(3393575077785067821 : ℚ)⌉ =
        (15594152279177084297 : ℤ) := by
  decide +kernel

theorem row11Leaf_literal :
    roundedBoxCharge row11 true 15931313443884119245 =
      1688316206400537826 := by
  simp only [roundedBoxCharge,row11,row10LogWidth_values.2,if_true]
  decide +kernel

private theorem slab_pos (l h : ℚ) (hl : 0 < l) :
    ∀ i, 0 < lower (withZ row11 l h) i := by
  intro i
  fin_cases i
  · norm_num [lower,withZ,row11]
  · norm_num [lower,withZ,row11]
  · change (0 : ℝ) < (l : ℝ)
    exact_mod_cast hl

private theorem slab_width (l h : ℚ) (hlh : l < h) :
    ∀ i, lower (withZ row11 l h) i < upperPoint (withZ row11 l h) i := by
  intro i
  fin_cases i
  · norm_num [lower,upperPoint,withZ,row11]
  · norm_num [lower,upperPoint,withZ,row11]
  · change (l : ℝ) < (h : ℝ)
    exact_mod_cast hlh

/-- Only the fixed row11 XY bounds are shared by its two required slabs. -/
private theorem slab_proxy_numeric (l h : ℚ) (s0 : ℝ) (gap : ℤ)
    (hl : 0 < l) (hlh : l < h)
    (hc : check (withZ row11 l h) basePlane .base = true)
    (hs0 : 2 ≤ s0)
    (hbase : s0 ≤ (A0 (withZ row11 l h) basePlane : ℝ)*
      (left (withZ row11 l h) : ℝ)+(C0 basePlane : ℝ))
    (hpoint : actualSieveGap s0 / (2*Real.exp Real.eulerMascheroniConstant) ≤ q80 gap)
    (t : BoxPoint) (ht : t ∈ Icc (lower (withZ row11 l h))
      (upperPoint (withZ row11 l h))) :
    0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 gap := by
  let R := withZ row11 l h
  have hp := slab_pos l h hl
  have hz : (0 : ℝ) < t 2 := (hp 2).trans_le (ht.1 2)
  have hrlo : (left R : ℝ) ≤ (t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2 ≤ (R.z1 : ℝ) from ht.2 2)
  have hrhi : (t 2)⁻¹ ≤ (right R : ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0 : ℝ) < (R.z0 : ℝ) from hp 2)
        (show (R.z0 : ℝ) ≤ t 2 from ht.1 2)
  have ha := proxy_arguments R basePlane .base hc hl hlh.le
    (show t 0 ∈ Icc (R.x0 : ℝ) (R.x1 : ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1 ∈ Icc (R.y0 : ℝ) (R.y1 : ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹ ∈ Icc (left R : ℝ) (right R : ℝ) from ⟨hrlo,hrhi⟩)
  have hA : (0 : ℝ) ≤ (A0 R basePlane : ℝ) := by
    norm_num [A0,R,withZ,row11,basePlane]
  have hold : s0 ≤ proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ :=
    hbase.trans ((add_le_add (mul_le_mul_of_nonneg_left hrlo hA)
      (le_refl (C0 basePlane : ℝ))).trans ha.1)
  have hs2 := hs0.trans hold
  have ht2 := hs2.trans ha.2.1
  have hdiff := thirdTailLowerFactor_difference hs2 ha.2.1
  have hanti := antitoneOn_actualSieveGap
    (show s0 ∈ Ici 2 from hs0)
    (show proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ ∈ Ici 2 from hs2) hold
  have hgap := (div_le_div_of_nonneg_right hanti
    (show (0 : ℝ) ≤ 2*Real.exp Real.eulerMascheroniConstant by positivity)).trans hpoint
  have hid : proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ =
      thirdTailLowerFactor (proxyNew (t 0) (t 1) (t 2)⁻¹) -
        thirdTailLowerFactor (proxyOld basePlane (t 0) (t 1) (t 2)⁻¹) := by
    change actualExtendedThirdLowerFactor _ - actualExtendedThirdLowerFactor _ = _
    rw [← OriginalU2CoupledRecurrenceSourceOnly.lower_eq_actual ht2,
      ← OriginalU2CoupledRecurrenceSourceOnly.lower_eq_actual hs2]
    rfl
  rw [hid]
  exact ⟨hdiff.1,hdiff.2.trans hgap⟩

/-- Fixed-row slab comparison, before the one whole-leaf outer rounding. -/
private theorem slab_numeric (l h : ℚ) (gap inner : ℤ)
    (hl : 0 < l) (hlh : l < h)
    (hc : check (withZ row11 l h) basePlane .base = true)
    (hgap : ∀ t ∈ Icc (lower (withZ row11 l h)) (upperPoint (withZ row11 l h)),
      0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
        proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 gap)
    (hinner : ⌈(right (withZ row11 l h)-left (withZ row11 l h))*(gap : ℚ)⌉ = inner) :
    (∫ t in slab row11 l h,compactKernel t) ≤
      2*logX row11*logY row11*q80 inner := by
  let R := withZ row11 l h
  have hp := slab_pos l h hl
  have hwid := slab_width l h hlh
  have hmass := integral_boxWeight (lower R) (upperPoint R) hp (fun i => (hwid i).le)
  have hW : IntegrableOn boxWeight (Icc (lower R) (upperPoint R)) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [hmass] at hzero
    exact (ne_of_gt (boxMass_pos _ _ hp hwid)) hzero
  have hw (t : BoxPoint) (ht : t ∈ Icc (lower R) (upperPoint R)) : 0 ≤ boxWeight t := by
    have hx := (hp 0).trans_le (ht.1 0)
    have hy := (hp 1).trans_le (ht.1 1)
    have hz := (hp 2).trans_le (ht.1 2)
    unfold boxWeight
    positivity
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (lower R) (upperPoint R))]
      proxyKernel basePlane := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (hw t ht)) (hgap t ht).1
  have hbound : proxyKernel basePlane ≤ᵐ[volume.restrict (Icc (lower R) (upperPoint R))]
      (fun t => 4*boxWeight t*q80 gap) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_le_mul_of_nonneg_left (hgap t ht).2
      (mul_nonneg (by norm_num) (hw t ht))
  have hb := integral_mono_of_nonneg hnonneg ((hW.const_mul 4).mul_const (q80 gap)) hbound
  rw [integral_mul_const,integral_const_mul,hmass] at hb
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hl.trans hlh
  have hzMass : zMass (l : ℝ) (h : ℝ) = (right R : ℝ)-(left R : ℝ) := by
    simp only [zMass,right,left,R,withZ,Rat.cast_inv]
    field_simp [hlR.ne',hhR.ne']
    <;> ring
  have hm : boxMass (lower R) (upperPoint R) =
      logX row11*logY row11*((right R : ℝ)-(left R : ℝ)) := by
    change logX row11*logY row11*zMass (l : ℝ) (h : ℝ) = _
    rw [hzMass]
  rw [hm] at hb
  have hceil : (((right R-left R)*(gap : ℚ) : ℚ) : ℝ) ≤ (inner : ℝ) := by
    have h := Int.le_ceil ((right R-left R)*(gap : ℚ))
    rw [hinner] at h
    exact_mod_cast h
  have hi : ((right R : ℝ)-(left R : ℝ))*q80 gap ≤ q80 inner := by
    have h := div_le_div_of_nonneg_right hceil (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80)
    push_cast at h
    unfold q80
    calc
      _ = (((right R : ℝ)-(left R : ℝ))*(gap : ℝ))/(2 : ℝ)^80 := by ring
      _ ≤ _ := h
  have hxp : 0 ≤ logX row11 :=
    (Real.log_pos ((one_lt_div (hp 0)).2 (hwid 0))).le
  have hyp : 0 ≤ logY row11 :=
    (Real.log_pos ((one_lt_div (hp 1)).2 (hwid 1))).le
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 2*logX row11*logY row11 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hd := diagonal_half_proxy_sound R basePlane .base hc hp hwid rfl rfl (fun _ => rfl)
  change (∫ t in slab row11 l h,compactKernel t) ≤
    (∫ t in Icc (lower R) (upperPoint R),proxyKernel basePlane t)/2 at hd
  have hwhole : (∫ t in slab row11 l h,compactKernel t) ≤
      2*logX row11*logY row11*(((right R : ℝ)-(left R : ℝ))*q80 gap) := by
    nlinarith only [hd,hb]
  exact hwhole.trans hscale

/-- One actual original leaf. The split is the existing source zcore,
not a new grid; the two fringe source pieces share one valid base minorant. -/
theorem originalRow11_numeric :
    (∫ t in leafRegion row11,compactKernel t) ≤ q80 1688316206400537826 := by
  have hc : check (withZ row11 (1/100) (2291/51200)) basePlane .base = true := by
    decide +kernel
  have hf : check (withZ row11 (2291/51200) (721/12800)) basePlane .base = true := by
    decide +kernel
  have hcg := slab_proxy_numeric (1/100) (2291/51200) 9 4341968680965807
    (by norm_num) (by norm_num) hc (by norm_num)
    (by norm_num [A0,C0,left,withZ,row11,basePlane]) actual_d9_le
  have hfg := slab_proxy_numeric (2291/51200) (721/12800) 7 3393575077785067821
    (by norm_num) (by norm_num) hf (by norm_num)
    (by norm_num [A0,C0,left,withZ,row11,basePlane]) actual_d7_le
  have hcore := slab_numeric (1/100) (2291/51200) 4341968680965807 337161164707034948
    (by norm_num) (by norm_num) hc hcg row11_inner_literals.1
  have hfringe := slab_numeric (2291/51200) (721/12800) 3393575077785067821 15594152279177084297
    (by norm_num) (by norm_num) hf hfg row11_inner_literals.2
  have hs := slab_split row11 (1/100) (2291/51200) (721/12800) (by norm_num) (by norm_num)
  have hz : zmax row11 = (721 : ℚ)/12800 := by norm_num [zmax,row11]
  rw [leaf_eq_slab,hz,hs]
  have hr := outer_rounding_sound row11 true 15931313443884119245
    (by intro i; fin_cases i <;> norm_num [lower,row11])
    (by intro i; fin_cases i <;> norm_num [lower,upperPoint,row11]) (by norm_num)
  rw [row11Leaf_literal] at hr
  calc
    _ ≤ 2*logX row11*logY row11*q80 337161164707034948 +
        2*logX row11*logY row11*q80 15594152279177084297 := add_le_add hcore hfringe
    _ = 2*logX row11*logY row11*q80 15931313443884119245 := by
      norm_num [q80]
      <;> ring
    _ ≤ _ := hr

end
end ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d7_le
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d9_le
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.originalRow11_numeric
