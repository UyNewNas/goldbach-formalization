import ImbalancedChen.Part3OriginalPrescribedAbelLift
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Fixed-argument negative Bruhat geometry on the positive physical
heights, with the original signed phase and 4π normalization. -/
namespace ImbalancedChen.Part3.OriginalAbelOrbit
noncomputable section
open Set Filter MeasureTheory Complex
open scoped ContDiff Topology
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (e norm_e)
open OriginalAbelGaussian OriginalPrescribedAbelProfile OriginalPrescribedAbelLift20261112
abbrev heights : Measure ℝ := volume.restrict (Ioi 0)

def plane (H : ℝ→ℝ→ℂ) (k x a : ℝ) : ℂ :=
  ((a⁻¹)^2:ℝ) • (H a (k*a/(x^2+a^2))*e (x-k*x/(x^2+a^2)))

def induced (H : ℝ→ℝ→ℂ) (q : ℝ) : ℂ :=
  (4*Real.pi/q:ℝ) • (∫x:ℝ, ∫a,plane H ((q/(4*Real.pi))^2) x a ∂heights)

private def cyl (H : ℝ→ℝ→ℂ) (k s a : ℝ) : ℂ :=
  a⁻¹ • (H a (productAt k s/a)*e ((a-productAt k s/a)*s))
private def val (ell : D4→ℤ) (Y k s w : ℝ) : ℂ :=
  h ell Y (productAt k s)*((g w:ℂ)*e (2*(Real.sqrt (productAt k s)*s)*Real.sinh w))

private lemma density (ell : D4→ℤ) (Y : ℝ) {k : ℝ} (hk : 0<k) (s w : ℝ) :
    let a := dilation (productAt k s) w
    a • cyl (height ell Y) k s a=val ell Y k s w := by
  have hp : 0<productAt k s := by dsimp [productAt]; positivity
  have ha : 0<dilation (productAt k s) w := by unfold dilation; positivity
  dsimp only [cyl,val]
  rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  exact scaled_density hk s w ell Y

private lemma slope (H : ℝ→ℝ→ℂ) (k : ℝ) {a : ℝ} (ha : 0<a) (s : ℝ) :
    a • plane H k (a*s) a = cyl H k s a := by
  have dn : (a*s)^2+a^2=a^2*(1+s^2) := by ring
  have sq : 1+s^2≠0 := by positivity
  have b : k*a/((a*s)^2+a^2)=productAt k s/a := by
    rw [dn]; dsimp [productAt]; field_simp [ha.ne',sq]
  have ph : a*s-k*(a*s)/((a*s)^2+a^2)=(a-productAt k s/a)*s := by
    rw [dn]; dsimp [productAt]; field_simp [ha.ne',sq]
  simp only [plane,cyl,b,ph,smul_smul]; congr 1; field_simp [ha.ne']

private lemma height_range {p : ℝ} (hp : 0<p) : dilation p '' univ=Ioi 0 := by
  ext a
  constructor
  · rintro ⟨w,_,rfl⟩
    change 0 < dilation p w
    exact mul_pos (Real.sqrt_pos.mpr hp) (Real.exp_pos w)
  · intro ha; refine ⟨Real.log (a/Real.sqrt p),trivial,?_⟩
    dsimp [dilation]; rw [Real.exp_log (div_pos ha (Real.sqrt_pos.mpr hp))]
    field_simp [(Real.sqrt_pos.mpr hp).ne']

private lemma dilation_deriv (p w : ℝ) : HasDerivAt (dilation p) (dilation p w) w :=
  (Real.hasDerivAt_exp w).const_mul _

private lemma dilation_inj {p : ℝ} (hp : 0<p) : InjOn (dilation p) univ :=
  fun _ _ _ _ e => Real.exp_injective (mul_left_cancel₀ (Real.sqrt_pos.mpr hp).ne' e)

private lemma height_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ} (hp : 0<p) (I : ℝ→V) :
    (∫a,I a ∂heights)=∫w:ℝ,dilation p w • I (dilation p w) := by
  have C := integral_image_eq_integral_abs_deriv_smul (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ))
    (fun w _ => (dilation_deriv p w).hasDerivWithinAt) (dilation_inj hp) I
  rw [height_range hp,Measure.restrict_univ] at C
  have ap (w : ℝ) : 0<dilation p w := by dsimp [dilation]; positivity
  simpa only [abs_of_pos (ap _)] using C

lemma amp_compact (ell : D4→ℤ) {Y k : ℝ} (hY : 0<Y) (hk : 0<k) :
    HasCompactSupport (fun s => h ell Y (productAt k s)) := by
  let A := 1+k/lo Y
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-A) A))
  intro s hn
  have hp : lo Y<productAt k s := by
    by_contra! he
    have hz := f_jet_below ell hY 0 he
    simp only [iteratedDeriv_zero] at hz
    exact hn (by simp [h,hz])
  have ub : |s|≤A := by
    by_contra! ha
    have hr : k/lo Y<s^2 := by
      have L := div_pos hk (lo_pos hY); dsimp [A] at ha
      nlinarith [sq_abs s,mul_nonneg (sub_nonneg.mpr (show 1≤|s| by linarith)) (abs_nonneg s)]
    have J := (div_lt_iff₀ (lo_pos hY)).mp hr
    have K := (lt_div_iff₀ (by positivity : 0<1+s^2)).mp hp
    nlinarith [lo_pos hY]
  exact abs_le.mp ub

private theorem height_measurable (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    Measurable (Function.uncurry (height ell Y)) := by
  have hf := (f_smooth ell hY).continuous.measurable
  unfold Function.uncurry height
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  · unfold h g
    fun_prop

private lemma cylinder_integrable (ell : D4→ℤ) {Y k : ℝ} (hY : 0<Y) (hk : 0<k) :
    Integrable (Function.uncurry (cyl (height ell Y) k)) (volume.prod heights) := by
  have hh := height_measurable ell hY
  have M : Measurable (Function.uncurry (cyl (height ell Y) k)) := by
    change Measurable (fun p : ℝ × ℝ => p.2⁻¹ •
      (Function.uncurry (height ell Y) (p.2, productAt k p.1 / p.2) *
        e ((p.2 - productAt k p.1 / p.2) * p.1)))
    unfold productAt e
    fun_prop
  apply (integrable_prod_iff M.aestronglyMeasurable).mpr
  have ppos (s : ℝ) : 0<productAt k s := by dsimp [productAt]; positivity
  have ht (s : ℝ) : Integrable (val ell Y k s) := by
    apply (g_integrable.const_mul ‖h ell Y (productAt k s)‖).mono'
    · unfold val g e; fun_prop
    · filter_upwards with w
      simp [val,norm_e,Real.norm_of_nonneg (g_pos w).le]
  constructor
  · filter_upwards with s
    have J := integrableOn_image_iff_integrableOn_abs_deriv_smul (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ))
      (fun w _ => (dilation_deriv (productAt k s) w).hasDerivWithinAt)
      (dilation_inj (ppos s)) (cyl (height ell Y) k s)
    rw [height_range (ppos s),integrableOn_univ] at J
    apply J.mpr; apply (ht s).congr
    filter_upwards with w
    have ha : 0 < dilation (productAt k s) w :=
      mul_pos (Real.sqrt_pos.mpr (ppos s)) (Real.exp_pos w)
    change val ell Y k s w = |dilation (productAt k s) w| •
      cyl (height ell Y) k s (dilation (productAt k s) w)
    rw [abs_of_pos ha, density ell Y hk]
  · have C : Continuous (fun s => h ell Y (productAt k s)) := by
      have hp : Continuous (productAt k) := by
        unfold productAt
        apply continuous_const.div₀ (by fun_prop)
        intro s
        positivity
      have hf : Continuous (h ell Y) := by
        unfold h
        exact (Complex.continuous_ofReal.comp (continuous_id.mul Real.continuous_sqrt)).mul
          (f_smooth ell hY).continuous
      exact hf.comp hp
    have base : Integrable (fun s : ℝ => ‖h ell Y (productAt k s)‖) volume :=
      C.norm.integrable_of_hasCompactSupport (amp_compact ell hY hk).norm
    apply (base.mul_const (∫w:ℝ,g w)).congr
    filter_upwards with s
    rw [height_integral (ppos s),←integral_const_mul]
    apply integral_congr_ae; filter_upwards with w
    have dj := density ell Y hk s w
    have a0 : 0 < dilation (productAt k s) w :=
      mul_pos (Real.sqrt_pos.mpr (ppos s)) (Real.exp_pos w)
    simpa [val,norm_mul,norm_e,Complex.norm_real,norm_smul,Real.norm_of_nonneg (g_pos w).le,
      Real.norm_of_nonneg a0.le,smul_eq_mul] using (congrArg norm dj).symm

private lemma x_range {a : ℝ} (ha : 0<a) : (fun s:ℝ => a*s) '' univ=univ := by
  rw [image_univ]; exact (Equiv.mulLeft₀ a ha.ne').surjective.range_eq

private lemma linear_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (S : ℝ→V) {a : ℝ} (ha : 0<a) :
      (∫x:ℝ,S x)=∫s:ℝ,a • S (a*s) := by

  have J := integral_image_eq_integral_abs_deriv_smul (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ))
    (fun s _ => ((hasDerivAt_id s).const_mul a).hasDerivWithinAt)
    (fun _ _ _ _ h => mul_left_cancel₀ ha.ne' h) S
  simpa [x_range ha,abs_of_pos ha,Function.id_def] using J

/-- Finite absolute mass at every fixed physical argument. -/
theorem plane_integrable (ell : D4→ℤ) {Y k : ℝ} (hY : 0<Y) (hk : 0<k) :
    Integrable (Function.uncurry (plane (height ell Y) k)) (volume.prod heights) := by
  let H := height ell Y
  let P := plane H k
  let C := cyl H k
  have CI := cylinder_integrable ell hY hk
  have PM : Measurable (Function.uncurry P) := by
    have hh := height_measurable ell hY
    change Measurable (fun z : ℝ × ℝ => ((z.2⁻¹)^2 : ℝ) •
      (Function.uncurry (height ell Y) (z.2, k*z.2/(z.1^2+z.2^2)) *
        e (z.1-k*z.1/(z.1^2+z.2^2))))
    unfold e
    fun_prop
  apply (integrable_prod_iff' PM.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [CI.prod_left_ae,ae_restrict_mem measurableSet_Ioi] with a ac ha
    have ha' : 0 < a := ha
    change Integrable (fun s : ℝ => C s a) at ac
    have ac' : Integrable (fun s : ℝ => a • P (a*s) a) :=
      ac.congr (ae_of_all _ fun s => (slope H k ha' s).symm)
    have ai : Integrable (fun s : ℝ => P (a*s) a) := by
      refine (ac'.smul a⁻¹).congr (ae_of_all _ (fun s => ?_))
      change a⁻¹ • (a • P (a * s) a) = P (a * s) a
      rw [smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]
    exact (integrable_comp_mul_left_iff (fun x => P x a) ha'.ne').1 ai
  · apply CI.swap.integral_norm_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha' : 0 < a := ha
    change (∫ s : ℝ, ‖C s a‖) = ∫ x : ℝ, ‖P x a‖
    rw [linear_integral (fun x => ‖P x a‖) ha']
    apply integral_congr_ae; filter_upwards with s
    simpa [C,P,norm_smul,Real.norm_of_nonneg ha'.le,smul_eq_mul] using
      (congrArg norm (slope H k ha' s)).symm

/-- Both Fubini changes are justified at this fixed physical argument.
The s support is compact because the original product has a positive floor. -/
theorem orbit_to_slope (ell : D4→ℤ) {Y k : ℝ} (hY : 0<Y) (hk : 0<k) :
    (∫x:ℝ,∫a,plane (height ell Y) k x a ∂heights)=
      ∫s:ℝ,h ell Y (productAt k s)*(Real.exp (-(productAt k s)*s^2):ℝ) := by
  let H := height ell Y
  let P := plane H k
  let C := cyl H k
  have CI := cylinder_integrable ell hY hk
  have PI := plane_integrable ell hY hk
  rw [show (∫x:ℝ,∫a,plane _ k x a ∂heights)=∫a,∫x:ℝ,P x a ∂volume ∂heights from
    integral_integral_swap PI]
  calc
    _ = ∫a,∫s:ℝ,C s a ∂volume ∂heights := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      rw [linear_integral _ ha]; exact integral_congr_ae (ae_of_all _ (slope H k ha))
    _ = ∫s:ℝ,∫a,C s a ∂heights := (integral_integral_swap CI).symm
    _ = _ := by
      apply integral_congr_ae; filter_upwards with s
      have pp : 0<productAt k s := by unfold productAt; positivity
      rw [height_integral pp]
      simp_rw [C,H,density ell Y hk,val,integral_const_mul,transform,mul_pow,Real.sq_sqrt pp.le,neg_mul]

end
end ImbalancedChen.Part3.OriginalAbelOrbit
