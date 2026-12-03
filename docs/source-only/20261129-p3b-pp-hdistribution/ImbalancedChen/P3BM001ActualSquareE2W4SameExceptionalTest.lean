import ImbalancedChen.P3BM001ActualSquareE2W4OppositeExceptionalTest
import ImbalancedChen.Part3ActualPrescribedPositiveJ
import ImbalancedChen.Part3ExceptionalWeightExtension
import ImbalancedChen.Part3ActualSampledFourierLattice
import Batteries.Tactic.OpenPrivate

/-! Use the archived same-sign cosine transform at the same compact
spectral test and complementary order used in the marked trace. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Real Set Filter MeasureTheory FourierTransform
open scoped FourierTransform Topology
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest spectralMode chi e e_add)
open P3ActualSampledLatticeSourceOnly (testWeight)
open ActualPositiveCosineProfile20261112
open ActualPrescribedPositiveJ20261112 (exceptionalWeight exceptional_transform)
open ExceptionalWeightExtension
open private div_compact div_smooth from ImbalancedChen.Part3ActualPositiveCosineProfile

private def base : SchwartzMap ℝ ℂ :=
  (div_compact 0 (by norm_num : (0:ℝ)<1)).toSchwartzMap
    (div_smooth 0 (by norm_num : (0:ℝ)<1))

private theorem base_fourier (s : ℝ) :
    (𝓕 base : SchwartzMap ℝ ℂ) s = ∫ q in Ioi (0:ℝ), e (-s*q)*base q := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp_rw [smul_eq_mul, Real.inner_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards [] with q
    unfold e
    congr 2
    push_cast
    ring
  · intro q hq
    have htest : spectralTest (0 : D4 → ℤ) 1 q = 0 := by
      by_contra h
      have hp := (OriginalFullModulusTestJets20261102.spectralTest_tsupport_strict
        0 (by norm_num : (0:ℝ)<1) (subset_tsupport _ h)).1
      exact hq (lt_trans (by norm_num) hp)
    have hb : base q = 0 := by change testDiv 0 1 q = _; simp [testDiv,htest]
    simp [hb]

private theorem scaled_cosine (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) (s : ℝ) :
    let a := (ell 0:ℝ)/64
    let u := Y*s/(2*Real.pi)
    cosineTest ell hY s =
      ((𝓕 base : SchwartzMap ℝ ℂ) (u-a)+(𝓕 base : SchwartzMap ℝ ℂ) (-u-a))/2 := by
  intro a u
  have he (q : ℝ) : (Real.cos (Y*s*q):ℂ) = (e (u*q)+e (-u*q))/2 := by
    rw [Complex.ofReal_cos]
    apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).2
    rw [mul_comm, Complex.two_cos]
    have hangle : 2*Real.pi*(u*q)=Y*s*q := by
      dsimp only [u]
      field_simp [Real.pi_ne_zero]
    have hangle' : 2*Real.pi*(-u*q)=-(Y*s*q) := by linarith
    unfold e
    have arg1 : 2*(Real.pi:ℂ)*Complex.I*((u*q:ℝ):ℂ) = ((Y*s*q:ℝ):ℂ)*Complex.I := by
      have h := congrArg Complex.ofReal hangle
      push_cast at h ⊢
      linear_combination Complex.I*h
    have arg2 : 2*(Real.pi:ℂ)*Complex.I*((-u*q:ℝ):ℂ) = -(((Y*s*q:ℝ):ℂ)*Complex.I) := by
      have h := congrArg Complex.ofReal hangle'
      push_cast at h ⊢
      linear_combination Complex.I*h
    rw [arg1,arg2,neg_mul]
  have hscale :
      cosineTest ell hY s = ∫ q in Ioi (0:ℝ), (Real.cos (Y*s*q):ℂ)*e (a*q)*base q := by
    have hscale := integral_comp_mul_left_Ioi'
      (fun x : ℝ => (Real.cos (x*s):ℂ)*testDiv ell Y x) 0 hY
    simp only [mul_zero] at hscale
    rw [cosineTest_apply, ← hscale, ← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    dsimp only
    have hq0 : 0 < q := hq
    have hYq : Y*q/Y=q := by field_simp
    have hb : base q = (chi q:ℂ)/(q:ℂ) := by
      change testDiv 0 1 q=_
      simp [testDiv, spectralTest, spectralMode, e]
    rw [hb]
    simp only [Complex.real_smul, testDiv, spectralTest, spectralMode, hYq]
    push_cast
    rw [show (Y:ℂ)*(q:ℂ)*(s:ℂ)=(Y:ℂ)*(s:ℂ)*(q:ℂ) by ring]
    dsimp only [a]
    field_simp [Complex.ofReal_ne_zero.mpr hY.ne', Complex.ofReal_ne_zero.mpr hq0.ne']
  have hInt (v : ℝ) : IntegrableOn (fun q => e (v*q)*base q) (Ioi (0:ℝ)) := by
    apply base.integrable.norm.integrableOn.mono' (by unfold e; fun_prop)
    exact ae_of_all _ fun q => by rw [norm_mul, P3Period64NativeReconstructionSourceOnly.norm_e, one_mul]
  rw [hscale]
  calc
    _ = ∫ q in Ioi (0:ℝ), (e (-(u-a)*q)*base q+e (-(-u-a)*q)*base q)/2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      dsimp only
      rw [he]
      have h₁ : e (-(u-a)*q)=e (-u*q)*e (a*q) := by
        rw [← e_add]; congr 1; ring
      have h₂ : e (-(-u-a)*q)=e (u*q)*e (a*q) := by
        rw [← e_add]; congr 1; ring
      rw [h₁,h₂]
      ring
    _ = _ := by
      rw [integral_div,integral_add (hInt _) (hInt _),← base_fourier,← base_fourier]

private theorem cosine_two_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) {s : ℝ} (_hs : 0 ≤ s),
      ‖cosineTest ell hY s‖ ≤ C*testWeight 2 (ell 0) ∧
      (Y*s)^2*‖cosineTest ell hY s‖ ≤ C*testWeight 2 (ell 0) := by
  let F : SchwartzMap ℝ ℂ := 𝓕 base
  let A := SchwartzMap.seminorm ℂ 0 0 F
  let B := SchwartzMap.seminorm ℂ 2 0 F
  let D := (2*Real.pi)^2
  have hA (z : ℝ) : ‖F z‖ ≤ A := by
    simpa [A] using SchwartzMap.le_seminorm' ℂ 0 0 F z
  have hB (z : ℝ) : |z|^2*‖F z‖ ≤ B := by
    simpa [B] using SchwartzMap.le_seminorm' ℂ 2 0 F z
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ |(1:ℝ)|^2*‖F 1‖).trans (hB 1)
  let C := 1+A+2*D*(A+B)
  have hD : 0 ≤ D := sq_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith [mul_nonneg (show 0 ≤ 2*D by positivity) (add_nonneg hA0 hB0)]
  refine ⟨C,hC,?_⟩
  intro ell Y hY s hs
  let u := Y*s/(2*Real.pi)
  let a := (ell 0:ℝ)/64
  let m := |(ell 0:ℝ)|
  let w := testWeight 2 (ell 0)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hw : w = (1+m)^2 := rfl
  have hwa : 1 ≤ w := by rw [hw]; exact one_le_pow₀ (by dsimp [m]; linarith [abs_nonneg (ell 0:ℝ)])
  have hma : |a| ≤ m := by dsimp [a,m]; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<64)]; linarith [abs_nonneg (ell 0:ℝ)]
  have ha2 : |a|^2 ≤ w := by
    rw [hw]
    exact pow_le_pow_left₀ (abs_nonneg a) (by linarith) 2
  have hsize : A ≤ C*w := (show A ≤ C by dsimp [C]; nlinarith only [mul_nonneg hD (add_nonneg hA0 hB0)]).trans
    (le_mul_of_one_le_right hC.le hwa)
  have hshift (z : ℝ) (hz : u ≤ |z|+|a|) : (Y*s)^2*‖F z‖ ≤ C*w := by
    have hsum : u^2 ≤ 2*(|z|^2+|a|^2) := by
      have hh := pow_le_pow_left₀ hu hz 2
      nlinarith only [hh, sq_nonneg (|z|-|a|)]
    have hyt : (Y*s)^2 = D*u^2 := by dsimp [D,u]; field_simp [Real.pi_ne_zero]
    rw [hyt]
    calc
      _ ≤ D*(2*(|z|^2+|a|^2))*‖F z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hD) (norm_nonneg _)
      _ = 2*D*(|z|^2*‖F z‖+|a|^2*‖F z‖) := by ring
      _ ≤ 2*D*(B+A*w) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (hB z) (by rw [mul_comm A w]; exact mul_le_mul ha2 (hA z) (norm_nonneg _) (hwa.trans' zero_le_one))) (by positivity)
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left hwa hB0
        have h := mul_le_mul_of_nonneg_left (show B+A*w ≤ (A+B)*w by linarith) (show 0≤2*D by positivity)
        dsimp only [C]
        nlinarith only [h,mul_nonneg (show 0≤1+A by positivity) (zero_le_one.trans hwa)]
  have hpos : u ≤ |u-a|+|a| := by
    simpa only [sub_add_cancel, abs_of_nonneg hu] using abs_add_le (u-a) a
  have hneg : u ≤ |-u-a|+|a| := by
    simpa only [sub_add_cancel, abs_neg, abs_of_nonneg hu] using abs_add_le (-u-a) a
  have hnorm : ‖cosineTest ell hY s‖ ≤ (‖F (u-a)‖+‖F (-u-a)‖)/2 := by
    rw [scaled_cosine ell hY s]
    change ‖(F (u-a)+F (-u-a))/2‖ ≤ _
    rw [norm_div, show ‖(2:ℂ)‖=2 by norm_num]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  refine ⟨hnorm.trans ?_, (mul_le_mul_of_nonneg_left hnorm (sq_nonneg (Y*s))).trans ?_⟩
  · linarith only [(hA (u-a)).trans hsize,(hA (-u-a)).trans hsize]
  · linarith only [hshift (u-a) hpos,hshift (-u-a) hneg]

private theorem cosh_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have h := Real.exp_le_exp.mpr (show -t ≤ t by linarith)
  linarith

private theorem weighted_halfline_bound {f : ℝ → ℝ} {Y C t : ℝ}
    (hY : 0 < Y) (hC : 0 ≤ C) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hf : IntegrableOn f (Ioi 0))
    (hbase : ∀ u, 0 ≤ u → f u ≤ C * Real.exp (t*u))
    (htail : ∀ u, 0 ≤ u → f u ≤ (4*C/Y^2)*Real.exp ((t-2)*u)) :
    ∫ u in Ioi (0:ℝ), f u ≤ 8*C*(1+|Real.log Y|)/(1+Y)*(1+1/Y)^t := by
  have hp : 0 ≤ 4*C/Y^2 := by positivity
  have h2 : 1 ≤ 2-t := by linarith
  have hent (R : ℝ) (hR : 0 ≤ R) :
      ∫ u in Ioi R, f u ≤ (4*C/Y^2)*Real.exp ((t-2)*R) := by
    have he : IntegrableOn (fun u => Real.exp ((t-2)*u)) (Ioi R) :=
      integrableOn_exp_mul_Ioi (by linarith) R
    calc
      _ ≤ ∫ u in Ioi R, (4*C/Y^2)*Real.exp ((t-2)*u) :=
        setIntegral_mono_on (hf.mono_set fun _ hu => hR.trans_lt hu) (he.const_mul _)
          measurableSet_Ioi (fun u hu => htail u (hR.trans hu.le))
      _ = (4*C/Y^2)*(Real.exp ((t-2)*R)/(2-t)) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
        have heq : t-2=-(2-t) := by ring
        rw [heq, neg_div_neg_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_self (by positivity) h2) hp
  by_cases hY1 : 1 ≤ Y
  · have htail0 := hent 0 le_rfl
    simp only [mul_zero,Real.exp_zero,mul_one] at htail0
    have hpow : 1 ≤ (1+1/Y)^t := Real.one_le_rpow (by linarith [one_div_nonneg.mpr hY.le]) ht
    calc
      _ ≤ 4*C/Y^2 := htail0
      _ ≤ 8*C/(1+Y) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hY2 : Y ≤ Y^2 := by nlinarith [mul_nonneg hY.le (sub_nonneg.mpr hY1)]
        have h := mul_le_mul_of_nonneg_left (show 1+Y≤2*Y^2 by linarith) hC
        linarith
      _ ≤ 8*C*(1+|Real.log Y|)/(1+Y) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (Real.log Y)])
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
  · have hYle : Y ≤ 1 := le_of_not_ge hY1
    let R := -Real.log Y
    have hR : 0 ≤ R := neg_nonneg.mpr (Real.log_nonpos hY.le hYle)
    have hEY : Real.exp (-R) = Y := by dsimp only [R]; rw [neg_neg,Real.exp_log hY]
    have hRabs : |Real.log Y| = R := abs_of_nonpos (Real.log_nonpos hY.le hYle)
    have hpow : Real.exp (t*R) ≤ (1+1/Y)^t := by
      have he : Real.exp (t*R) = (Y⁻¹)^t := by
        rw [Real.rpow_def_of_pos (inv_pos.mpr hY),Real.log_inv]
        dsimp only [R]
        rw [mul_comm t]
      rw [he]
      apply Real.rpow_le_rpow (by positivity) _ ht
      rw [one_div]
      linarith
    have hmid : ∫ u in Ioc (0:ℝ) R, f u ≤ C*Real.exp (t*R)*R := by
      have hfR : IntegrableOn f (Ioc (0:ℝ) R) := hf.mono_set fun _ hu => hu.1
      calc
        _ ≤ ∫ _ in Ioc (0:ℝ) R, C*Real.exp (t*R) :=
          setIntegral_mono_on hfR (integrableOn_const (by simp [Real.volume_Ioc]))
            measurableSet_Ioc (fun u hu => (hbase u hu.1.le).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hu.2 ht)) hC))
        _ = _ := by
          rw [setIntegral_const,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith)]
          simp [smul_eq_mul,mul_comm]
    have htR : ∫ u in Ioi R, f u ≤ 4*C*Real.exp (t*R) := by
      refine (hent R hR).trans_eq ?_
      rw [show (t-2)*R=t*R+((-R)+(-R)) by ring,Real.exp_add,Real.exp_add,hEY]
      field_simp
    have hsum : ∫ u in Ioi (0:ℝ), f u ≤ C*(R+4)*Real.exp (t*R) := by
      rw [← Ioc_union_Ioi_eq_Ioi hR,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf.mono_set fun _ hu => hu.1) (hf.mono_set fun _ hu => hR.trans_lt hu)]
      linarith only [add_le_add hmid htR]
    calc
      _ ≤ C*(R+4)*(1+1/Y)^t := hsum.trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ ≤ _ := by
        rw [hRabs]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
        apply (le_div_iff₀ (by positivity : 0 < 1+Y)).2
        have hsmall : C*(R+4)*(1+Y) ≤ C*(R+4)*2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h := mul_le_mul_of_nonneg_left (show (R+4)*2 ≤ 8*(1+R) by linarith) hC
        nlinarith only [h,hsmall]

theorem f041ActualSameExceptional_test_bound :
    ∃ Cexc : ℝ, 0 < Cexc ∧
      ∀ (ell : D4 → ℤ) {Y₀ lambda : ℝ}, 0 < Y₀ → (975:ℝ)/4096 ≤ lambda →
      ‖exceptionalWeight (spectralTest ell Y₀) (tau lambda/2)/
        (Real.cos (Real.pi*(tau lambda/2)):ℂ)‖ ≤
      (Cexc*testWeight 2 (ell 0))*(1+|Real.log Y₀|)/(1+Y₀)*(1+1/Y₀)^(tau lambda) := by
  obtain ⟨C,hC,hcosine⟩ := cosine_two_bounds
  refine ⟨128*C, by positivity, ?_⟩
  intro ell Y₀ lambda hY₀ hLambda
  let t := tau lambda
  let W := C*testWeight 2 (ell 0)
  let g := profile ell hY₀
  let f (u : ℝ) := Real.cosh (t*u)*‖g u‖
  have ht : 0 ≤ t := tau_nonneg lambda
  have ht' : t ≤ 1/2 := (tau_le_seven_thirtyseconds hLambda).trans (by norm_num)
  have hW : 0 ≤ W := by dsimp [W,testWeight]; positivity
  have hf : IntegrableOn f (Ioi 0) := by
    apply (weighted_profile_L1 ell hY₀).integrableOn.mono'
      (by unfold f; exact (by fun_prop : Continuous fun u => Real.cosh (t*u)*‖g u‖).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := hu.le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_right (Real.cosh_le_cosh.mpr ?_) (norm_nonneg _)
    rw [abs_of_nonneg (mul_nonneg ht hu0),abs_of_nonneg hu0]
    exact mul_le_of_le_one_left hu0 (ht'.trans (by norm_num))
  have hbase (u : ℝ) (hu : 0 ≤ u) : f u ≤ W*Real.exp (t*u) := by
    have h := (hcosine ell hY₀ (s := Real.cosh u) (by positivity)).1
    rw [← profile_apply] at h
    have he := cosh_le_exp_of_nonneg (mul_nonneg ht hu)
    dsimp only [f]
    rw [mul_comm W]
    exact mul_le_mul he h (norm_nonneg _) (Real.exp_nonneg _)
  have htail (u : ℝ) (hu : 0 ≤ u) : f u ≤ (4*W/Y₀^2)*Real.exp ((t-2)*u) := by
    have h := (hcosine ell hY₀ (s := Real.cosh u) (by positivity)).2
    rw [← profile_apply] at h
    have hcosh : Real.exp u/2 ≤ Real.cosh u := by
      rw [Real.cosh_eq]
      linarith [Real.exp_nonneg (-u)]
    have hden : (Y₀*Real.exp u/2)^2 ≤ (Y₀*Real.cosh u)^2 := by
      apply pow_le_pow_left₀ (by positivity) _ 2
      have hp := mul_le_mul_of_nonneg_left hcosh hY₀.le
      linarith
    have hsmall : ‖g u‖ ≤ W/(Y₀*Real.exp u/2)^2 := by
      apply (le_div_iff₀ (by positivity)).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hden (norm_nonneg _)).trans h
    calc
      _ ≤ Real.exp (t*u)*(W/(Y₀*Real.exp u/2)^2) :=
        mul_le_mul (cosh_le_exp_of_nonneg (mul_nonneg ht hu)) hsmall
          (norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by
        rw [show (t-2)*u=t*u-(u+u) by ring, Real.exp_sub, Real.exp_add]
        field_simp [hY₀.ne', (Real.exp_pos u).ne']
        norm_num
  have hF := weighted_halfline_bound hY₀ hW ht ht' hf hbase htail
  have hc : 1/2 ≤ Real.cos (Real.pi*(t/2)) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by nlinarith only [mul_le_mul_of_nonneg_left ht' Real.pi_pos.le,Real.pi_pos])
  have hc0 : 0 < Real.cos (Real.pi*(t/2)) := by linarith
  have hi := (exceptional_transform ell hY₀ (a := t/2) (by positivity) (by linarith)).2
  rw [hi, norm_div, norm_mul, show ‖(8:ℂ)‖ = 8 by norm_num,
    Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hn : ‖∫ u in Ioi (0:ℝ), (Real.cosh (2*(t/2)*u):ℂ)*g u‖ ≤ ∫ u in Ioi (0:ℝ), f u := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp only [f]
    rw [show 2*(t/2)*u=t*u by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 8*(∫ u in Ioi (0:ℝ), f u)/(1/2) := by
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) hc0.le).trans
        (div_le_div_of_nonneg_left (by linarith [norm_nonneg (∫ u in Ioi (0:ℝ),
          (Real.cosh (2*(t/2)*u):ℂ)*g u)]) (by norm_num) hc)
    _ ≤ 8*(8*W*(1+|Real.log Y₀|)/(1+Y₀)*(1+1/Y₀)^t)/(1/2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by norm_num)) (by norm_num)
    _ = _ := by dsimp only [W,t]; ring

/-- A single constant for the two classical exceptional coefficients at
the same literal test and spectral parameter. -/
theorem f041ActualSignedExceptional_test_bound :
    ∃ Cexc : ℝ, 0 < Cexc ∧
      ∀ (J₀ : ℕ) (_hJ : 2 ≤ J₀) (opposite : Bool) (ell : D4 → ℤ) {Y₀ lambda : ℝ},
      0 < Y₀ → (975:ℝ)/4096 ≤ lambda →
      ‖if opposite then
          (8:ℂ)*ActualOppositeBesselTransform20261112.kTransform ((tau lambda:ℂ)/2)
            (spectralTest ell Y₀)
        else
          exceptionalWeight (spectralTest ell Y₀) (tau lambda/2)/
            (Real.cos (Real.pi*(tau lambda/2)):ℂ)‖ ≤
      (Cexc*testWeight J₀ (ell 0))*(1+|Real.log Y₀|)/(1+Y₀)*(1+1/Y₀)^(tau lambda) := by
  obtain ⟨Cpos,hCpos,hpos⟩ := f041ActualSameExceptional_test_bound
  obtain ⟨Cneg,hCneg,hweight,hneg⟩ := f041ActualOppositeExceptional_test_bound
  refine ⟨Cpos+Cneg, by positivity, ?_⟩
  intro J₀ hJ opposite ell Y₀ lambda hY₀ hLambda
  let w := testWeight J₀ (ell 0)
  have hbase : 1 ≤ 1+|(ell 0:ℝ)| := by linarith [abs_nonneg (ell 0:ℝ)]
  have hw : 0 ≤ w := by unfold w testWeight; positivity
  have hmono : testWeight 2 (ell 0) ≤ w := pow_le_pow_right₀ hbase hJ
  have widen {A B : ℝ} (h : A ≤ B) :
      A*(1+|Real.log Y₀|)/(1+Y₀)*(1+1/Y₀)^(tau lambda) ≤
        B*(1+|Real.log Y₀|)/(1+Y₀)*(1+1/Y₀)^(tau lambda) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity))
      (Real.rpow_nonneg (by positivity) _)
  cases opposite
  · simp only [Bool.false_eq_true, if_false]
    exact (hpos ell hY₀ hLambda).trans (widen
      ((mul_le_mul_of_nonneg_left hmono hCpos.le).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCneg) hw)))
  · simp only [if_true]
    exact (hneg ell hY₀ hLambda).trans (widen
      ((hweight J₀ ell).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCpos.le) hw)))

end
end ImbalancedChen.Part3.M001
