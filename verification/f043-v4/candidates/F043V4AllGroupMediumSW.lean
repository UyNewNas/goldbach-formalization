import ImbalancedChen.F043V4ActualHBMediumFibre
import ImbalancedChen.P4BOriginalMediumAuxiliaryBound
import ImbalancedChen.P5OriginalChartRoughCutoff

/-!
F043.11.rev1 / F043.6.roles. SOURCE CANDIDATE.
Rank-independent arithmetic/Abel helper ported from the original
P4BOriginalMediumAuxiliaryBound (blob f823cb89bcc280c9fe37f103c17ff8d782b9f34e).
Use the literal pre-HB chart cutoff on the full ordered group list.
Actual all-group caller geometry and retained mode window remain open.
-/
namespace ImbalancedChen.P5Z.F043V4AllGroupMediumSW
noncomputable section
open Classical Filter Set MeasureTheory
open scoped BigOperators Topology
open ImbalancedChen
open Part3 (MediumAtom UniformAuxiliarySW auxiliarySWError)
open Part3.ActualRoughContourParameters20261026b (roughZ)
open Part3.ActualRoughIntervalAllModuliSW20261028 (exists_original_chart_rough_AP_all_moduli)
open ActualSelectedRoughSlotAPDictionary (intervalCarrier clippedUpper selectedCoefficient
  selected_error_eq_clipped selected_error_zero_of_cutoff_before_interval)
open FixedProfileNormalizedLogVariation (retainedProfile profileVariationConstant
  retainedProfile_variation_le retainedProfile_hasDerivAt retainedProfile_contDiffOn)
open RoughExactMeanComplexAbel (complex_Abel_auxiliary_error_norm_le)
open ActualHBDyadicProductWindow (lower)
open HBRightClosedDyadicRoles (Block)
open ActualRoughHeathBrownWords (Role)
open OriginalChartRoughCutoff (argument chartCutoff roughF roughF_mono roughF_upper)
open P4BOriginalMediumHBHead (alpha muRole logRole)
open All16MarkedCommonFineSource All16MarkedFineScalarBudget

theorem normalized_rough_window (A L θ : ℝ) (hA : 0≤A) (hL : 0≤L) (hθ : 0<θ) :
    ∃ C : ℝ,0<C ∧ ∃ x0 : ℝ,1<x0 ∧
    ∀ {x v : ℝ},x0≤x → x≤v → v≤x^2 → ∀ (b : Block),1<(lower b:ℝ) →
    x^θ≤(lower b:ℝ) → 2*(lower b:ℝ)≤x → ∀ (r : Role) (Y τ lo hi : ℝ),
    |τ|≤(Real.log x)^L → (lower b:ℝ)≤lo → lo≤hi → hi≤2*(lower b:ℝ) →
    ∀ k q residue : ℕ,0<k → 0<q → residue.Coprime q →
    ‖auxiliarySWError (intervalCarrier lo hi) (alpha b (roughZ v) Y r τ) k q residue‖≤
      C*(lower b:ℝ)*(k.divisors.card:ℝ)/(Real.log x)^A := by
  obtain ⟨C,hC,x0,hx0,Hraw⟩ := exists_original_chart_rough_AP_all_moduli A L θ hA hL hθ
  let V := profileVariationConstant 1 0
  have hV : 0<V := by
    have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
    dsimp [V,profileVariationConstant]
    positivity
  refine ⟨C*V,mul_pos hC hV,x0,hx0,?_⟩
  intro x v hx hxv hvx b hU1 hU htop r Y τ lo hi hτ hlo hlh hhi k q residue hk hq hres
  let U := (lower b:ℝ)
  let useMu := muRole r
  let E := C*U*(k.divisors.card:ℝ)/(Real.log x)^A
  have hUp : 0<U := zero_lt_one.trans hU1
  have hlog : 0<Real.log x := Real.log_pos (hx0.trans_le hx)
  have hE : 0≤E := by dsimp only [E]; positivity
  have prefix (t : ℝ) (ht : t∈Icc lo hi) :
      ‖auxiliarySWError (intervalCarrier lo t) (selectedCoefficient b useMu (roughZ v) Y τ)
        k q residue‖≤E := by
    by_cases empty : useMu=true ∧ Y≤lo
    · rw [empty.1,selected_error_zero_of_cutoff_before_interval b (roughZ v) Y τ lo t
        hU1 hlo empty.2,norm_zero]
      exact hE
    · have hclip : lo≤clippedUpper useMu Y t := by
        cases hμ : useMu with
        | false => simpa [hμ,clippedUpper] using ht.1
        | true =>
          have hy : lo<Y := lt_of_not_ge (fun h => empty ⟨hμ,h⟩)
          exact le_min ht.1 hy.le
      have hc : clippedUpper useMu Y t≤t := by cases useMu <;> simp [clippedUpper]
      rw [selected_error_eq_clipped b useMu (roughZ v) Y τ lo t hU1 hlo (ht.2.trans hhi)]
      exact Hraw x hx v hxv hvx k q residue hk hq hres useMu τ U lo
        (clippedUpper useMu Y t) hτ hUp hU hlo hclip (hc.trans (ht.2.trans hhi))
          (hc.trans (ht.2.trans (hhi.trans htop)))
  let f := retainedProfile (fun _ : ℝ => (1:ℂ)) (logRole r) U
  have hΦ : ContDiff ℝ 1 (fun _ : ℝ => (1:ℂ)) := contDiff_const
  have hd : ∀ t∈Icc lo hi,DifferentiableAt ℝ f t := fun t ht =>
    (retainedProfile_hasDerivAt hΦ (logRole r) (hUp.trans_le (hlo.trans ht.1))).differentiableAt
  have hf : IntegrableOn (deriv f) (Icc lo hi) :=
    (((retainedProfile_contDiffOn hΦ (logRole r) U).continuousOn_deriv_of_isOpen
      isOpen_Ioi (by norm_num)).mono (fun t ht => hUp.trans_le (hlo.trans ht.1))).integrableOn_Icc
  have ab := complex_Abel_auxiliary_error_norm_le _ k q residue
    (hUp.le.trans hlo) hlh hE f hd hf prefix
  have var := retainedProfile_variation_le hΦ (by norm_num : (0:ℝ)≤1) (le_refl (0:ℝ))
    (fun _ _ => by simp) (fun _ _ => by simp) hU1.le hlo hlh hhi (logRole r)
  change ‖auxiliarySWError (intervalCarrier lo hi)
    (fun n => selectedCoefficient b useMu (roughZ v) Y τ n*f n) k q residue‖≤_
  calc
    _≤E*(‖f hi‖+∫ t in Ioc lo hi,‖deriv f t‖) := ab
    _≤E*V := mul_le_mul_of_nonneg_left var hE
    _=(C*V)*U*(k.divisors.card:ℝ)/(Real.log x)^A := by dsimp [E]; ring

theorem chartCutoff_eq_roughZ (K : ℕ) (Rs : List ℝ) :
    chartCutoff K Rs = roughZ (argument K Rs) := rfl

/-- Uniform scale comparison for the full ordered chart list. The two
chart endpoints are obligations of the actual occupied rectangle. -/
theorem allGroup_chart_argument_bounds (K : ℕ) (Rs : List ℝ) (x : ℝ)
    (hr : Rs.length ≤ K) (hx : 1 < x) (hprod : 0 ≤ Rs.prod)
    (hlo : Rs.prod ≤ (2:ℝ)^(7*K+1)*x)
    (hhi : x ≤ argument K Rs)
    (hlarge : (2:ℝ)^(14*K+3) ≤ x) :
    x ≤ argument K Rs ∧ argument K Rs ≤ x^2 := by
  have hlen : (2:ℝ)^Rs.length ≤ (2:ℝ)^K :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
  have hh : argument K Rs ≤ (2:ℝ)^(6*K+2)*((2:ℝ)^K*((2:ℝ)^(7*K+1)*x)) := by
    unfold argument
    gcongr
  have he : (2:ℝ)^(6*K+2)*((2:ℝ)^K*((2:ℝ)^(7*K+1)*x)) =
      (2:ℝ)^(14*K+3)*x := by
    rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add]
    congr 1
    omega
  refine ⟨hhi, hh.trans ?_⟩
  rw [he,pow_two]
  exact mul_le_mul_of_nonneg_right hlarge (by linarith)

/-- Geometry of the actual normalized head, not an SW premise. -/
structure HeadWindow (theta L : ℝ) (d : MediumAtom) where
  block : Block
  v : ℝ
  role : Role
  cutoff : ℝ
  frequency : ℝ
  alpha_eq : d.alpha = alpha block (roughZ v) cutoff role frequency
  U_eq : d.U = (lower block:ℝ)
  lo_eq : d.intervalLo = d.U
  hi_eq : d.intervalHi = 2*d.U
  U_nonunit : 1 < d.U
  v_lower : d.scale ≤ v
  v_upper : v ≤ d.scale^2
  U_lower : d.scale^theta ≤ d.U
  U_upper : 2*d.U ≤ d.scale
  frequency_bound : |frequency| ≤ (Real.log d.scale)^L

theorem headWindow_carrier {theta L : ℝ} {d : MediumAtom}
    (h : HeadWindow theta L d) :
    d.alphaCarrier = intervalCarrier d.U (2*d.U) := by
  ext p
  have hlo : 0 ≤ d.U := by linarith [h.U_nonunit]
  have hhi : 0 ≤ 2*d.U := by linarith
  simp only [MediumAtom.alphaCarrier,h.lo_eq,h.hi_eq,intervalCarrier,Finset.mem_filter,
    Finset.mem_Icc,Finset.mem_Ioc,Nat.ceil_le,Nat.le_floor_iff hhi,Nat.floor_lt hlo]
  constructor
  · exact fun hh => hh.2
  · exact fun hh => ⟨⟨hh.1.le,hh.2⟩,hh⟩

/-- Exact auxiliary coprime mean, uniform constants for the whole family. -/
theorem uniform_SW_of_headWindows {ι : Type*} (F : ι → MediumAtom)
    {theta L : ℝ} (htheta : 0 < theta) (hL : 0 ≤ L)
    (hF : ∀ i, HeadWindow theta L (F i)) :
    UniformAuxiliarySW F 1 := by
  intro A hA
  obtain ⟨C,hC,x0,hx0,H⟩ := normalized_rough_window A L theta hA.le hL htheta
  refine ⟨C,hC,x0,hx0,?_⟩
  intro i hi k q b hk hq hb
  let d := F i
  let w := hF i
  have hU1 : 1 < (lower w.block:ℝ) := by rw [←w.U_eq]; exact w.U_nonunit
  have hUlo : d.scale^theta ≤ (lower w.block:ℝ) := by rw [←w.U_eq]; exact w.U_lower
  have hUhi : 2*(lower w.block:ℝ) ≤ d.scale := by rw [←w.U_eq]; exact w.U_upper
  have H' := H hi w.v_lower w.v_upper w.block hU1 hUlo hUhi
    w.role w.cutoff w.frequency d.U (2*d.U) w.frequency_bound
    w.U_eq.ge (by linarith [w.U_nonunit])
    (by rw [w.U_eq]) k q b (by omega) (by omega) hb
  change ‖d.auxSWError k q b‖ ≤ _
  unfold MediumAtom.auxSWError
  rw [headWindow_carrier w,w.alpha_eq]
  change ‖auxiliarySWError (intervalCarrier d.U (2*d.U))
    (alpha w.block (roughZ w.v) w.cutoff w.role w.frequency) k q b‖ ≤ _
  simpa only [←w.U_eq,pow_one] using H'

open F043V4ActualHBMediumFibre (atom)

/-- The local F043 atom uses the original full-list cutoff, individual
cutoff and frequency. Geometry is supplied before the arithmetic sum. -/
def actualHeadWindow {t n N m r : ℕ} (eta : ℚ) (rho B A theta L : ℝ)
    (key : Key n m r) (bs : Fin t → Block) (i : Fin t) (C : Block)
    (K : ℕ) (Rs : List ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role)
    (xi : Fin t → ℝ) (D E G : Block)
    (hu : 1 < (lower (bs i):ℝ))
    (hv : (lower (bs i):ℝ)*(lower C:ℝ) ≤ argument K Rs)
    (hv' : argument K Rs ≤ ((lower (bs i):ℝ)*(lower C:ℝ))^2)
    (hlo : ((lower (bs i):ℝ)*(lower C:ℝ))^theta ≤ (lower (bs i):ℝ))
    (hhi : 2*(lower (bs i):ℝ) ≤ (lower (bs i):ℝ)*(lower C:ℝ))
    (hxi : |xi i| ≤ (Real.log ((lower (bs i):ℝ)*(lower C:ℝ)))^L) :
    HeadWindow theta L
      (atom (N := N) eta rho B A key bs i C (chartCutoff K Rs) ys rs xi D E G) where
  block := bs i
  v := argument K Rs
  role := rs i
  cutoff := ys i
  frequency := xi i
  alpha_eq := by rw [chartCutoff_eq_roughZ] <;> rfl
  U_eq := rfl
  lo_eq := rfl
  hi_eq := rfl
  U_nonunit := hu
  v_lower := hv
  v_upper := hv'
  U_lower := hlo
  U_upper := hhi
  frequency_bound := hxi

/-- The same cutoff simultaneously supplies the lower roughness gate
of MediumAdmissible and the original upper Brun/SW threshold. -/
theorem allGroup_rough_cutoff_bounds (K : ℕ) (Rs : List ℝ) {x : ℝ}
    (hx : 1 < x) (hlog : 3 ≤ Real.log (Real.log x))
    (hv : x ≤ argument K Rs) (hv' : argument K Rs ≤ x^2) :
    roughF x ≤ chartCutoff K Rs ∧
      chartCutoff K Rs ≤ x^(2/(Real.log (Real.log x))^3) := by
  exact ⟨roughF_mono hx hlog hv,roughF_upper hx hlog hv hv'⟩

#print axioms allGroup_rough_cutoff_bounds
#print axioms normalized_rough_window
#print axioms chartCutoff_eq_roughZ
#print axioms allGroup_chart_argument_bounds
#print axioms headWindow_carrier
#print axioms uniform_SW_of_headWindows
#print axioms actualHeadWindow
end
end ImbalancedChen.P5Z.F043V4AllGroupMediumSW
