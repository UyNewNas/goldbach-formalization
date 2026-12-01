import ImbalancedChen.P5OriginalRestoreM800Volume
import ImbalancedChen.Part5OriginalU34H430LogInterval
import ImbalancedChen.ActualThirdPrefixTailIntegralCore

/-! The directed first-interval lower estimate in one clipped source layer.
No numerical log or volume value is trusted as an analytic premise. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Set MeasureTheory
open MathlibNt.SieveTheory
open scoped Classical BigOperators

def restoreKernel (c : ℝ) (t : Fin 4 → ℝ) : ℝ :=
  4*(Real.log ((c-∑ i,t i)/t 3-1)/((c-∑ i,t i)/t 3)) /
    (t 0*t 1*t 2*t 3^2)

def restoreLayerArg (box : RestoreBox) (c b : ℝ) : ℝ :=
  2+(c-b)/m800Hi box 3

def restoreUpperDenom (box : RestoreBox) : ℝ :=
  m800Hi box 0*m800Hi box 1*m800Hi box 2*(m800Hi box 3)^2

private theorem fbar_mono {x y : ℝ} (hx : 2 ≤ x) (hy : y ≤ 3) (hxy : x ≤ y) :
    Real.log (x-1)/x ≤ Real.log (y-1)/y := by
  have h := thirdTail_lowerFactor_monotone
    (show x ∈ Ici 2 from hx) (show y ∈ Ici 2 from hx.trans hxy) hxy
  rw [suzukiContinuousLowerFactor_firstInterval_eq x hx (by linarith),
    suzukiContinuousLowerFactor_firstInterval_eq y (hx.trans hxy) (by linarith)] at h
  exact le_of_mul_le_mul_left (by simpa only [mul_div_assoc] using h) (by positivity : 0 < 2*Real.exp Real.eulerMascheroniConstant)

private theorem kernel_profile (c : ℝ) (t : Fin 4 → ℝ)
    (ht : ∀ i,0 < t i) (hs : 2 ≤ (c-∑ i,t i)/t 3) (hs3 : (c-∑ i,t i)/t 3 ≤ 3) :
    primeTupleMinusProfile (k:=3) c t * (∏ i,1/t i) = restoreKernel c t := by
  have hg : primeTupleOwnCubeForm (k:=3) t ≤ c := by
    have h := (le_div_iff₀ (ht 3)).mp hs
    change (∑ i,t i)+2*t 3 ≤ c
    linarith
  rw [primeTupleMinusProfile_of_ownCube (k:=3) (ht 3) hg]
  change (2*Real.exp (-Real.eulerMascheroniConstant)/t 3) *
    suzukiContinuousLowerFactor ((c-∑ i,t i)/t 3) *
      (∏ i,1/t i) = restoreKernel c t
  rw [suzukiContinuousLowerFactor_firstInterval_eq _ hs (by linarith),Real.exp_neg,
    Fin.prod_univ_four]
  unfold restoreKernel
  field_simp [ne_of_gt (ht 0),ne_of_gt (ht 1),ne_of_gt (ht 2),ne_of_gt (ht 3)]
  ring

/-- A uniform lower estimate for the entire actual clipped layer, using
the upper box endpoints only in the denominator. The residual interval
and positive source cube are the verified row geometry, not a numerical
integral premise. -/
theorem m800_layer_integral_lower (box : RestoreBox) (a b c : ℝ)
    (hlo : ∀ i,0 < m800Lo box i) (hb : b < c)
    (hR : ∀ t ∈ m800Region box a b,
      t ∈ logPrimeBox (fun _ => (1/25:ℝ)) (fun _ => (19/125:ℝ)) ∧
      2 ≤ (c-∑ i,t i)/t 3 ∧ (c-∑ i,t i)/t 3 ≤ 3) :
    (4*(Real.log (restoreLayerArg box c b-1)/restoreLayerArg box c b) /
      restoreUpperDenom box) * volume.real (m800Region box a b) ≤
        ∫ t in m800Region box a b, restoreKernel c t := by
  let E := m800Region box a b
  let j := restoreLayerArg box c b
  let U := restoreUpperDenom box
  have hu (i : Fin 4) : 0 < m800Hi box i := by
    have h := hlo i
    unfold m800Lo m800Hi at *
    linarith
  have hj : 2 < j := by
    change 2 < 2+(c-b)/m800Hi box 3
    linarith [div_pos (sub_pos.mpr hb) (hu 3)]
  have hU : 0 < U := by
    unfold U restoreUpperDenom
    exact mul_pos (mul_pos (mul_pos (hu 0) (hu 1)) (hu 2)) (pow_pos (hu 3) _)
  have hmeas : MeasurableSet E := measurableSet_primeAffineGateRegion _ _
  have hfin : volume E ≠ ⊤ := by
    have hc : IsCompact {t : Fin 4 → ℝ | ∀ i,t i ∈ Icc (m800Lo box i) (m800Hi box i)} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    apply measure_ne_top_of_subset _ hc.measure_ne_top
    intro t ht i
    exact ⟨(((mem_m800Region box a b t).mp ht).1 i).1.le,
      (((mem_m800Region box a b t).mp ht).1 i).2.le⟩
  have hprofile := (integrableOn_logPrimeBox_test_cube
    (by norm_num : (0:ℝ)<1/25) (primeTupleMinusProfile (k:=3) c)
      (continuousOn_primeTupleMinusProfile (by norm_num : (0:ℝ)<1/25) c)).mono_set
        (show E ⊆ logPrimeBox (fun _ => (1/25:ℝ)) (fun _ => (19/125:ℝ)) from
          fun t ht => (hR t ht).1)
  have hk : IntegrableOn (restoreKernel c) E := hprofile.congr_fun (by
    intro t ht
    exact kernel_profile c t
      (fun i => (hlo i).trans (((mem_m800Region box a b t).mp ht).1 i).1)
      (hR t ht).2.1 (hR t ht).2.2) hmeas
  let C : ℝ := 4*(Real.log (j-1)/j)/U
  have hconst : IntegrableOn (fun _ : Fin 4 → ℝ => C) E :=
    integrableOn_const hfin
  have hpoint (t : Fin 4 → ℝ) (ht : t ∈ E) : C ≤ restoreKernel c t := by
    obtain ⟨hbox,_,hA⟩ := (mem_m800Region box a b t).mp ht
    have htpos (i : Fin 4) : 0 < t i := (hlo i).trans (hbox i).1
    let s := (c-∑ i,t i)/t 3
    have hs : 2 ≤ s := (hR t ht).2.1
    have hs3 : s ≤ 3 := (hR t ht).2.2
    have he : s=2+(c-primeTupleOwnCubeForm (k:=3) t)/t 3 := by
      unfold s primeTupleOwnCubeForm
      change (c-∑ i,t i)/t 3 = 2+(c-((∑ i,t i)+2*t 3))/t 3
      field_simp [(htpos 3).ne']
      ring
    have hdiv : (c-b)/m800Hi box 3 ≤ (c-primeTupleOwnCubeForm (k:=3) t)/t 3 := by
      apply (div_le_div_iff₀ (hu 3) (htpos 3)).mpr
      calc
        (c-b)*t 3 ≤ (c-b)*m800Hi box 3 :=
          mul_le_mul_of_nonneg_left (hbox 3).2.le (sub_nonneg.mpr hb.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hA.le c) (hu 3).le
    have hjs : j ≤ s := by
      rw [he]
      change 2+(c-b)/m800Hi box 3 ≤ _
      linarith only [hdiv]
    have hf := fbar_mono hj.le hs3 hjs
    have hf0 : 0 ≤ Real.log (j-1)/j := by
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have h01 : t 0*t 1 ≤ m800Hi box 0*m800Hi box 1 :=
      mul_le_mul (hbox 0).2.le (hbox 1).2.le (htpos 1).le (hu 0).le
    have h012 : t 0*t 1*t 2 ≤ m800Hi box 0*m800Hi box 1*m800Hi box 2 :=
      mul_le_mul h01 (hbox 2).2.le (htpos 2).le (mul_nonneg (hu 0).le (hu 1).le)
    have hden : t 0*t 1*t 2*t 3^2 ≤ U := by
      unfold U restoreUpperDenom
      exact mul_le_mul h012 (pow_le_pow_left₀ (htpos 3).le (hbox 3).2.le 2)
        (sq_nonneg _) (mul_nonneg (mul_nonneg (hu 0).le (hu 1).le) (hu 2).le)
    have hdpos : 0 < t 0*t 1*t 2*t 3^2 :=
      mul_pos (mul_pos (mul_pos (htpos 0) (htpos 1)) (htpos 2)) (pow_pos (htpos 3) _)
    change 4*(Real.log (j-1)/j)/U ≤ 4*(Real.log (s-1)/s)/(t 0*t 1*t 2*t 3^2)
    calc
      _ ≤ 4*(Real.log (j-1)/j)/(t 0*t 1*t 2*t 3^2) :=
        div_le_div_of_nonneg_left (by positivity) hdpos hden
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hdpos.le
  have h := setIntegral_mono_on hconst hk hmeas hpoint
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h

end

/-- Literal integer downward logarithm certificate from the source:
each of the eight odd-series summands is divided in Nat. -/
def restoreLogFloor (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 8, (2*2^112*(a-2*b)^(2*i+1))/((2*i+1)*a^(2*i+1))

theorem restoreLogFloor_sound (a b : ℕ) (hb : 0<b) (ha : 2*b<a) :
    (restoreLogFloor a b:ℝ)/(2^112:ℝ) ≤ Real.log ((a:ℝ)/b-1) := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have ha' : 2*(b:ℝ)<a := by exact_mod_cast ha
  have hR : 1<(a:ℝ)/b-1 := by
    have h := (lt_div_iff₀ hb').mpr ha'
    linarith
  have hseries := (Part5UpperTables.OriginalU34.log_enclosed_by_odd_series hR 8).1
  have he : (((a:ℝ)/b-1)-1)/(((a:ℝ)/b-1)+1) =
      ((a:ℝ)-2*b)/a := by
    field_simp [hb'.ne',show (a:ℝ)≠0 by linarith]
    ring
  change 2*(∑ i ∈ Finset.range 8, ((((a:ℝ)/b-1)-1)/(((a:ℝ)/b-1)+1))^(2*i+1)/(2*(i:ℝ)+1)) ≤ Real.log ((a:ℝ)/b-1) at hseries
  rw [he] at hseries
  apply le_trans _ hseries
  unfold restoreLogFloor
  push_cast
  rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hd : (((2*2^112*(a-2*b)^(2*i+1))/((2*i+1)*a^(2*i+1)):ℕ):ℝ) ≤
    (((2*2^112*(a-2*b)^(2*i+1):ℕ):ℝ))/(((2*i+1)*a^(2*i+1):ℕ):ℝ) :=
      Nat.cast_div_le
  have h := div_le_div_of_nonneg_right hd (by positivity : (0:ℝ)≤2^112)
  push_cast [Nat.cast_sub (by omega : 2*b≤a)] at h
  calc
    _ ≤ ((2:ℝ)*2^112*((a:ℝ)-2*b)^(2*i+1)/((2*(i:ℝ)+1)*(a:ℝ)^(2*i+1)))/(2^112:ℝ) := by norm_num at h ⊢; exact h
    _ = _ := by
      rw [div_pow]
      field_simp [show (a:ℝ)≠0 by linarith,show 2*(i:ℝ)+1≠0 by positivity]

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

