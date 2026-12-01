import ImbalancedChen.P3BM001ActualSquareE2Tail
import ImbalancedChen.P3BM001ActualSquareGramComparison
import ImbalancedChen.P3BM001ActualSquareRough
import ImbalancedChen.P3BM001ActualSquareCommonAlpha
import ImbalancedChen.P3BM001ActualSquarePayments

/-!
# Reconstruction of the original Gevrey S3' square

The exact signed clean partition is assembled with the full Gram zero
mode and the retained signed E2. The nonzero frequency remains in its
physical fixed-d normalization.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter MeasureTheory
open scoped BigOperators Topology

/-- Manuscript E2 on the actual retained signed window. Each fixed-d E3
contribution has the separate reciprocal d. -/
def actualSquareE2 (a : MediumAtom) (j k : ℕ) (T : ℝ) : ℂ :=
  ∑ d ∈ dyadicCarrier j,
    (((1 : ℝ)/(d : ℝ)) : ℂ) *
      actualSquareRetainedE3FixedD a d k T (actualSquareE2Cutoff a j k)

/-- Exact nonzero normalization of the physical retained square, with
the same V, cutoff and signed fixed-d E3 terms. -/
theorem actualSquareRetainedCRT_eq_V_mul_actualSquareE2
    (a : MediumAtom) (j k : ℕ) (T : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    actualSquareRetainedCRT a j k T (actualSquareE2Cutoff a j k) =
      (a.V : ℂ) * actualSquareE2 a j k T := by
  have hU := hAdm.1
  have hV := hAdm.2.1
  have hQ := hAdm.2.2.1
  have hx : 1 ≤ a.scale := by
    unfold MediumAtom.scale
    simpa only [one_mul] using mul_le_mul hU hV (by norm_num : (0:ℝ) ≤ 1)
      (zero_le_one.trans hU)
  have hlog : 0 ≤ Real.log a.scale := Real.log_nonneg hx
  have hH : 0 ≤ actualSquareE2Cutoff a j k := by unfold actualSquareE2Cutoff; positivity
  rw [actualSquareRetainedCRT_eq_E3FixedD a j k T _ hH hAdm]
  unfold actualSquareE2
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [Complex.ofReal_div, Complex.ofReal_one]
  ring

/-- Exact physical decomposition before the five source costs are paid.
The three rejections are the successive disjoint masks of the original
double-deleted pair, and the restored equality is subtracted only once. -/
theorem actualDyadicDispersionS3_eq_fixedCutoff_components
    (a : MediumAtom) (j k : ℕ) (T : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    (actualDyadicDispersionS3 a j k GevreyCutoff.cutoff : ℂ) =
      actualDyadicSquareCRTRows a j k GevreyCutoff.cutoff T (fun L _ => squareCRTZeroMode a.V L) +
      actualSquareFullCRTNonzero a j k T +
      actualSquareRoughRejected a j k GevreyCutoff.cutoff +
      actualSquareCommonAlphaRejected a j k GevreyCutoff.cutoff +
      actualDyadicSquareNear a j k GevreyCutoff.cutoff T -
      actualDyadicSquareRestoration a j k GevreyCutoff.cutoff T := by
  rw [actualDyadicDispersionS3_eq_clean_restored_add_rejected_sub_exact,
    actualDyadicSquareSum_clean_restored_eq_zero_add_nonzero a j k T hAdm]
  rfl

/-- Actual S3' equals the full principal mean plus centered variance
and the signed retained E2, up to arbitrary logarithmic accuracy.
The near rejection and the zero block use the very same separation. -/
theorem exists_actualDyadicSquare_fixedCutoff_log_saving
    (B A : ℕ) (sigma kappa c0 : ℝ) (hsigma : 0 < sigma) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∃ sep : ℕ, ∃ x₀ : ℝ, 1 < x₀ ∧
      ∀ a : MediumAtom, MediumAdmissible B sigma kappa c0 a → x₀ ≤ a.scale → ∀ j k : ℕ,
        let T := a.U/(Real.log a.scale)^sep
        let qpsi := fun q : ℕ => GevreyCutoff.cutoff ((q:ℝ)/a.Q1)
        let h0 : ℝ := ∫ t : ℝ, GevreyCutoff.cutoff t
        ‖(actualDyadicDispersionS3 a j k GevreyCutoff.cutoff : ℂ) -
          (((a.V*h0 : ℝ) : ℂ) *
            (mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
              (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a) qpsi +
             varianceBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
              (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a) qpsi) +
            (a.V : ℂ) * actualSquareE2 a j k T)‖ ≤
          C*a.V*a.U^2/(a.Q1*(2:ℝ)^j*(Real.log a.scale)^A) := by
  obtain ⟨CR,hCR,hRough⟩ := exists_actualSquareRoughRejected_fixedCutoff_log_saving sigma kappa hsigma A
  obtain ⟨CC,hCC,hCommon⟩ := exists_actualSquareCommonAlphaRejected_fixedCutoff_log_saving sigma kappa hsigma A
  obtain ⟨CN,hCN,sep₀,xN,hxN,hNear⟩ :=
    exists_actualDyadicSquareNear_fixedCutoff_pure_log_saving sigma kappa hsigma A
  obtain ⟨CS,hCS,xS,hxS,hRestore⟩ :=
    exists_actualDyadicSquareRestoration_fixedCutoff_log_saving B A sigma kappa c0 hsigma hc0
  obtain ⟨CF,hCF,xF,hxF,hTail⟩ :=
    exists_actualSquareFullCRTNonzero_retained_log_saving A sigma hsigma
  let A' := max A sep₀
  let sep := A'+24
  have hsep : sep₀ ≤ sep := (le_max_right A sep₀).trans (Nat.le_add_right _ _)
  let h0 : ℝ := ∫ t : ℝ, GevreyCutoff.cutoff t
  let CZ : ℝ := 6*(9312*(3:ℝ)^24+160*(3:ℝ)^7)*|h0|
  let C := CZ+CF+CR+CC+CN+CS
  have hfinal : ∀ᶠ x : ℝ in atTop, ∀ a : MediumAtom, a.scale = x →
      MediumAdmissible B sigma kappa c0 a → ∀ j k : ℕ,
        let T := a.U/(Real.log a.scale)^sep
        let qpsi := fun q : ℕ => GevreyCutoff.cutoff ((q:ℝ)/a.Q1)
        ‖(actualDyadicDispersionS3 a j k GevreyCutoff.cutoff : ℂ) -
          (((a.V*h0 : ℝ) : ℂ) *
            (mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
              (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a) qpsi +
             varianceBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
              (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a) qpsi) +
            (a.V : ℂ) * actualSquareE2 a j k T)‖ ≤
          C*a.V*a.U^2/(a.Q1*(2:ℝ)^j*(Real.log a.scale)^A) := by
    filter_upwards [
      eventually_actualDyadicSquareZero_fullGram_logAccuracy (B := B) (kappa := kappa) A' hsigma,
      hRough,hCommon,eventually_ge_atTop xN,eventually_ge_atTop xS,eventually_ge_atTop xF,
      Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with x hZero hR hC hn hs hf hl
    intro a hax hAdm j k
    dsimp only
    let l := Real.log a.scale
    let T := a.U/l^sep
    let qpsi := fun q : ℕ => GevreyCutoff.cutoff ((q:ℝ)/a.Q1)
    let Y := a.Q1*(2:ℝ)^j
    let Z := ((a.V*h0 : ℝ) : ℂ) *
      (mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
        (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a) qpsi +
       varianceBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
        (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a) qpsi)
    let Zclean := actualDyadicSquareCRTRows a j k GevreyCutoff.cutoff T
      (fun L _ => squareCRTZeroMode a.V L)
    let F := actualSquareFullCRTNonzero a j k T
    let Ret := actualSquareRetainedCRT a j k T (actualSquareE2Cutoff a j k)
    let R := actualSquareRoughRejected a j k GevreyCutoff.cutoff
    let K := actualSquareCommonAlphaRejected a j k GevreyCutoff.cutoff
    let N := actualDyadicSquareNear a j k GevreyCutoff.cutoff T
    let S := actualDyadicSquareRestoration a j k GevreyCutoff.cutoff T
    have hU := hAdm.1
    have hV := hAdm.2.1
    have hQ := hAdm.2.2.1
    have hY : 0 < Y := by dsimp only [Y]; positivity
    have hl1 : 1 ≤ l := by simpa only [l,hax] using hl
    have hl0 : 0 < l := zero_lt_one.trans_le hl1
    have hT : 0 < T := by dsimp only [T]; positivity
    have hz0 : ‖Zclean-Z‖ ≤
        a.V*|h0| * (6*(9312*(3:ℝ)^24+160*(3:ℝ)^7)*a.U^2/(Y*l^A')) := by
      simpa only [Zclean,Z,T,sep,qpsi,h0,Y,l,← hax] using hZero a c0 hax hAdm j k
    have hz : ‖Zclean-Z‖ ≤ CZ*a.V*a.U^2/(Y*l^A) := by
      refine hz0.trans ?_
      calc
        _ ≤ a.V*|h0| * (6*(9312*(3:ℝ)^24+160*(3:ℝ)^7)*a.U^2/(Y*l^A)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (le_max_left A sep₀)) hY.le))
            (by positivity)
        _ = _ := by dsimp only [CZ]; ring
    have hRet : Ret = (a.V:ℂ)*actualSquareE2 a j k T :=
      actualSquareRetainedCRT_eq_V_mul_actualSquareE2 a j k T hAdm
    have hFreq : ‖F-Ret‖ ≤ CF*a.V*a.U^2/(Y*l^A) :=
      hTail B kappa c0 a hAdm (by simpa only [hax] using hf) j k T
    have hRoughPay : ‖R‖ ≤ CR*a.V*a.U^2/(Y*l^A) := by
      simpa only [R,Y,l,← hax] using hR B c0 a hax hAdm j k
    have hCommonPay : ‖K‖ ≤ CC*a.V*a.U^2/(Y*l^A) := by
      simpa only [K,Y,l,← hax] using hC B c0 a hax hAdm j k
    have hNearPay : ‖N‖ ≤ CN*a.V*a.U^2/(Y*l^A) :=
      hNear B c0 a hAdm (by simpa only [hax] using hn) j k sep hsep
    have hRestorePay : ‖S‖ ≤ CS*a.V*a.U^2/(Y*l^A) :=
      hRestore a hAdm (by simpa only [hax] using hs) j k T hT
    have hExact : (actualDyadicDispersionS3 a j k GevreyCutoff.cutoff : ℂ) =
        Zclean+F+R+K+N-S :=
      actualDyadicDispersionS3_eq_fixedCutoff_components a j k T hAdm
    have he :
        (actualDyadicDispersionS3 a j k GevreyCutoff.cutoff : ℂ) -
          (Z+(a.V:ℂ)*actualSquareE2 a j k T) =
        (Zclean-Z)+(F-Ret)+R+K+N+(-S) := by
      rw [hExact, ← hRet]
      ring
    change ‖(actualDyadicDispersionS3 a j k GevreyCutoff.cutoff : ℂ) -
      (Z+(a.V:ℂ)*actualSquareE2 a j k T)‖ ≤ C*a.V*a.U^2/(Y*l^A)
    rw [he]
    calc
      _ ≤ ‖Zclean-Z‖+‖F-Ret‖+‖R‖+‖K‖+‖N‖+‖S‖ := by
        have h₁ := norm_add_le (Zclean-Z) (F-Ret)
        have h₂ := (norm_add_le ((Zclean-Z)+(F-Ret)) R).trans (add_le_add h₁ le_rfl)
        have h₃ := (norm_add_le ((Zclean-Z)+(F-Ret)+R) K).trans (add_le_add h₂ le_rfl)
        have h₄ := (norm_add_le ((Zclean-Z)+(F-Ret)+R+K) N).trans (add_le_add h₃ le_rfl)
        simpa only [norm_neg] using
          (norm_add_le ((Zclean-Z)+(F-Ret)+R+K+N) (-S)).trans (add_le_add h₄ le_rfl)
      _ ≤ CZ*a.V*a.U^2/(Y*l^A) + CF*a.V*a.U^2/(Y*l^A) + CR*a.V*a.U^2/(Y*l^A) +
          CC*a.V*a.U^2/(Y*l^A) + CN*a.V*a.U^2/(Y*l^A) + CS*a.V*a.U^2/(Y*l^A) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hz hFreq) hRoughPay)
          hCommonPay) hNearPay) hRestorePay
      _ = _ := by dsimp only [C]; ring
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hfinal
  refine ⟨C, by dsimp only [C,CZ]; positivity, sep, max x₀ 2,
    by linarith [le_max_right x₀ (2:ℝ)], ?_⟩
  intro a hAdm hx j k
  exact hx₀ a.scale ((le_max_left _ _).trans hx) a rfl hAdm j k

end
end ImbalancedChen.Part3.M001
