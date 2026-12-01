import ImbalancedChen.P3BM001PrimitivePrincipalVariance
import ImbalancedChen.P3BM001ActualDispersionAssembly

/-!
Use the original family-wide auxiliary Siegel–Walfisz property in the
already proved actual Gevrey Cauchy estimate. The two signed Fourier
terms and the exact-product correction are untouched.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

/-- The locked actual-block Cauchy bound after paying the principal
variance with the original auxiliary-coprimality Siegel–Walfisz estimate. -/
theorem exists_fixedCutoff_cauchy_E1E2_of_uniformAuxiliarySW
    {ι : Type*} (F : ι → MediumAtom) (B C0 A : ℕ) (sigma kappa c0 : ℝ)
    (hsigma : 0 < sigma) (hc0 : 0 < c0)
    (hAdm : ∀ i, MediumAdmissible B sigma kappa c0 (F i))
    (hSW : UniformAuxiliarySW F C0) :
    ∃ C : ℝ, 0 < C ∧ ∃ sep : ℕ, ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale → ∀ j k : ℕ,
        let d := F i
        let T := d.U/(Real.log d.scale)^sep
        ‖actualDyadicSignedBlock d j k - actualDyadicExactProductCorrection d j k‖^2 ≤
          (4*d.V*(d.Q1*(2 : ℝ)^j)*(1+Real.log (2*d.V))^(2^(2*B)-1)) *
            (-2*d.V*(actualDyadicRetainedCrossE1 d j k).re +
              d.V*(actualSquareE2 d j k T).re +
              C*d.V*d.U^2/(d.Q1*(2 : ℝ)^j*(Real.log d.scale)^A)) := by
  obtain ⟨CP,hCP,xP,_,hP⟩ := uniformAuxiliarySW_actualPrimitiveDyadicPrincipalVariance
    F B C0 sigma kappa c0 hsigma hAdm hSW (A : ℝ)
    GevreyCutoff.cutoff (fun t => GevreyCutoff.cutoff_mem_Icc t)
  obtain ⟨CA,hCA,sep,xA,hxA,hA⟩ :=
    exists_actualDyadicSignedBlock_fixedCutoff_cauchy_E1E2 B A sigma kappa c0 hsigma hc0
  refine ⟨CA+CP, by positivity, sep, max xP xA, hxA.trans_le (le_max_right _ _), ?_⟩
  intro i hi j k
  dsimp only
  let d := F i
  let Y := d.Q1*(2 : ℝ)^j
  let T := d.U/(Real.log d.scale)^sep
  let L := 4*d.V*Y*(1+Real.log (2*d.V))^(2^(2*B)-1)
  let E := -2*d.V*(actualDyadicRetainedCrossE1 d j k).re + d.V*(actualSquareE2 d j k T).re
  let P := actualPrimitiveDyadicPrincipalVariance d j k GevreyCutoff.cutoff
  let R := d.V*d.U^2/(Y*(Real.log d.scale)^A)
  have hp := hP i ((le_max_left _ _).trans hi) j k
  have hPr : P.re ≤ CP*R := by
    have hp' := (Complex.re_le_norm P).trans hp
    rw [Real.rpow_natCast] at hp'
    exact hp'.trans_eq (by dsimp only [R,Y,d]; ring)
  have ha : ‖actualDyadicSignedBlock d j k - actualDyadicExactProductCorrection d j k‖^2 ≤
      L*(P.re + E + CA*d.V*d.U^2/(Y*(Real.log d.scale)^A)) := by
    convert hA d (hAdm i) ((le_max_right _ _).trans hi) j k using 1
    dsimp only [L,P,E,Y,T]
    ring
  have hV : 1 ≤ d.V := (hAdm i).2.1
  have hQ : 1 ≤ d.Q1 := (hAdm i).2.2.1
  have hlog : 0 ≤ Real.log (2*d.V) := Real.log_nonneg (by linarith)
  have hL : 0 ≤ L := by dsimp only [L,Y]; positivity
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ hL)
  calc
    _ ≤ CP*R + E + CA*d.V*d.U^2/(Y*(Real.log d.scale)^A) :=
      add_le_add (add_le_add hPr le_rfl) le_rfl
    _ = E + (CA+CP)*d.V*d.U^2/(Y*(Real.log d.scale)^A) := by dsimp only [R]; ring

end
end ImbalancedChen.Part3.M001
