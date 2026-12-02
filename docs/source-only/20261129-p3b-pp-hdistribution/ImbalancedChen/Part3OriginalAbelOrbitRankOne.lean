import ImbalancedChen.Part3OriginalPrescribedAbelOrbit
import ImbalancedChen.Part3ActualMarkedBruhatTest

/-! The original negative-rank test in the physical two-probe kernel. -/
namespace ImbalancedChen.Part3.OriginalAbelOrbit

noncomputable section
open Set MeasureTheory Complex
open P3Period64NativeReconstructionSourceOnly (e)
open ActualMarkedBruhatTest20261112 CompactCuspGeometricFubini20261025a

private lemma opposite_phase (x v : ℝ) : star (e (-x)*e v)=e (x-v) := by
  simp only [e,←Complex.exp_add,Complex.star_def,←Complex.exp_conj,map_add,map_mul,map_neg,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,Complex.ofReal_sub]
  congr 1; ring

/-- The atom entering a physical Gram is linear in ψ and conjugate-linear
in φ. Nonpositive first heights in the old full-line integral contribute zero. -/
theorem rank_one (ψ φ : ℝ→ℂ) (hψ : tsupport ψ ⊆ Ioi (0:ℝ)) (q : ℝ) :
    induced (fun a b => ψ a*star (φ b)) q=orbitTest (-1) ψ φ q := by
  let k := (q/(4*Real.pi))^2
  have point (x a : ℝ) : (Ioi (0:ℝ)).indicator (plane (fun a b => ψ a*star (φ b)) k x) a =
      star (orbitTestKernel (-1) ψ φ k x a) := by
    by_cases ha : 0<a
    · have hm : a ∈ Ioi (0:ℝ) := ha
      rw [indicator_of_mem hm]
      rw [plane,←opposite_phase x (k*x/(x^2+a^2))]
      simp only [orbitTestKernel,radialWeight,Complex.real_smul,star_mul',
        Int.cast_neg,Int.cast_one,neg_neg,one_mul,Complex.star_def,Complex.conj_ofReal,
        starRingEnd_self_apply]
      ring
    · have hm : a ∉ Ioi (0:ℝ) := ha
      have z : ψ a=0 := image_eq_zero_of_notMem_tsupport (fun t => hm (hψ t))
      rw [indicator_of_notMem hm]
      simp [z,orbitTestKernel,radialWeight]
  simp only [induced,orbitTest,Complex.real_smul]
  congr 1
  change (∫x,∫a in Ioi (0:ℝ),plane _ k x a) = _
  simp_rw [←integral_indicator measurableSet_Ioi,point,Complex.star_def,integral_conj]
  rfl


end
end ImbalancedChen.Part3.OriginalAbelOrbit
