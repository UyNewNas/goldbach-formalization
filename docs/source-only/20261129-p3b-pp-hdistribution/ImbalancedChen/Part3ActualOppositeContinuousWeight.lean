import ImbalancedChen.Part3ActualOppositeBesselTransform

/-! The original continuous weight obtained from the same two physical
probes at the critical-line spectral parameter. -/
noncomputable section
open Set MeasureTheory Complex

namespace ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110

def criticalPoint (t : ℝ) : ℂ := 1/2+Complex.I*t

end ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110

namespace ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110
open ComplexOrderKBridgeSourceOnly ActualCriticalCuspEvaluation20261110

def radial (n : ℤ) (t y : ℝ) : ℂ :=
  2*(Real.sqrt y : ℂ)*complexOrderK (criticalPoint t-1/2) (2*Real.pi*|(n : ℝ)| * y)

end ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110

namespace ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110
open ActualOrdinaryContinuousModes20261110

def radialProbe (m : ℤ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) • (star (ψ y)*radial m t y)

end ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110

namespace ImbalancedChen.Part3.OriginalMarkedArithmeticTrace20261112
open ActualContinuousPoincarePairing20261110

def probeWeight (ψ φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.cosh (Real.pi*t) : ℂ)*(star (radialProbe 1 ψ t)*radialProbe 1 φ t)

end ImbalancedChen.Part3.OriginalMarkedArithmeticTrace20261112

namespace ImbalancedChen.Part3.ActualOppositeBesselTransform20261112
open ActualMarkedBruhatTest20261112 OriginalMarkedArithmeticTrace20261112
open ActualCriticalCuspEvaluation20261110 OriginalContinuousPoincarePackets20261110

theorem induced_weight (ψ φ : ℝ → ℂ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hpψ : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hpφ : tsupport φ ⊆ Ioi (0 : ℝ)) (t : ℝ) :
    oppositeWeight (orbitTest (-1) ψ φ) t=probeWeight ψ φ t := by
  let ν := (t : ℂ)*I
  have c : star ν= -ν := by simp [ν]
  have s : criticalPoint t-1/2=ν := by unfold ν criticalPoint; ring
  have H := (induced_transform ν ψ φ hψ hcψ hpψ hφ hcφ hpφ).2
  rw [c,probe_neg_order] at H
  change 8*(Real.cosh (Real.pi*t) : ℂ)*kTransform ν _ =
    (Real.cosh (Real.pi*t) : ℂ)*(star (orderProbe 1 ψ (criticalPoint t-1/2))*orderProbe 1 φ (criticalPoint t-1/2))
  rw [s,← H]
  ring

end ImbalancedChen.Part3.ActualOppositeBesselTransform20261112
end
