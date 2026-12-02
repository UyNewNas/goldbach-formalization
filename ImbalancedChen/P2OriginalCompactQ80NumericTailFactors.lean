import ImbalancedChen.P2OriginalCompactQ80FixedBindings

/-! Exact original fixed-cost tail log32 and interval factors, independent
of the remaining actual dInteger 10 computation. -/
namespace ImbalancedChen.P2OriginalCompactQ80NumericTailFactors
open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalCompactQ80ArithmeticSourceOnly
open Certificates.P2HistoricQ80DefectLookup
open Certificates.P2HistoricI80DivisionSoundness

private theorem ratio_point_exact : I80.point (rho/cutoff) = ⟨23926656846539535749393066,23926656846539535749393067⟩ := by
  rw [point_constructor_source]
  norm_num [rho,cutoff,scale,up]

set_option maxRecDepth 12000 in
theorem tail_log_exact : logI (rho/cutoff) = ⟨3608959069377754403556372,3608959069377754403556699⟩ := by
  rw [logI,ratio_point_exact]
  rfl

private theorem two_point_exact : I80.point 2 = ⟨2417851639229258349412352,2417851639229258349412352⟩ := by
  rw [point_constructor_source]
  norm_num [scale,up]

theorem tail_polynomial_exact :
    (((logI (rho/cutoff)).mul (logI (rho/cutoff))).add
      ((I80.point 2).mul (logI (rho/cutoff)))).add (I80.point 2) =
      ⟨20409454443430833047697785,20409454443430833047700392⟩ := by
  rw [tail_log_exact,two_point_exact]
  simp only [mul_source,I80.add]
  rfl

theorem tail_denominator_exact :
    I80.point ((rho-cutoff)^2) = ⟨42690402888096386938265,42690402888096386938266⟩ := by
  rw [point_constructor_source]
  norm_num [rho,cutoff,scale,up]

end ImbalancedChen.P2OriginalCompactQ80NumericTailFactors
