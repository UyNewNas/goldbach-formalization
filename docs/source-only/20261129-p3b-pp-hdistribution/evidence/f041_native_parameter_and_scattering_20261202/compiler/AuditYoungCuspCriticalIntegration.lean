import ImbalancedChen.Part3ActualYoungCuspParameter
import ImbalancedChen.Part3ActualContinuousNativeQuotient

open scoped UpperHalfPlane MatrixGroups
open ImbalancedChen.Part3.ActualCuspDenominatorClasses20261110
open ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110
open ImbalancedChen.Part3.ActualYoungCriticalCusps20261110
open ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110
open ImbalancedChen.Part3.ActualCriticalCuspEvaluation20261110
open ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a

section
variable (N : ℕ) [NeZero N]

example (g : SL(2,ℤ)) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    cuspFamily N (nativeFrameOrbit N g) s z =
      ImbalancedChen.Part3.NativeAllCuspEisenstein20261026b.cuspEisenstein N g s z :=
  cuspFamily_initial N g s hs z

example (a : NativeCusps N) (t : ℝ) (z : ℍ) :
    DifferentiableAt ℂ (fun s => cuspFamily N a s z) (criticalPoint t) :=
  all_cusps_critical N a t z

example (a : NativeCusps N) (t : ℝ) :
    let F := quotientProfile ((youngCuspEquiv N).symm a) t
    Continuous F ∧ Measurable F ∧
      ∀ z : ℍ, F (orbitProjection N z) = cuspFamily N a (criticalPoint t) z := by
  let p := (youngCuspEquiv N).symm a
  exact ⟨quotientProfile_continuous p t, quotientProfile_measurable p t,
    fun z => quotientProfile_projection p t z⟩

end
