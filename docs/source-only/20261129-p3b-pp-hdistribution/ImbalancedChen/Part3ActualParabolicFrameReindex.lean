import ImbalancedChen.Part3CharacterEisensteinSeries
import ImbalancedChen.Part3NativeAllCuspInitialMajorant
import ImbalancedChen.Part3ActualInitialPrincipalAutomorphy

/-! Reindex the actual native parabolic Eisenstein sum in the original
normalized observing frame, retaining its width factor and primitive rows. -/
namespace ImbalancedChen.Part3.ActualParabolicIncoming20261110

noncomputable section
open Set Matrix Matrix.SpecialLinearGroup Complex UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open PrimitiveEisensteinParameterAnalytic PrimitiveEisensteinParameterAutomorphy
open CharacterEisensteinSeries PrimitiveRealEisensteinAutomorphy
open Gamma0GeneralCuspWidth20261025a Gamma0GeneralCuspUnitPeriod20261025a
open NativeAllCuspEisenstein20261026b

def inClass (N : ℕ) (g h : SL(2,ℤ)) (v : PrimitivePair) : ℂ := by
  classical
  exact if allowedRow N g ((primitivePairEquiv h).symm v) then 1 else 0

theorem parabolic_reindex (N : ℕ) (hN : 0 < N) (g h : SL(2,ℤ)) (s : ℂ) (z : ℍ) :
    cuspEisenstein N g s (normalizedScaling N hN h • z) =
      (1/2 : ℂ)*widthFactor N g s*∑' v : PrimitivePair,
        inClass N g h v*complexSeed (scaledPoint (cuspWidth N h) (cuspWidth_pos N hN h) z) v s := by
  classical
  let Z := scaledPoint (cuspWidth N h) (cuspWidth_pos N hN h) z
  have hz : normalizedScaling N hN h • z = h • Z := by
    rw [normalizedScaling,mul_smul,integralReal_smul]
    rfl
  rw [cuspEisenstein_eq_widthFactor_mul N hN,hz]
  congr 1
  let S : Set PrimitivePair := {v | allowedRow N g v}
  let F (v : PrimitivePair) : ℂ := complexSeed (h • Z) v s
  change (∑' v : S, F v.1) = _
  rw [tsum_subtype S F]
  rw [← (primitivePairEquiv h).tsum_eq (fun v => inClass N g h v*complexSeed Z v s)]
  apply tsum_congr
  intro v
  by_cases H : allowedRow N g v
  · have hmem : v ∈ S := H
    rw [Set.indicator_of_mem hmem]
    change complexSeed (h • Z) v s = _
    rw [complexSeed_SL2_apply]
    simp [inClass, H]
  · simp [S, Set.indicator, inClass, H]

end
end ImbalancedChen.Part3.ActualParabolicIncoming20261110
