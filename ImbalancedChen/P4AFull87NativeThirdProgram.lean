import ImbalancedChen.P4AFull87NativeThirdProgramCore
import ImbalancedChen.P4AFull87DataSeedHistory
import ImbalancedChen.P4AFull87OrdinaryAdmissionDeletion

/-! The complete own-third source program, including the actual half-open
historical Gamma table, its rank-three rough activation, and both corrected
above-mu alternatives. No tag is added to the occupied rectangular cells. -/
namespace ImbalancedChen.P4AFull87NativeThirdProgram
noncomputable section
open scoped Classical BigOperators
open P1FiniteAffineDecisionProgram P4AOriginalFourthFifthAffinePrograms
open P5OriginalCommonRefinedConstructor P5OriginalAboveMuThirdLowerPhysicalCoefficient
open P4AFull87VariableSeedHistory P4AFull87ActualAffineDeletion
open P4AUpperTaggedParityCompiler P4AUpperTaggedFrozenAdmissionCatalogue
open P2CanonicalWallFullResidualPayment

theorem data_complete_on_modulus (d : OriginalData) (N cap x : ℕ) (hN : 1 < N)
    (omega v : ℝ) (hx : x ∈ «universe» N cap ((N:ℝ)^omega) ((N:ℝ)^v))
    (hr : 6 ≤ x.primeFactorsList.length) :
    (complete d).eval (coords N 6 x.primeFactorsList.reverse) =
      P4AOriginalFull87DataPolicy.currentSixthExponent d (N:ℝ) (rosserAncestor 6 x.primeFactorsList) := by
  let pre := rosserAncestor 6 x.primeFactorsList
  have h6 : pre.length=6 := by simp [pre,Nat.min_eq_left hr]
  have h3 : (rosserAncestor 3 pre).length=3 := by simp [h6]
  have hx3 : 3 ≤ x.primeFactorsList.length := by omega
  have hpre : rosserAncestor 3 pre = (List.ofFn (canonicalPrefix 3 x)).reverse := by
    rw [P4AFull87OrdinaryAdmissionDeletion.reversed_prefix x 3 hx3,pre,rosserAncestor_nested 3 6 (by omega)]
  have hp : 0 < primeHistoryTuple 3 (rosserAncestor 3 pre) 2 := by
    rw [hpre]
    simpa [primeHistoryTuple] using canonicalPrefix_pos hx hx3 (2 : Fin 3)
  rw [canonical_coords _ _ _ hr, ← P4AFull87SamePieceCapVariation.coord_ancestor hr N]
  apply P4AFull87DataSeedHistory.data_variableCompleteProgram_at_history d (N:ℝ) _ pre h6
  exact (native_exact d (N:ℝ) (by exact_mod_cast hN) pre h3 hp).symm

end
end ImbalancedChen.P4AFull87NativeThirdProgram
