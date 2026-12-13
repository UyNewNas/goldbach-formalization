import ImbalancedChen.P1OriginalVariableFourthFullActivePositiveLimit
import ImbalancedChen.P1OriginalFourthArchiveWireSource

/-! V4 F026.rev1: common positive compact residual window for the actual
original fourth archive, on one original adopted source branch.
The two caps are not independent inputs. Both are determined by the same
source branch and actual licensed original rows. No fifth-layer change.
SOURCE_ONLY until the historical dependencies are restored and replayed. -/

namespace ImbalancedChen.V4F026
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical BigOperators
open HistoricalThirdCoarse
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalVariableFourthContinuation
open P1OriginalVariableFourthFullSourceActivation (Label branchSeed sourceBranch)
open P1OriginalVariableFourthFullActivePositiveLimit
open P1OriginalVariableFourthBoundedSourceLimit
open P1FourthFullCellIntegral
open P1OriginalCoarseContinuation P1OriginalFourthLimit P1OriginalFourthIntegral

/-- Both physical quotient parameters lie in a single compact window.
The cutoff is the original archive support floor, not an arbitrary
uniform margin away from residual one. -/
theorem original_branch_pair_window
    (e chi : ℝ) (m : ℕ) (omega : ℝ) (label : Label m)
    (N : ℕ) (hN : 1 < N) (p : Fin 4 → ℕ)
    (hp : p ∈ actualPrimeBoxTuples N (fun _ : Fin 4 => (3 / 200 : ℝ))
      (fun _ => (19 / 96 : ℝ)))
    (hbranch : actualPrimeTupleLog N p ∈ sourceBranch e chi m omega label) :
    let t := actualPrimeTupleLog N p
    let old := branchSeed e chi m label
    let new := producerProfile4 e originalRows4 originalAdmission4 old t
    let ceiling := max old (VariableEnvelope.cap - 2 * e)
    let T := HistoricalThirdCoarse.P1OriginalUpperResidual.residualWindow
      (3 / 200) (19 / 96) ceiling
    IsCompact T ∧
      (actualRosserQuotientParameters (N : ℝ) (∏ i, p i : ℕ)
        (p 3 : ℝ) old ∈ T) ∧
      (actualRosserQuotientParameters (N : ℝ) (∏ i, p i : ℕ)
        (p 3 : ℝ) new ∈ T) := by
  let t := actualPrimeTupleLog N p
  let old := branchSeed e chi m label
  let new := producerProfile4 e originalRows4 originalAdmission4 old t
  let ceiling := max old (VariableEnvelope.cap - 2 * e)
  have hbox := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp
  have hpos : ∀ i, 0 < p i := fun i => (hbox.1 i).1.pos
  have ht (i : Fin 4) : 0 ≤ t i :=
    (by norm_num : (0 : ℝ) ≤ 3 / 200).trans (mem_logPrimeBox.mp hbox.2 i).1
  have hlo : (3 / 200 : ℝ) ≤ t 3 := (mem_logPrimeBox.mp hbox.2 3).1
  have hhi : t 3 ≤ (19 / 96 : ℝ) := (mem_logPrimeBox.mp hbox.2 3).2.le
  have hlegal : (∑ i, t i) + t 3 < old := by
    simpa only [t, old, show (Fin.last 3 : Fin 4) = 3 by decide] using
      sourceBranch_plus_legal e chi m omega label hbranch
  have hraise : new ∈ Icc old ceiling :=
    producerProfile_mem_interval e old originalRows4 originalAdmission4 t
  refine ⟨HistoricalThirdCoarse.P1OriginalUpperResidual.residualWindow_isCompact _ _ _, ?_, ?_⟩
  · exact HistoricalThirdCoarse.P1OriginalUpperResidual.quotientParameters_mem_window
      (3 / 200) (19 / 96) ceiling N p hpos old ht hlo hhi
      (by linarith) (le_max_left _ _)
  · exact HistoricalThirdCoarse.P1OriginalUpperResidual.quotientParameters_mem_window
      (3 / 200) (19 / 96) ceiling N p hpos new ht hlo hhi
      (by linarith [hraise.1]) hraise.2

/-- One threshold for the two actual caps on the original branch.
The positive-box residual approximation is two-sided; no finite
monotonicity of Rosser sums or continuity of the moving cap is assumed. -/
theorem exists_original_branch_pair_error
    (e chi : ℝ) (m : ℕ) (omega : ℝ) (label : Label m)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ cap : ℕ, (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ) →
      ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin 4 => (3 / 200 : ℝ))
        (fun _ => (19 / 96 : ℝ)),
      actualPrimeTupleLog N p ∈ sourceBranch e chi m omega label →
      let t := actualPrimeTupleLog N p
      let old := branchSeed e chi m label
      let new := producerProfile4 e originalRows4 originalAdmission4 old t
      |(fourthTuplePlusResidualP1 N cap old p -
          fourthTuplePlusResidualP1 N cap new p) -
        (extendedProfile old t - extendedProfile new t)| < eta := by
  let old := branchSeed e chi m label
  let ceiling := max old (VariableEnvelope.cap - 2 * e)
  obtain ⟨N0,hN0,H⟩ := exists_tuplePlus_bounded_levels_threshold
    (3 / 200) (19 / 96) old ceiling (by norm_num) (eta / 2) (by linarith)
  refine ⟨N0,hN0,?_⟩
  intro N hN hEven cap hc p hp hbranch
  let t := actualPrimeTupleLog N p
  let new := producerProfile4 e originalRows4 originalAdmission4 old t
  have hlegal : (∑ i, t i) + t (Fin.last 3) < old :=
    sourceBranch_plus_legal e chi m omega label hbranch
  have hraise : new ∈ Icc old ceiling :=
    producerProfile_mem_interval e old originalRows4 originalAdmission4 t
  have ho := H N hN hEven cap hc p hp old
    ⟨le_rfl,le_max_left _ _⟩ hlegal.le
  have hn := H N hN hEven cap hc p hp new hraise (hlegal.le.trans hraise.1)
  dsimp only
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp ho).1,(abs_lt.mp hn).2],
    by linarith [(abs_lt.mp ho).2,(abs_lt.mp hn).1]⟩

end
end ImbalancedChen.V4F026
