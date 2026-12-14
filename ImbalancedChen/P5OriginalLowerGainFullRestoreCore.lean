import ImbalancedChen.P5OriginalLowerGainFullLimit
import ImbalancedChen.P5OriginalLowerSourceRestoreCore

/-! F089: the six full original-history gains and the certified original
source-bank restoration on one actual finite policy and the same rho. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology

/- F089 terminal composition: restore on the caller's SAME rho.
   Reuses the existing original source-bank restoration supplier.
   No new source rows, cap definitions, numerical certificates, or N-limit
   argument: the proof below is the original finite-sum consumer with
   its existential rho selection replaced by the caller's rho/history. -/

open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount

/-- Decreasing rho preserves every row's inherited root-history gate.
No positivity is needed for this implication; callers may in particular
use it at any positive rho below the common history witness. -/
theorem sourceBank_history_of_le {rho rhoH : ℝ} (hle : rho ≤ rhoH)
    (hhistH : ∀ box ∈ sourceBank,
      m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rhoH) :
    ∀ box ∈ sourceBank,
      m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rho := by
  intro box hbox
  exact (hhistH box hbox).trans (sub_le_sub_left hle (249/448:ℝ))

/-- The original source-bank restoration N-limit on a prescribed rho.
Both actual policies use originalLowerSourceTable S m e rho and the
same inherited baselineCap rho. The caller supplies the already
certified source-bank history at that exact rho. -/
theorem tendsto_originalLowerSource_restore_at_rho {m : ℕ} (S : CompactStart)
    (e : ℚ) (hepos : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (hS : S.start = .second) (he : (S.epsilon : ℝ) ≤ 1/25)
    (rho : ℝ) (hr : 0 < rho) (hrMax : rho ≤ 1/2500)
    (hhist : ∀ box ∈ sourceBank,
      m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rho) :
    let T := originalLowerSourceTable S m e rho
    let old := fun N => retainEven (compactPlan S T rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
    Tendsto (fun N : ℕ =>
      (rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S T rho N) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (∑ box ∈ sourceBank, ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ),
        restoreKernel (restoreCap box) t)) := by
  dsimp only
  let T := originalLowerSourceTable S m e rho
  let old := fun N => retainEven (compactPlan S T rho)
    (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
  let pick := fun N box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))
  let Q := fun (N : ℕ) box (_ : List ℕ) => (N : ℝ)^(qCap box (winningCode box) : ℝ)
  have hlim := tendsto_finsetSum sourceBank (fun box hbox => by
    obtain ⟨ho,hl,hh,_,hc,hFull,hSel,ha0,ha1⟩ := sourceBank_row box hbox
    have hg := m800_region_legal box (qMask (winningCode box)) rho
      (qCap box (winningCode box) : ℝ) (qA0 box : ℝ) (qA1 box : ℝ)
      hr.le hrMax ho hl hh (hhist box hbox) hc hFull hSel ha0 ha1
    exact tendsto_originalLowerSource_restored_slab (m:=m) S e rho (1/25)
      (qCap box (winningCode box) : ℝ) hepos hr.le hmesh hS (by norm_num)
      (by norm_num) he (m800Lo5 box) (m800Hi5 box) m800Forms
      (m800Bounds box (qA0 box : ℝ) (qA1 box : ℝ)) m800Forms_ne_zero
      (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2.1)
      (fun t ht => (hg t ht).2.2.1) (fun t ht => (hg t ht).2.2.2))
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro N
  have hdisj : ∀ pre : List ℕ, pre.length = 4 →
      ∀ i ∈ sourceBank, ∀ j ∈ sourceBank, i ≠ j → pick N i pre = true → pick N j pre = false := by
    intro pre _ i _ j _ hij hi
    apply Bool.eq_false_iff.mpr
    intro hj
    exact (Set.disjoint_left.mp (m800Region_disjoint hij (qA0 i : ℝ) (qA1 i : ℝ)
      (qA0 j : ℝ) (qA1 j : ℝ))) (decide_eq_true_eq.mp hi) (decide_eq_true_eq.mp hj)
  change (∑ box ∈ sourceBank, (rawFullStart N (cutoffH N)
      (restoredStartRetain (old N) (pick N box) (Q N box)) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N) =
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (old N) (restoreFamilyPick sourceBank (pick N))
          (restoreFamilyLevel sourceBank (pick N) (Q N))) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N
  rw [rawFullStart_restoration_finset sourceBank N (cutoffH N) (old N) (pick N) (Q N) hdisj,
    Finset.sum_mul, Finset.sum_div]

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
