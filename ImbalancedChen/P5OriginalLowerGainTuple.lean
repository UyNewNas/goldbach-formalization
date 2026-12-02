import ImbalancedChen.P5OriginalLowerGainResidual
import ImbalancedChen.FirstExitAdmittedFrontierTuples

/-!
F089: numerical-appendix.tex, num:third-lower-gain through
num:fifth-lower-gain. Reindex the literal three old-policy gains on
their fully admitted parent frontiers. Only the proved zero-change
noncompact tuples are removed. No new source policy is introduced.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P5OriginalStartsCommonBetaCount

/-- The actual unsigned residual density at the quotient level. -/
def lowerGainResidual (N : ℕ) (Q : List ℕ → ℝ) (pre : List ℕ) : ℝ :=
  if ordinaryRosserResidualLower true pre.length then
    actualSmallRosserMinusDensity N (commonCap N) (pre.headD 0 : ℝ)
      (Q pre / (pre.prod : ℝ))
  else actualSmallRosserPlusDensity N (commonCap N) (pre.headD 0 : ℝ)
      (Q pre / (pre.prod : ℝ))

/-- The new-minus-old residual carries the original rank parity. -/
def lowerGainResidualDifference (S : CompactStart) (m : ℕ) (e : ℚ)
    (rho : ℝ) (k N : ℕ) (pre : List ℕ) : ℝ :=
  (-1 : ℝ)^pre.length *
    (lowerGainResidual N (lowerGainLevel S m e rho (k+1) N) pre -
     lowerGainResidual N (lowerGainLevel S m e rho k N) pre)

theorem lowerGain_ordinary_term_eq_weighted_residual
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (k N : ℕ)
    (pre : List ℕ) :
    actualFrozenFrontierDensityTerm true N (commonCap N)
        (lowerGainLevel S m e rho (k+1) N) pre -
      actualFrozenFrontierDensityTerm true N (commonCap N)
        (lowerGainLevel S m e rho k N) pre =
      (pre.map (fun p : ℕ => 1/((p:ℝ)-1))).prod *
        lowerGainResidualDifference S m e rho k N pre := by
  unfold actualFrozenFrontierDensityTerm lowerGainResidualDifference lowerGainResidual
  simp only [signedTreeCoefficient_evenListLength_eq_negOnePow]
  ring

/-- Exact reindexing of the actual old-policy gains, preserving the
admitted parent at every rank, including rank four's own old cube. -/
theorem actualLowerStageGain_eq_admitted_tuple_sum
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho w : ℝ) (k N : ℕ) :
    actualLowerStageGain S m e rho w k N =
      ∑ p ∈ firstExitAdmittedTuples (k+1)
        (evenFirstExitPolicy (lowerGainPolicy S m e rho k N))
        (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^w)),
        (∏ i, 1/((p i:ℝ)-1)) *
          lowerGainResidualDifference S m e rho k N (List.ofFn p).reverse := by
  unfold actualLowerStageGain
  simp only [lowerGain_ordinary_term_eq_weighted_residual]
  exact firstExitRootFrontier_history_sum_eq_admitted_tuple_sum (k+1)
    (evenFirstExitPolicy (lowerGainPolicy S m e rho k N))
    (fun p : ℕ => 1/((p:ℝ)-1))
    (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^w))
    (roughPrimeUniverse_nodup N (commonCap N) 0 ((N:ℝ)^w))
    (lowerGainResidualDifference S m e rho k N)

/-- Coordinatewise compactness is exactly the genuine slot test on
the reverse tuple history, without testing its unused padded slots. -/
theorem lowerGainResidualDifference_eq_zero_outside
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (k N : ℕ)
    (hk : 2 ≤ k) (hk5 : k+1 ≤ 5) (p : Fin (k+1) → ℕ)
    (hout : ¬ ∀ i, coordinate N (p i) ∈
      Set.Ico (S.epsilon:ℝ) (startCutoff S.start:ℝ)) :
    lowerGainResidualDifference S m e rho k N (List.ofFn p).reverse = 0 := by
  push Not at hout
  obtain ⟨i, hi⟩ := hout
  let j : Fin 5 := ⟨i.val, i.isLt.trans_le hk5⟩
  have hlen : (List.ofFn p).reverse.length = k+1 := by simp
  have hj : j.val < (List.ofFn p).reverse.length := by
    rw [hlen]
    exact i.isLt
  have hcoord : (physicalWord N (List.ofFn p).reverse).getD j.val
      (startCutoff S.start:ℝ) = coordinate N (p i) := by
    unfold physicalWord
    rw [List.reverse_reverse, List.getD_eq_getElem _ _ (by simpa [j] using i.isLt)]
    simp only [List.getElem_map, List.getElem_ofFn]
    rfl
  have hlevel := lowerGainLevel_eq_of_noncompact S m e rho k N
    (List.ofFn p).reverse hk hk5 hlen j hj (by rwa [hcoord])
  unfold lowerGainResidualDifference lowerGainResidual
  rw [hlevel, sub_self, mul_zero]

/-- The exact compact admitted-tuple sum. This is the arithmetic input
to the finite Ico-cell decomposition of the six F089 integrals. -/
theorem actualLowerStageGain_eq_compact_admitted_tuple_sum
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho w : ℝ) (k N : ℕ)
    (hk : 2 ≤ k) (hk5 : k+1 ≤ 5) :
    actualLowerStageGain S m e rho w k N =
      ∑ p ∈ (firstExitAdmittedTuples (k+1)
        (evenFirstExitPolicy (lowerGainPolicy S m e rho k N))
        (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^w))).filter
          (fun p => ∀ i, coordinate N (p i) ∈
            Set.Ico (S.epsilon:ℝ) (startCutoff S.start:ℝ)),
        (∏ i, 1/((p i:ℝ)-1)) *
          lowerGainResidualDifference S m e rho k N (List.ofFn p).reverse := by
  rw [actualLowerStageGain_eq_admitted_tuple_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _hp
  split_ifs with hp
  · rfl
  · rw [lowerGainResidualDifference_eq_zero_outside S m e rho k N hk hk5 p hp,
      mul_zero]

/-- The three signs and Rosser parities are the literal ones of the
frozen third/fourth/fifth lower gain integrands. -/
theorem lowerGainResidualDifference_three
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (pre : List ℕ) (hlen : pre.length = 3) :
    lowerGainResidualDifference S m e rho 2 N pre =
      actualSmallRosserPlusDensity N (commonCap N) (pre.headD 0 : ℝ)
        (lowerGainLevel S m e rho 2 N pre / (pre.prod:ℝ)) -
      actualSmallRosserPlusDensity N (commonCap N) (pre.headD 0 : ℝ)
        (lowerGainLevel S m e rho 3 N pre / (pre.prod:ℝ)) := by
  unfold lowerGainResidualDifference lowerGainResidual ordinaryRosserResidualLower
  rw [hlen]
  norm_num

theorem lowerGainResidualDifference_four
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (pre : List ℕ) (hlen : pre.length = 4) :
    lowerGainResidualDifference S m e rho 3 N pre =
      actualSmallRosserMinusDensity N (commonCap N) (pre.headD 0 : ℝ)
        (lowerGainLevel S m e rho 4 N pre / (pre.prod:ℝ)) -
      actualSmallRosserMinusDensity N (commonCap N) (pre.headD 0 : ℝ)
        (lowerGainLevel S m e rho 3 N pre / (pre.prod:ℝ)) := by
  unfold lowerGainResidualDifference lowerGainResidual ordinaryRosserResidualLower
  rw [hlen]
  norm_num

theorem lowerGainResidualDifference_five
    (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ)
    (pre : List ℕ) (hlen : pre.length = 5) :
    lowerGainResidualDifference S m e rho 4 N pre =
      actualSmallRosserPlusDensity N (commonCap N) (pre.headD 0 : ℝ)
        (lowerGainLevel S m e rho 4 N pre / (pre.prod:ℝ)) -
      actualSmallRosserPlusDensity N (commonCap N) (pre.headD 0 : ℝ)
        (lowerGainLevel S m e rho 5 N pre / (pre.prod:ℝ)) := by
  unfold lowerGainResidualDifference lowerGainResidual ordinaryRosserResidualLower
  rw [hlen]
  norm_num

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

