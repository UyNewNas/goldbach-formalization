import ImbalancedChen.P2OriginalSaving19DirectRowIntegral
import ImbalancedChen.P2OriginalSaving19PrefixInterface

/-! F032 G19: integer prefix evaluation of the original rational moments.
The original moment, gap weighting, factor maxima and degree-six formula
are unchanged. Integer data only enter through exact equality checks. -/
namespace ImbalancedChen.P2OriginalSaving19FastMoment
open P2OriginalSaving19HigherMoments P2Winner9HomogeneousRecurrence
open P2OriginalSaving19PrefixInterface
open P2OriginalSaving19Original28918 P2OriginalSaving19RowNumerics
open P2OriginalSaving19Archive P2OriginalSaving19DirectRowIntegral
open P2OriginalLogMomentQ96CheckerSourceOnly
open scoped BigOperators

def fastMoment (w z : Fin 9 → ℕ) (d k : ℕ) : ℚ :=
  ((∑ j : Fin (k+1), ((prefixCoefficients 6 9 z)[k-j.val]?.getD 0) *
      ∑ i : Fin 9, w i * z i ^ j.val : ℕ) : ℚ) /
    ((∑ i : Fin 9, (w i : ℚ)) * ((9+k).choose k : ℚ) * (d : ℚ)^k)

theorem fastMoment_eq (w z : Fin 9 → ℕ) (d : ℕ) (hd : d ≠ 0)
    (k : ℕ) (hk : k ≤ 6) :
    fastMoment w z d k =
      rationalMoment (fun i => (w i : ℚ)) (fun i => (z i : ℚ)/(d : ℚ)) k := by
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hcoeff (j : Fin (k+1)) :
      (((prefixCoefficients 6 9 z)[k-j.val]?.getD 0 : ℕ) : ℚ) =
        completeH (List.ofFn (fun i => (z i : ℚ))) (k-j.val) := by
    apply prefixCoefficient_cast_eq (A := ℚ) completeH
    · intro l; rfl
    · intro a xs l; rfl
    · omega
  unfold fastMoment
  push_cast
  simp_rw [hcoeff]
  rw [rationalMoment_common_denominator _ _ _ hdQ]
  have hnum :
      (∑ j : Fin (k+1), completeH (List.ofFn (fun i => (z i : ℚ))) (k-j.val) *
        ∑ i : Fin 9, (w i : ℚ) * (z i : ℚ)^j.val) =
      ∑ i : Fin 9, (w i : ℚ) * duplicateH (fun r => (z r : ℚ)) i k := by
    simp_rw [duplicateH_author_guard _ _ _ hk, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hnum]

theorem fastMomentOf_eq (v : Fin 9 → QPoint) (g : GeometryRow)
    (j : Fin 10) (w z : Fin 9 → ℕ) (a d : ℕ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hw : ∀ i, gapQ (v i) = (w i : ℚ)/(a : ℚ))
    (hz : ∀ i, 1 - factorsQ (v i) j / topsOf g j = (z i : ℚ)/(d : ℚ))
    (k : ℕ) (hk : k ≤ 6) :
    fastMoment w z d k = momentQOf v g j k := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  unfold momentQOf
  simp_rw [hw, hz]
  rw [fastMoment_eq _ _ _ hd _ hk]
  symm
  simpa only [div_eq_mul_inv, mul_comm] using
    rationalMoment_gap_scale (fun i => (w i : ℚ))
      (fun i => (z i : ℚ)/(d : ℚ)) (a : ℚ)⁻¹ (inv_ne_zero haQ) k

theorem factorFloor_fast_eq (v : Fin 9 → QPoint) (g : GeometryRow)
    (j : Fin 10) (w z : Fin 9 → ℕ) (a d : ℕ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hw : ∀ i, gapQ (v i) = (w i : ℚ)/(a : ℚ))
    (hz : ∀ i, 1 - factorsQ (v i) j / topsOf g j = (z i : ℚ)/(d : ℚ)) :
    factorFloorQ80 (fastMoment w z d) = factorFloorQ80 (momentQOf v g j) := by
  unfold factorFloorQ80 gapEvaluator
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < 5 := Finset.mem_range.mp hi
  rw [fastMomentOf_eq v g j w z a d ha hd hw hz (i+2) (by omega),
    fastMomentOf_eq v g j w z a d ha hd hw hz 1 (by omega)]

#print axioms factorFloor_fast_eq
end ImbalancedChen.P2OriginalSaving19FastMoment
