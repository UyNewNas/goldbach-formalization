import ImbalancedChen.P1ActualUpperClosedParameterUniformity
import ImbalancedChen.P1OriginalCoarseUpperResidualUniformity

/-! V4 F026.rev1: actual rank-four quotient levels on the initial strip.
The same physical tuple, target, enumeration cap and original level are
used on both sides. This is not a new admission policy or a full F026
limit. The common original frontier remains the round9 obligation. -/

namespace ImbalancedChen.V4F026
noncomputable section
open scoped BigOperators
open Filter Topology MathlibNt.SieveTheory

/-- On the same actual four-prime tuple, cut the last-prime cutoff down
to the cube root of the residual level. The level itself is unchanged. -/
theorem fourth_cube_cutoff_exact (N cap : ℕ) (p : Fin 4 → ℕ)
    (hN : (1 : ℝ) < N) (hp : ∀ i, 0 < p i) (lambda : ℝ)
    (hstrip : lambda - (∑ i, actualPrimeTupleLog N p i) ≤
      3 * actualPrimeTupleLog N p 3) :
    actualSmallRosserPlusDensity N cap (p 3 : ℝ)
      ((N : ℝ) ^ lambda / (∏ i, p i : ℕ)) =
    actualSmallRosserPlusDensity N cap
      ((N : ℝ) ^ ((lambda - ∑ i, actualPrimeTupleLog N p i) / 3))
      ((N : ℝ) ^ lambda / (∏ i, p i : ℕ)) := by
  have hP : (0 : ℝ) < (∏ i, p i : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hp i)
  have hy : (0 : ℝ) < p 3 := by exact_mod_cast hp 3
  have h := actualRosserQuotientParameters_exact (N : ℝ)
    (∏ i, p i : ℕ) (p 3 : ℝ) lambda hN hP hy
  rw [HistoricalThirdCoarse.P1OriginalUpperResidual.quotientParameters_eq_tuple
    N p hp lambda] at h
  have hred := actualSmallRosserPlusDensity_power_eq_cubeCutoff N cap hN hstrip
  simpa only [h.1, h.2] using hred

/-- Common compact initial-strip supplier for both actual levels of one
rank-four prime tuple. Strict positivity of residual exponents is retained.
The threshold is selected before N, the tuple and the two levels. -/
theorem exists_fourth_cube_difference_threshold
    (T : Set (ℝ × ℝ)) (hT : IsCompact T)
    (hparam : ∀ q ∈ T, 0 < q.2 ∧ 0 < q.1 ∧ q.1 ≤ 3 * q.2)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ p : Fin 4 → ℕ, (∀ i, 0 < p i) →
      ∀ old new : ℝ,
        (old - ∑ i, actualPrimeTupleLog N p i, actualPrimeTupleLog N p 3) ∈ T →
        (new - ∑ i, actualPrimeTupleLog N p i, actualPrimeTupleLog N p 3) ∈ T →
        ∀ cap : ℕ, p 3 ≤ cap →
          |(actualSmallRosserPlusDensity N cap (p 3 : ℝ)
                ((N : ℝ)^old / (∏ i, p i : ℕ)) -
             actualSmallRosserPlusDensity N cap (p 3 : ℝ)
                ((N : ℝ)^new / (∏ i, p i : ℕ))) *
              Real.log (N : ℝ) / singularSeries N -
            4 * (new - old) /
              ((old - ∑ i, actualPrimeTupleLog N p i) *
               (new - ∑ i, actualPrimeTupleLog N p i))| < eta := by
  obtain ⟨N0, hN0, H⟩ :=
    exists_p1_actualSmallRosserPlusDensity_cube_compact_normalized_threshold
      T hT hparam (eta / 2) (by linarith)
  refine ⟨N0, hN0, ?_⟩
  intro N hN hEven p hp old new ho hn cap hcap
  have hNr : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hP : (0 : ℝ) < (∏ i, p i : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hp i)
  have hy : (0 : ℝ) < p 3 := by exact_mod_cast hp 3
  have eo := actualRosserQuotientParameters_exact (N : ℝ)
    (∏ i, p i : ℕ) (p 3 : ℝ) old hNr hP hy
  have en := actualRosserQuotientParameters_exact (N : ℝ)
    (∏ i, p i : ℕ) (p 3 : ℝ) new hNr hP hy
  rw [HistoricalThirdCoarse.P1OriginalUpperResidual.quotientParameters_eq_tuple
    N p hp old] at eo
  rw [HistoricalThirdCoarse.P1OriginalUpperResidual.quotientParameters_eq_tuple
    N p hp new] at en
  have hcapR : (p 3 : ℝ) ≤ cap := by exact_mod_cast hcap
  have hOld := H N hN hEven _ ho cap (by simpa only [eo.2] using hcapR)
  have hNew := H N hN hEven _ hn cap (by simpa only [en.2] using hcapR)
  dsimp only at hOld hNew
  rw [eo.1, eo.2] at hOld
  rw [en.1, en.2] at hNew
  have hOld0 : old - (∑ i, actualPrimeTupleLog N p i) ≠ 0 :=
    (hparam _ ho).2.1.ne'
  have hNew0 : new - (∑ i, actualPrimeTupleLog N p i) ≠ 0 :=
    (hparam _ hn).2.1.ne'
  have hrat : 4 * (new - old) /
      ((old - ∑ i, actualPrimeTupleLog N p i) *
       (new - ∑ i, actualPrimeTupleLog N p i)) =
      4 / (old - ∑ i, actualPrimeTupleLog N p i) -
      4 / (new - ∑ i, actualPrimeTupleLog N p i) := by
    field_simp [hOld0, hNew0] <;> ring
  rw [hrat, sub_mul, sub_div]
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hOld).1, (abs_lt.mp hNew).2],
    by linarith [(abs_lt.mp hOld).2, (abs_lt.mp hNew).1]⟩

end
end ImbalancedChen.V4F026
