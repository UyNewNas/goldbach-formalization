import ImbalancedChen.AffinePrimeWallReserve
import ImbalancedChen.P2OriginalLowerCompactStartCapConstructor

/-! F075: historical wall mass, independent of the full raw history
and restored-owner consumers, so it can be used during mesh selection. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor

/-- The single genuine historical hyperplane, in the original log
coordinates of the first three primes. -/
def f075SecondCubeWall : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 + (3 : ℝ) • ContinuousLinearMap.proj 1

theorem f075_secondCubeWall_apply (t : Fin 3 → ℝ) :
    f075SecondCubeWall t = t 0 + 3*t 1 := by
  simp [f075SecondCubeWall]

theorem f075_secondCubeWall_ne_zero : f075SecondCubeWall ≠ 0 := by
  intro h
  have h' := congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] ℝ => f (fun _ => 1)) h
  rw [f075_secondCubeWall_apply] at h'
  norm_num at h'

/-- Fix a strip tolerance before choosing the coarse mesh. The actual
reciprocal-totient mass of the second-cube wall is arbitrarily small.
This uses the existing genuine prime-box wall supplier. -/
theorem exists_f075_secondCubeWall_mass_lt {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (seed eta : ℝ) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N →
        actualPrimeAffineWallStripMass N (fun _ : Fin 3 => a) (fun _ => b)
          (fun _ : Fin 1 => f075SecondCubeWall) (fun _ => seed) width < eta := by
  exact exists_actualPrimeAffineWallStrip_mass_lt ha hab
    (fun _ : Fin 1 => f075SecondCubeWall) (fun _ => seed)
    (fun _ => f075_secondCubeWall_ne_zero) eta heta

/-- A historical failure of width at most four coarse mesh steps is
contained in that actual prime wall; this is a weighted subset estimate,
not a pointwise replacement of a physical coefficient. -/
theorem f075_historical_miss_mass_le_wall (N : ℕ) (a b seed meshWidth width : ℝ)
    (hw : 4*meshWidth ≤ width) :
    (∑ p ∈ (actualPrimeBoxTuples N (fun _ : Fin 3 => a) (fun _ => b)).filter
      (fun p => 0 < seed -
        (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ∧
        seed - (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ≤
          4*meshWidth), ∏ i, 1 / ((p i : ℝ)-1)) ≤
      actualPrimeAffineWallStripMass N (fun _ : Fin 3 => a) (fun _ => b)
        (fun _ : Fin 1 => f075SecondCubeWall) (fun _ => seed) width := by
  classical
  unfold actualPrimeAffineWallStripMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpbox,hpos,hsmall⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpbox, ⟨0, ?_⟩⟩
    rw [f075_secondCubeWall_apply, abs_of_nonpos (by linarith only [hpos])]
    linarith only [hsmall,hw]
  · intro p hp _
    exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1


/-- The strip supplier yields one tolerance and one target threshold
for every later mesh fine enough relative to that tolerance. The
positive compact endpoints and historical seed are fixed in advance.
No uniformity in a changing seed is claimed. -/
theorem exists_f075_historical_miss_mass_lt {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (seed eta : ℝ) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (N : ℕ) (meshWidth : ℝ), N0 ≤ N → 4*meshWidth ≤ width →
        (∑ p ∈ (actualPrimeBoxTuples N (fun _ : Fin 3 => a) (fun _ => b)).filter
          (fun p => 0 < seed -
            (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ∧
            seed - (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ≤
              4*meshWidth), ∏ i, 1 / ((p i : ℝ)-1)) < eta := by
  obtain ⟨width, hw, N0, hN0, hmass⟩ :=
    exists_f075_secondCubeWall_mass_lt ha hab seed eta heta
  refine ⟨width, hw, N0, hN0, ?_⟩
  intro N meshWidth hN hm
  exact (f075_historical_miss_mass_le_wall N a b seed meshWidth width hm).trans_lt
    (hmass N hN)



end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
