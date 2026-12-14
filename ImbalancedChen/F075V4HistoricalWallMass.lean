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




/-- Moving buffered seeds are contained in one strip at the unbuffered
original seed. This removes the circular dependence of the wall width
on the final chosen rho. -/
theorem f075_buffered_historical_miss_mass_le_wall
    (N : ℕ) (a b rho meshWidth width : ℝ)
    (hrho : 0 ≤ rho) (hw : rho + 4*meshWidth ≤ width) :
    (∑ p ∈ (actualPrimeBoxTuples N (fun _ : Fin 3 => a) (fun _ => b)).filter
      (fun p => 0 < baselineCap rho -
        (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ∧
        baselineCap rho - (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ≤
          4*meshWidth), ∏ i, 1 / ((p i : ℝ)-1)) ≤
      actualPrimeAffineWallStripMass N (fun _ : Fin 3 => a) (fun _ => b)
        (fun _ : Fin 1 => f075SecondCubeWall) (fun _ => baselineCap 0) width := by
  classical
  unfold actualPrimeAffineWallStripMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpbox,hpos,hsmall⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpbox, ⟨0, ?_⟩⟩
    rw [f075_secondCubeWall_apply]
    unfold baselineCap at hpos hsmall ⊢
    rw [sub_zero, abs_of_nonpos (by linarith only [hpos,hrho])]
    linarith only [hsmall,hw]
  · intro p hp _
    exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1

/-- Actual wall mass on the original positive compact box, for every
sufficiently fine mesh and sufficiently small nonnegative rho. The
width and target threshold precede BOTH rho and mesh choices. -/
theorem exists_f075_buffered_historical_miss_mass_lt {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (eta : ℝ) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (N : ℕ) (rho meshWidth : ℝ), N0 ≤ N → 0 ≤ rho →
        rho + 4*meshWidth ≤ width →
        (∑ p ∈ (actualPrimeBoxTuples N (fun _ : Fin 3 => a) (fun _ => b)).filter
          (fun p => 0 < baselineCap rho -
            (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ∧
            baselineCap rho - (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ≤
              4*meshWidth), ∏ i, 1 / ((p i : ℝ)-1)) < eta := by
  obtain ⟨width, hw, N0, hN0, hmass⟩ :=
    exists_f075_secondCubeWall_mass_lt ha hab (baselineCap 0) eta heta
  refine ⟨width, hw, N0, hN0, ?_⟩
  intro N rho meshWidth hN hrho hm
  exact (f075_buffered_historical_miss_mass_le_wall N a b rho meshWidth width hrho hm).trans_lt
    (hmass N hN)

/-- A named actual mass on the fixed compact start, for use by the
common raw mesh selector. -/
def f075HistoricalMissMass (S : CompactStart) (m : ℕ) (rho : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (actualPrimeBoxTuples N (fun _ : Fin 3 => (S.epsilon : ℝ))
    (fun _ => (startCutoff S.start : ℝ))).filter
      (fun p => 0 < baselineCap rho -
        (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ∧
        baselineCap rho - (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ≤
          4*logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m),
    ∏ i, 1 / ((p i : ℝ)-1)

/-- Both starts use the identical moving rho and mesh, and their
3+1 mass reserve is split before either is selected. -/
theorem exists_f075_common_buffered_wall_budget
    (Sa Sh : CompactStart) (eta : ℝ) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (N m : ℕ) (rho : ℝ), N0 ≤ N → 0 ≤ rho →
        rho + 4*logPrimeMeshStep (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) m ≤ width →
        rho + 4*logPrimeMeshStep (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) m ≤ width →
        3 * f075HistoricalMissMass Sa m rho N +
          f075HistoricalMissMass Sh m rho N < eta := by
  have h := show 0 < eta/4 by positivity
  obtain ⟨wa,hwa,Na,hNa,ha⟩ := exists_f075_buffered_historical_miss_mass_lt
    (a := (Sa.epsilon : ℝ)) (b := (startCutoff Sa.start : ℝ))
    (by exact_mod_cast Sa.epsilon_pos) (by exact_mod_cast Sa.epsilon_lt_start)
    (eta/4) h
  obtain ⟨wh,hwh,Nh,hNh,hh⟩ := exists_f075_buffered_historical_miss_mass_lt
    (a := (Sh.epsilon : ℝ)) (b := (startCutoff Sh.start : ℝ))
    (by exact_mod_cast Sh.epsilon_pos) (by exact_mod_cast Sh.epsilon_lt_start)
    (eta/4) h
  refine ⟨min wa wh, lt_min hwa hwh, max Na Nh, hNa.trans (le_max_left _ _), ?_⟩
  intro N m rho hN hrho hma hmh
  have hA : f075HistoricalMissMass Sa m rho N < eta/4 :=
    ha N rho _ ((le_max_left _ _).trans hN) hrho (hma.trans (min_le_left _ _))
  have hH : f075HistoricalMissMass Sh m rho N < eta/4 :=
    hh N rho _ ((le_max_right _ _).trans hN) hrho (hmh.trans (min_le_right _ _))
  linarith only [hA,hH]


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_common_buffered_wall_budget
