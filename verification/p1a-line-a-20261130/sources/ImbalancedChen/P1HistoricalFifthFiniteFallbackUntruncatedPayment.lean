import ImbalancedChen.P4AOriginalFiniteFallbackSmallThird

/-! F026/F027: close the positive-cutoff to zero-cutoff transition for the
actual same-seed finite/ideal own-cube residual comparison.  This does
not assert the full chronological fifth-tree density identity. -/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackUntruncatedPayment
noncomputable section
open scoped Classical BigOperators Topology
open Filter Set VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData originalSeed)
open P5OriginalAboveMuThirdLowerPhysicalCoefficient
open P1HistoricalFifthFiniteFallbackPolicy
open P1HistoricalFifthFiniteFallbackPayment (history)
open P1HistoricalFifthFiniteFallbackGuardPayment
open P1HistoricalFifthFiniteFallbackBoundaryPayment
open P4ACatalogFiveSmallThirdMass (tailBox)
open P4AOriginalFiniteFallbackSmallThird
open P4AActualOwnCubeCapPayment

/-- The old finite coarse cell bank has the required real lower endpoint
on every cell, including the initial fallback. No arbitrary cap floor
is supplied by the caller. -/
theorem originalSeed_floor (d : OriginalData) (he : 0 ≤ d.e)
    (hes : (d.e : ℝ) ≤ 1/2048) (N : ℝ) (pre : List ℕ) :
    floorLevel ≤ originalSeed d N pre := by
  have hE : 0 ≤ (d.e : ℝ) := by exact_mod_cast he
  have hinit : floorLevel ≤ HistoricalThirdCoarse.initial (d.e:ℝ) := by
    unfold floorLevel HistoricalThirdCoarse.initial extendedDistributionCap
    linarith
  unfold originalSeed P1OriginalVariableFourthContinuation.seedExponent
    P1CoarseFirstCubeFallbackMargin.effectiveExponent
  split_ifs
  · rcases P1ActualCoarseLevelCeiling.exponent_eq_initial_or_cell
      (d.e:ℝ) d.chi d.m (primeHistoryLogCoordinates N 3 (rosserAncestor 3 pre))
      with h | ⟨j,hj,h⟩
    · rw [h]; exact hinit
    · rw [h]
      let b := HistoricalThirdCoarse.box d.m j
      have hc := (HistoricalThirdCoarse.mem_cells (d.e:ℝ) d.chi d.m j).mp hj
      have hlz : 0 ≤ b.lz := hc.2.1
      have huz : b.lz ≤ b.uz := hc.1.2.2
      have hy : b.uz ≤ b.ly := hc.2.2.1
      have huy : b.ly ≤ b.uy := hc.1.2.1
      have hx : b.uy ≤ b.lx := hc.2.2.2.1
      have hlx : (0:ℝ) ≤ b.lx := by exact_mod_cast hlz.trans (huz.trans (hy.trans (huy.trans hx)))
      have hux : (b.ux:ℝ) ≤ extendedFirstStop - 4*(d.e:ℝ) := hc.2.2.2.2.1
      have hb : (1/2:ℝ) ≤ (qVLo b.lx b.ux:ℝ) := by
        rw [cast_qVLo]
        apply le_min
        · unfold A
          linarith
        · unfold C extendedFirstStop at *
          linarith
      have hg : (qVLo b.lx b.ux:ℝ) ≤ (HistoricalThirdCoarse.gamma (d.e:ℝ) b:ℝ) := by
        exact_mod_cast HistoricalThirdCoarse.baseline_le_gamma (d.e:ℝ) b
      change floorLevel ≤ (HistoricalThirdCoarse.gamma (d.e:ℝ) b:ℝ)-2*(d.e:ℝ)
      unfold floorLevel
      linarith
  · exact hinit

theorem actual_cap_floors (d : OriginalData) (he : 0 ≤ d.e)
    (hes : (d.e:ℝ) ≤ 1/2048) (third : Bool) (m N : ℕ) (p : Fin 3 → ℕ) :
    floorLevel ≤ finiteCap d third m N p ∧ floorLevel ≤ idealCap d third N p := by
  have h := originalSeed_floor d he hes (N:ℝ) (history p)
  constructor
  · unfold finiteCap retainedCap
    split
    · exact h
    · exact h.trans (le_max_left _ _)
  · exact h.trans (le_max_left _ _)

/-- The first two coordinates of the literal second guard are bounded
away from zero, independently of the third prime. -/
theorem second_guard_first_pair (N : ℕ) (p : Fin 3 → ℕ)
    (hg : secondGuard (N:ℝ) (history p)) :
    (3/16:ℝ) < actualPrimeTupleLog N p 0 ∧
      (3/16:ℝ) < actualPrimeTupleLog N p 1 := by
  change SecondRegion (point (N:ℝ) 2 (history p) 0) (point (N:ℝ) 2 (history p) 1) at hg
  rw [(actual_history_points N p).1] at hg
  change SecondRegion (actualPrimeTupleLog N p 0) (actualPrimeTupleLog N p 1) at hg
  obtain ⟨hx,hu,hl,hy⟩ := hg
  rw [v_eq_C hx.le] at hl
  unfold mu rho C at *
  constructor <;> linarith

/-- The original third guard already lies above the small-third cutoff. -/
theorem third_guard_all_positive (N : ℕ) (p : Fin 3 → ℕ)
    (hg : thirdGuard (N:ℝ) (history p)) :
    ∀ i : Fin 3, (5/96:ℝ) ≤ actualPrimeTupleLog N p i := by
  change ThirdRegion (point (N:ℝ) 3 (history p) 0)
    (point (N:ℝ) 3 (history p) 1) (point (N:ℝ) 3 (history p) 2) at hg
  rw [(actual_history_points N p).2] at hg
  obtain ⟨_,_,hz,hzy,_,hsum,_,_,hcut,_⟩ := hg
  intro i
  fin_cases i
  · change (5/96:ℝ) ≤ actualPrimeTupleLog N p 0
    linarith
  · change (5/96:ℝ) ≤ actualPrimeTupleLog N p 1
    linarith
  · exact hcut

def smallSecond (h : ℝ) (N : ℕ) : Finset (Fin 3 → ℕ) :=
  (guarded2 0 N).filter (fun p => actualPrimeTupleLog N p 2 < h)

theorem smallSecond_subset_tailBox {N : ℕ} (hN : 1 < N) (h : ℝ) :
    smallSecond h N ⊆ tailBox N h := by
  intro p hp
  obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hp
  have hpair := second_guard_first_pair N p hg
  have H := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp
  apply (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr
  refine ⟨H.1,mem_logPrimeBox.mpr ?_⟩
  intro i
  have hi := mem_logPrimeBox.mp H.2 i
  fin_cases i
  · change (3/16:ℝ) ≤ actualPrimeTupleLog N p 0 ∧ actualPrimeTupleLog N p 0 < 19/96
    exact ⟨hpair.1.le,(mem_logPrimeBox.mp H.2 0).2⟩
  · change (3/16:ℝ) ≤ actualPrimeTupleLog N p 1 ∧ actualPrimeTupleLog N p 1 < 19/96
    exact ⟨hpair.2.le,(mem_logPrimeBox.mp H.2 1).2⟩
  · change 0 ≤ actualPrimeTupleLog N p 2 ∧ actualPrimeTupleLog N p 2 < h
    exact ⟨(mem_logPrimeBox.mp H.2 2).1,hz⟩

theorem second_positive_eq_filter (N : ℕ) (hN : 1 < N)
    (h : ℝ) (hh : 0 < h) (hsmall : h ≤ small) :
    guarded2 h N = (guarded2 0 N).filter (fun p => h ≤ actualPrimeTupleLog N p 2) := by
  ext p
  simp only [guarded2,Finset.mem_filter]
  constructor
  · rintro ⟨hp,hg⟩
    have H := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp
    refine ⟨⟨(mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr ⟨H.1,mem_logPrimeBox.mpr ?_⟩,hg⟩,
      (mem_logPrimeBox.mp H.2 2).1⟩
    intro i
    exact ⟨hh.le.trans (mem_logPrimeBox.mp H.2 i).1,(mem_logPrimeBox.mp H.2 i).2⟩
  · rintro ⟨⟨hp,hg⟩,hz⟩
    have H := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp
    have Hpair := second_guard_first_pair N p hg
    have hs : h ≤ (3/16:ℝ) := hsmall.trans (by norm_num [small])
    refine ⟨(mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr ⟨H.1,mem_logPrimeBox.mpr ?_⟩,hg⟩
    intro i
    refine ⟨?_,(mem_logPrimeBox.mp H.2 i).2⟩
    fin_cases i
    · exact hs.trans Hpair.1.le
    · exact hs.trans Hpair.2.le
    · exact hz

theorem third_positive_eq_full (N : ℕ) (hN : 1 < N)
    (h : ℝ) (hh : 0 < h) (hsmall : h ≤ small) :
    guarded3 h N = guarded3 0 N := by
  ext p
  simp only [guarded3,Finset.mem_filter]
  constructor
  · rintro ⟨hp,hg⟩
    have H := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp
    refine ⟨(mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr ⟨H.1,mem_logPrimeBox.mpr ?_⟩,hg⟩
    intro i
    exact ⟨hh.le.trans (mem_logPrimeBox.mp H.2 i).1,(mem_logPrimeBox.mp H.2 i).2⟩
  · rintro ⟨hp,hg⟩
    have H := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp
    have hg' := third_guard_all_positive N p hg
    have hs : h ≤ (5/96:ℝ) := hsmall.trans (by norm_num [small])
    refine ⟨(mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr ⟨H.1,mem_logPrimeBox.mpr ?_⟩,hg⟩
    intro i
    exact ⟨hs.trans (hg' i),(mem_logPrimeBox.mp H.2 i).2⟩

/-- Both parts use the same actual N-cap, old seed, and finite read. -/
theorem second_defect_split (d : OriginalData) (m N : ℕ) (hN : 1 < N)
    (h : ℝ) (hh : 0 < h) (hsmall : h ≤ small) :
    guardedDefect d false 0 m N N =
      guardedDefect d false h m N N+
        total N h (smallSecond h N) (idealCap d false N) (finiteCap d false m N) := by
  unfold guardedDefect capDefect total smallSecond diff
  simp only [guarded,Bool.false_eq_true,if_false]
  rw [second_positive_eq_filter N hN h hh hsmall]
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hz : actualPrimeTupleLog N p 2 < h
  · simp [hz,not_le_of_gt hz]
  · simp [hz,le_of_not_gt hz]

/-- One h, one finite mesh, then one N0. The two guard residual defects
on the literal zero-cutoff carrier are arbitrarily small, including the
entire microscopic and moving-middle third-prime tail.  The actual
physical count here uses cap=N; no different rough coefficient is used. -/
theorem exists_joint_actual_untruncated_residual_payment
    (d : OriginalData) (he : 0 ≤ d.e) (hes : (d.e:ℝ) ≤ 1/2048)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      guardedDefect d false 0 m N N+guardedDefect d true 0 m N N < eta := by
  obtain ⟨D,hD,H⟩ := uniform
  let h := min small (eta/(4*D))
  have hh : 0 < h := lt_min (by norm_num [small]) (by positivity)
  have hs : h ≤ small := min_le_left _ _
  have hh' : h < 19/96 := hs.trans_lt (by norm_num [small])
  have hbudget : D*h ≤ eta/4 := by
    have H := mul_le_mul_of_nonneg_left (min_le_right small (eta/(4*D))) hD.le
    have H' : D*(eta/(4*D))=eta/4 := by field_simp [hD.ne']
    rw [H'] at H
    exact H
  obtain ⟨Nt,hNt,Ht⟩ := H h hh hs
  obtain ⟨m,Nc,hm,hNc,Hc⟩ := exists_joint_actual_complete_compact_residual_payment
    d he h (eta/2) hh hh' (half_pos heta)
  refine ⟨m,max Nt Nc,hm,hNt.trans (le_max_left _ _),?_⟩
  intro N hN hEven
  have hN1 : 1 < N := by omega
  have hNreal : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤ N by omega)
  have hcap : (N:ℝ)^(19/96:ℝ) ≤ (N:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num : (19/96:ℝ)≤1)
  have hcomp := Hc N ((le_max_right _ _).trans hN) hEven N hcap
  have htail := Ht N ((le_max_left _ _).trans hN) hEven (smallSecond h N)
    (smallSecond_subset_tailBox hN1 h) (idealCap d false N) (finiteCap d false m N)
    (fun p hp => ⟨(actual_cap_floors d he hes false m N p).2,(actual_cap_floors d he hes false m N p).1⟩)
  rw [second_defect_split d m N hN1 h hh hs]
  have hthird : guardedDefect d true 0 m N N = guardedDefect d true h m N N := by
    unfold guardedDefect capDefect
    simp only [guarded,if_true,third_positive_eq_full N hN1 h hh hs]
  rw [hthird]
  linarith only [hcomp,htail,hbudget,heta]

theorem exists_joint_actual_untruncated_residual_eighth
    (d : OriginalData) (he : 0 ≤ d.e) (hes : (d.e:ℝ) ≤ 1/2048) :
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      guardedDefect d false 0 m N N+guardedDefect d true 0 m N N <
        P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve/8 :=
  exists_joint_actual_untruncated_residual_payment d he hes _
    (div_pos P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve_pos (by norm_num))

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackUntruncatedPayment

