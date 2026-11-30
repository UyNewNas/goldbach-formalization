import ImbalancedChen.P1HistoricalFifthFiniteFallbackPayment
import ImbalancedChen.AffinePrimeWallReserve
import ImbalancedChen.P5ActualCommonRefinedRange

/-! The actual canonical fallback bank omits only original affine boundary
strips on a positive compact prime cube. The compact residual payment
includes every guarded prime triple, even when a finite row is absent.
This is the fixed positive-cutoff part of the original G5/G6 payment. -/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackBoundaryPayment
noncomputable section
open scoped Classical BigOperators Topology
open Filter Set VariableEnvelope
open P5OriginalAboveMuThirdLowerPhysicalCoefficient
open P5OriginalCommonRefinedConstructor (OriginalData originalSeed fallbackSeed lambda3)
open P1HistoricalFifthFiniteFallbackPolicy
open P4AFallbackCanonicalBanks
open P4AFallbackOriginalCompactTrims
open P4AFallbackCompactEndpointCover
open P4AFallbackJointFiniteCover
open P1HistoricalFifthFiniteFallbackPayment
open P4AActualOwnCubeCapPayment

abbrev logPair (t : Fin 3 → ℝ) : Fin 2 → ℝ := fun i =>
  t (i.castLE (by decide : 2 ≤ 3))

theorem actual_history_points (N : ℕ) (p : Fin 3 → ℕ) :
    point (N:ℝ) 2 (history p) = logPair (actualPrimeTupleLog N p) ∧
    point (N:ℝ) 3 (history p) = actualPrimeTupleLog N p := by
  constructor
  · funext i
    fin_cases i <;> simp [point,logPair,history,rosserAncestor,
      primeHistoryLogCoordinates,primeHistoryTuple,actualPrimeTupleLog]
  · funext i
    fin_cases i <;> simp [point,history,rosserAncestor,
      primeHistoryLogCoordinates,primeHistoryTuple,actualPrimeTupleLog]

abbrev projection (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- The original five second-sector corner slacks, on the literal
rank-three prime tuple (the third coordinate is not altered). -/
def wall2 : Fin 5 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ![projection 0,-projection 0,
    (3:ℝ) • projection 0+projection 1,projection 0-projection 1,
    -(9/2:ℝ) • projection 0]
def offset2 : Fin 5 → ℝ := ![25/128,-19/96,25/32,0,-57/64]

/-- All eleven strict corner slacks of the original third-sector bank.
The weak ratio and z-cutoff faces are included as real walls. -/
def wall3 : Fin 11 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ![projection 0,-projection 0,projection 2,projection 1-projection 2,
    (3:ℝ) • projection 0+projection 1+projection 2,
    projection 0-projection 1-projection 2,
    (13:ℝ) • projection 2-(5:ℝ) • projection 1,
    projection 2,-projection 1,-(9/2:ℝ) • projection 0,
    -(5/2:ℝ) • projection 0-projection 1-(3:ℝ) • projection 2]
def offset3 : Fin 11 → ℝ :=
  ![25/128,-19/96,0,0,25/32,0,0,5/96,-3/16,-57/64,-57/64]

theorem wall2_slack (t : Fin 3 → ℝ) (i : Fin 5) :
    wall2 i t-offset2 i = slacks2 (logPair t) (logPair t) i := by
  fin_cases i
  · change t 0-25/128=t 0-25/128
    rfl
  · change -t 0-(-19/96)=19/96-t 0
    ring
  · change 3*t 0+t 1-25/32=t 1-(2*C (t 0)-1)
    unfold C
    ring
  · change t 0-t 1-0=t 0-t 1
    ring
  · change -(9/2:ℝ)*t 0-(-57/64)=C (t 0)-3*t 0
    unfold C
    ring

theorem wall3_slack (t : Fin 3 → ℝ) (i : Fin 11) :
    wall3 i t-offset3 i = slacks3 t t i := by
  fin_cases i <;> norm_num [wall3,offset3,slacks3,projection,C] <;> ring

theorem wall2_nonzero (i : Fin 5) : wall2 i ≠ 0 := by
  intro h
  have hh := congrArg (fun F : (Fin 3 → ℝ) →L[ℝ] ℝ => F ![1,2,3]) h
  fin_cases i <;> norm_num [wall2,projection] at hh

theorem wall3_nonzero (i : Fin 11) : wall3 i ≠ 0 := by
  intro h
  let t : Fin 3 → ℝ := fun j => (j.val:ℝ)+1
  have hh := congrArg (fun F : (Fin 3 → ℝ) →L[ℝ] ℝ => F t) h
  fin_cases i <;> norm_num [wall3,projection,t] at hh

def trim2 (a delta : ℝ) : Set (Point 2) :=
  Icc (fun _ => a) (fun _ => (19/96:ℝ)) ∩
    ⋂ i : Fin 5, {t | delta ≤ slacks2 t t i}
def trim3 (a delta : ℝ) : Set (Point 3) :=
  Icc (fun _ => a) (fun _ => (19/96:ℝ)) ∩
    ⋂ i : Fin 11, {t | delta ≤ slacks3 t t i}

theorem trim2_compact (a delta : ℝ) : IsCompact (trim2 a delta) := by
  apply isCompact_Icc.inter_right
  apply isClosed_iInter
  intro i
  exact isClosed_le continuous_const
    ((continuous_slacks2 i).comp (continuous_id.prodMk continuous_id))

theorem trim3_compact (a delta : ℝ) : IsCompact (trim3 a delta) := by
  apply isCompact_Icc.inter_right
  apply isClosed_iInter
  intro i
  exact isClosed_le continuous_const
    ((continuous_slacks3 i).comp (continuous_id.prodMk continuous_id))

theorem trim2_region {a delta : ℝ} (hd : 0 < delta) {t : Point 2}
    (ht : t ∈ trim2 a delta) : SecondRegion (t 0) (t 1) := by
  have h (i : Fin 5) : 0 < slacks2 t t i :=
    hd.trans_le (Set.mem_iInter.mp ht.2 i)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  change 0 < t 0-25/128 at h0
  change 0 < 19/96-t 0 at h1
  change 0 < t 1-(2*C (t 0)-1) at h2
  change 0 < t 0-t 1 at h3
  have hx : mu < t 0 := by unfold mu; linarith
  rw [← v_eq_C hx.le] at h2
  exact ⟨hx,by unfold rho; linarith,by linarith,by linarith⟩

theorem trim3_region {a delta : ℝ} (hd : 0 < delta) {t : Point 3}
    (ht : t ∈ trim3 a delta) :
    ThirdRegion (t 0) (t 1) (t 2) ∧ 5*(t 1+t 2)<18*t 2 := by
  have h (i : Fin 11) : 0 < slacks3 t t i :=
    hd.trans_le (Set.mem_iInter.mp ht.2 i)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8
  change 0 < t 0-25/128 at h0
  change 0 < 19/96-t 0 at h1
  change 0 < t 2 at h2
  change 0 < t 1-t 2 at h3
  change 0 < t 1+t 2-(2*C (t 0)-1) at h4
  change 0 < t 0-t 1-t 2 at h5
  change 0 < 18*t 2-5*(t 1+t 2) at h6
  change 0 < t 2-5/96 at h7
  change 0 < 3/16-t 1 at h8
  have hx : mu < t 0 := by unfold mu; linarith
  rw [← v_eq_C hx.le] at h4
  have hp : 0 < t 1+t 2 := by linarith
  have hratio : (5/9:ℝ) ≤ 2*t 2/(t 1+t 2) :=
    (le_div_iff₀ hp).mpr (by linarith)
  have hratio' : 2*t 2/(t 1+t 2) ≤ 1 :=
    (div_le_one hp).mpr (by linarith)
  exact ⟨⟨hx,by unfold rho; linarith,h2,by linarith,by linarith,by linarith,
    hratio,hratio',by linarith,by linarith⟩,by linarith⟩

/-- A missed original guard in the positive compact cube is charged to
a genuine affine wall, not to a discarded mesh-cell count. -/
theorem second_outside_trim_wall {a delta : ℝ} (hd : 0 < delta)
    {t : Fin 3 → ℝ}
    (ht : t ∈ logPrimeBox (fun _ => a) (fun _ => (19/96:ℝ)))
    (hg : SecondRegion (t 0) (t 1)) (hn : logPair t ∉ trim2 a delta) :
    t ∈ primeAffineWallStrip wall2 offset2 delta := by
  have hb : logPair t ∈ Icc (fun _ => a) (fun _ => (19/96:ℝ)) := by
    exact ⟨fun i => (mem_logPrimeBox.mp ht (i.castLE (by decide : 2 ≤ 3))).1,
      fun i => (mem_logPrimeBox.mp ht (i.castLE (by decide : 2 ≤ 3))).2.le⟩
  have hg' : SecondRegion (logPair t 0) (logPair t 1) := hg
  have hh := second_slacks_pos (logPair t) hg'
  by_contra hnwall
  apply hn
  refine ⟨hb,Set.mem_iInter.mpr ?_⟩
  intro i
  have hbad : ¬ |wall2 i t-offset2 i| ≤ delta :=
    fun h => hnwall ⟨i,h⟩
  rw [wall2_slack,abs_of_pos (hh i)] at hbad
  exact (lt_of_not_ge hbad).le

theorem third_outside_trim_wall {a delta : ℝ} (hd : 0 < delta)
    {t : Fin 3 → ℝ}
    (ht : t ∈ logPrimeBox (fun _ => a) (fun _ => (19/96:ℝ)))
    (hg : ThirdRegion (t 0) (t 1) (t 2)) (hn : t ∉ trim3 a delta) :
    t ∈ primeAffineWallStrip wall3 offset3 delta := by
  have hb : t ∈ Icc (fun _ => a) (fun _ => (19/96:ℝ)) :=
    ⟨fun i => (mem_logPrimeBox.mp ht i).1,fun i => (mem_logPrimeBox.mp ht i).2.le⟩
  by_cases hr : 5*(t 1+t 2)<18*t 2
  · have hh := third_slacks_pos t hg hr
    by_contra hnwall
    apply hn
    refine ⟨hb,Set.mem_iInter.mpr ?_⟩
    intro i
    have hbad : ¬ |wall3 i t-offset3 i| ≤ delta :=
      fun h => hnwall ⟨i,h⟩
    rw [wall3_slack,abs_of_pos (hh i)] at hbad
    exact (lt_of_not_ge hbad).le
  · have hp : 0 < t 1+t 2 := by linarith [hg.2.2.1,hg.2.2.2.1]
    have hratio := (le_div_iff₀ hp).mp hg.2.2.2.2.2.2.1
    refine ⟨6,?_⟩
    rw [wall3_slack]
    change |18*t 2-5*(t 1+t 2)| ≤ delta
    have hz : 18*t 2-5*(t 1+t 2)=0 := by linarith
    rw [hz,abs_zero]
    exact hd.le

abbrev cube (a : ℝ) (N : ℕ) :=
  actualPrimeBoxTuples N (fun _ : Fin 3 => a) (fun _ => (19/96:ℝ))

def guarded2 (a : ℝ) (N : ℕ) :=
  (cube a N).filter (fun p => secondGuard (N:ℝ) (history p))
def guarded3 (a : ℝ) (N : ℕ) :=
  (cube a N).filter (fun p => thirdGuard (N:ℝ) (history p))

def outside2 (a delta : ℝ) (N : ℕ) :=
  (guarded2 a N).filter (fun p => point (N:ℝ) 2 (history p) ∉ trim2 a delta)
def outside3 (a delta : ℝ) (N : ℕ) :=
  (guarded3 a N).filter (fun p => point (N:ℝ) 3 (history p) ∉ trim3 a delta)

def mass (S : Finset (Fin 3 → ℕ)) : ℝ :=
  ∑ p ∈ S, ∏ i, 1/((p i:ℝ)-1)

theorem outside2_mass_le (N : ℕ) (hN : 1<N) (a delta : ℝ) (hd : 0<delta) :
    mass (outside2 a delta N) ≤
      actualPrimeAffineWallStripMass N (fun _ : Fin 3 => a) (fun _ => (19/96:ℝ))
        wall2 offset2 delta := by
  unfold mass actualPrimeAffineWallStripMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpg,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpc,hg⟩ := Finset.mem_filter.mp hpg
    apply Finset.mem_filter.mpr
    refine ⟨hpc,?_⟩
    have he := (actual_history_points N p).1
    change SecondRegion (point (N:ℝ) 2 (history p) 0)
      (point (N:ℝ) 2 (history p) 1) at hg
    rw [he] at hn hg
    exact second_outside_trim_wall hd
      ((mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hpc).2 hg hn
  · intro p hp _
    exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1

theorem outside3_mass_le (N : ℕ) (hN : 1<N) (a delta : ℝ) (hd : 0<delta) :
    mass (outside3 a delta N) ≤
      actualPrimeAffineWallStripMass N (fun _ : Fin 3 => a) (fun _ => (19/96:ℝ))
        wall3 offset3 delta := by
  unfold mass actualPrimeAffineWallStripMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpg,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpc,hg⟩ := Finset.mem_filter.mp hpg
    apply Finset.mem_filter.mpr
    refine ⟨hpc,?_⟩
    have he := (actual_history_points N p).2
    change ThirdRegion (point (N:ℝ) 3 (history p) 0)
      (point (N:ℝ) 3 (history p) 1) (point (N:ℝ) 3 (history p) 2) at hg
    rw [he] at hn hg
    exact third_outside_trim_wall hd
      ((mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hpc).2 hg hn
  · intro p hp _
    exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1

/-- The full actual positive-cutoff fallback regions, not just the
already chosen compact interior, have arbitrarily small omitted mass.
One finite bank is fixed before N. The ratio-equality case is covered. -/
theorem exists_joint_actual_omitted_mass_payment (a eta accuracy : ℝ)
    (ha : 0<a) (hab : a<19/96) (heta : 0<eta) (hacc : 0<accuracy) :
    ∃ m N0 : ℕ, 2≤ m ∧ 2≤ N0 ∧
      3*logPrimeMeshStep 0 (19/96) m+width m < accuracy ∧ ∀ N≥ N0,
      mass ((guarded2 a N).filter (fun p => secondRead m (N:ℝ) (history p)=none))+
      mass ((guarded3 a N).filter (fun p => thirdRead m (N:ℝ) (history p)=none))<eta := by
  obtain ⟨d2,hd2,n2,hn2,h2⟩ := exists_actualPrimeAffineWallStrip_mass_lt ha hab
    wall2 offset2 wall2_nonzero (eta/2) (half_pos heta)
  obtain ⟨d3,hd3,n3,hn3,h3⟩ := exists_actualPrimeAffineWallStrip_mass_lt ha hab
    wall3 offset3 wall3_nonzero (eta/2) (half_pos heta)
  obtain ⟨m0,hm0,hcov⟩ := exists_joint_strict_compact_cover
    (trim2 a d2) (trim3 a d3) (trim2_compact _ _) (trim3_compact _ _)
    (fun _ => trim2_region hd2) (fun _ => trim3_region hd3)
  obtain ⟨m1,hm1⟩ := exists_endpoint_accuracy accuracy hacc
  let m := max m0 m1
  have hc := hcov m (le_max_left _ _)
  refine ⟨m,max n2 n3,hm0.trans (le_max_left _ _),hn2.trans (le_max_left _ _),
    hm1 m (le_max_right _ _),?_⟩
  intro N hN
  have hn : 1<N := by omega
  have hsub2 : (guarded2 a N).filter (fun p => secondRead m (N:ℝ) (history p)=none) ⊆ outside2 a d2 N := by
    intro p hp
    obtain ⟨hg,hr⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hg,?_⟩
    intro ht
    let t := point (N:ℝ) 2 (history p)
    have hbox := ((mem_actualPrimeBoxTuples_log_iff hn _ _ p).mp
      (Finset.mem_filter.mp hg).1).2
    have htbox : t ∈ logPrimeBox (fun _ => 0) (fun _ => (19/96:ℝ)) := by
      change point (N:ℝ) 2 (history p) ∈ _
      rw [(actual_history_points N p).1]
      apply mem_logPrimeBox.mpr
      intro i
      obtain ⟨hl,hu⟩ := mem_logPrimeBox.mp hbox (i.castLE (by decide : 2≤3))
      exact ⟨ha.le.trans hl,hu⟩
    obtain ⟨j,hj⟩ := exists_logPrimeMeshCell 0 (19/96) m htbox
    have hread : secondRead m (N:ℝ) (history p)=some (level2 m j) :=
      (P4AOriginalFiniteFallbackBank.read_on_cell hj).trans (hc.1 t ht j hj)
    rw [hr] at hread
    contradiction
  have hsub3 : (guarded3 a N).filter (fun p => thirdRead m (N:ℝ) (history p)=none) ⊆ outside3 a d3 N := by
    intro p hp
    obtain ⟨hg,hr⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hg,?_⟩
    intro ht
    let t := point (N:ℝ) 3 (history p)
    have hbox := ((mem_actualPrimeBoxTuples_log_iff hn _ _ p).mp
      (Finset.mem_filter.mp hg).1).2
    have htbox : t ∈ logPrimeBox (fun _ => 0) (fun _ => (19/96:ℝ)) := by
      change point (N:ℝ) 3 (history p) ∈ _
      rw [(actual_history_points N p).2]
      apply mem_logPrimeBox.mpr
      intro i
      obtain ⟨hl,hu⟩ := mem_logPrimeBox.mp hbox i
      exact ⟨ha.le.trans hl,hu⟩
    obtain ⟨j,hj⟩ := exists_logPrimeMeshCell 0 (19/96) m htbox
    have hread : thirdRead m (N:ℝ) (history p)=some (level3 m j) :=
      (P4AOriginalFiniteFallbackBank.read_on_cell hj).trans (hc.2 t ht j hj)
    rw [hr] at hread
    contradiction
  have h2' : mass ((guarded2 a N).filter (fun p => secondRead m (N:ℝ) (history p)=none)) <
      eta/2 := by
    apply lt_of_le_of_lt _ (h2 N ((le_max_left _ _).trans hN))
    apply le_trans _ (outside2_mass_le N hn a d2 hd2)
    unfold mass
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun p hp _ =>
      actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have h3' : mass ((guarded3 a N).filter (fun p => thirdRead m (N:ℝ) (history p)=none)) <
      eta/2 := by
    apply lt_of_le_of_lt _ (h3 N ((le_max_right _ _).trans hN))
    apply le_trans _ (outside3_mass_le N hn a d3 hd3)
    unfold mass
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun p hp _ =>
      actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  linarith

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackBoundaryPayment
