import ImbalancedChen.P1HistoricalFifthFiniteFallbackBoundaryPayment

/-! Actual complete positive-cutoff residual payment for both native
fallback guards, including absent finite rows. The same old seed and
the actual read values are used on both sides. -/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackGuardPayment
noncomputable section
open scoped Classical BigOperators Topology
open Filter Set VariableEnvelope
open P5OriginalAboveMuThirdLowerPhysicalCoefficient
open P5OriginalCommonRefinedConstructor (OriginalData originalSeed fallbackSeed lambda3)
open P1HistoricalFifthFiniteFallbackPolicy
open P1HistoricalFifthFiniteFallbackPayment (history)
open P1HistoricalFifthFiniteFallbackBoundaryPayment
open P4AFallbackCanonicalBanks
open P4AFallbackCompactEndpointCover (width)
open P4AFallbackJointFiniteCover
open P4AActualOwnCubeCapPayment

/-- The inherited old scalar is never removed by a missing bank read. -/
def retainedCap (old : ℝ) (read : Option ℚ) : ℝ :=
  match read with
  | none => old
  | some c => max old (c:ℝ)

abbrev readAt (third : Bool) (m N : ℕ) (p : Fin 3 → ℕ) : Option ℚ :=
  if third then thirdRead m (N:ℝ) (history p) else secondRead m (N:ℝ) (history p)

abbrev idealAt (third : Bool) (N : ℕ) (p : Fin 3 → ℕ) : ℝ :=
  if third then v (point (N:ℝ) 3 (history p) 1+point (N:ℝ) 3 (history p) 2)
  else v (point (N:ℝ) 2 (history p) 1)

def finiteCap (d : OriginalData) (third : Bool) (m N : ℕ) (p : Fin 3 → ℕ) : ℝ :=
  retainedCap (originalSeed d (N:ℝ) (history p)) (readAt third m N p)

def idealCap (d : OriginalData) (third : Bool) (N : ℕ) (p : Fin 3 → ℕ) : ℝ :=
  max (originalSeed d (N:ℝ) (history p)) (idealAt third N p)

abbrev guarded (third : Bool) (a : ℝ) (N : ℕ) :=
  if third then guarded3 a N else guarded2 a N

def guardedDefect (d : OriginalData) (third : Bool) (a : ℝ) (m N cap : ℕ) : ℝ :=
  capDefect 2 N cap (guarded third a N)
    (finiteCap d third m N) (idealCap d third N)

/-- This is the old actual coarse level alphabet. The lower bound is
chosen before N, and is not assumed for an arbitrary level function. -/
theorem exists_originalSeed_window (d : OriginalData) (he : 0≤ d.e) :
    ∃ lower : ℝ, ∀ N : ℝ, ∀ pre : List ℕ,
      originalSeed d N pre ∈ Icc lower (299/500:ℝ) := by
  obtain ⟨l,hl⟩ := (P1ActualCoarseLevelCeiling.exponentValues_isCompact
    (d.e:ℝ) d.chi d.m).bddBelow
  refine ⟨l,?_⟩
  intro N pre
  have hm : originalSeed d N pre ∈
      P1ActualCoarseLevelCeiling.exponentValues (d.e:ℝ) d.chi d.m := by
    unfold originalSeed P1OriginalVariableFourthContinuation.seedExponent
      P1CoarseFirstCubeFallbackMargin.effectiveExponent
    split_ifs
    · exact P1ActualCoarseLevelCeiling.exponent_mem_values _ _ _ _
    · exact Finset.mem_insert_self _ _
  exact ⟨hl hm,P5Z.ActualCommonRefinedRange.originalSeed_le_theta d he N pre⟩

theorem readAt_le_ceiling (third : Bool) (m N : ℕ) (p : Fin 3 → ℕ) {c : ℚ}
    (hr : readAt third m N p = some c) : (c:ℝ) ≤ 299/500 := by
  cases third
  · exact (secondRead_license hr).2.2.1.le
  · exact (thirdRead_license hr).2.2.1.le

theorem finiteCap_mem_window (d : OriginalData) (third : Bool) (m N : ℕ)
    (p : Fin 3 → ℕ) (lower : ℝ)
    (hold : originalSeed d (N:ℝ) (history p) ∈ Icc lower (299/500:ℝ)) :
    finiteCap d third m N p ∈ Icc lower (299/500:ℝ) := by
  unfold finiteCap retainedCap
  cases hr : readAt third m N p with
  | none => exact hold
  | some c =>
    exact ⟨hold.1.trans (le_max_left _ _),max_le hold.2 (readAt_le_ceiling third m N p hr)⟩

theorem idealCap_mem_window (d : OriginalData) (third : Bool) (N : ℕ)
    (p : Fin 3 → ℕ) (lower : ℝ)
    (hold : originalSeed d (N:ℝ) (history p) ∈ Icc lower (299/500:ℝ)) :
    idealCap d third N p ∈ Icc lower (299/500:ℝ) := by
  have hv : idealAt third N p ≤ (299/500:ℝ) := by
    cases third <;> exact (v_le_cap _).trans (by norm_num [VariableEnvelope.cap])
  exact ⟨hold.1.trans (le_max_left _ _),max_le hold.2 hv⟩

/-- On accepted actual rows, the fixed old scalar can only reduce the
ideal-to-finite cap difference. Whole-box error is used even outside
the particular compact trim selected for coverage. -/
theorem finiteCap_hit_error (d : OriginalData) (third : Bool) (m N : ℕ)
    (p : Fin 3 → ℕ) {c : ℚ} (hr : readAt third m N p = some c) :
    |finiteCap d third m N p-idealCap d third N p| ≤
      3*logPrimeMeshStep 0 (19/96) m+width m := by
  have hgap : |(c:ℝ)-idealAt third N p| ≤
      3*logPrimeMeshStep 0 (19/96) m+width m := by
    cases third
    · obtain ⟨j,hj,hrow⟩ := P4AOriginalFiniteFallbackBank.read_some_iff.mp
        (show secondRead m (N:ℝ) (history p)=some c from hr)
      obtain ⟨_,rfl⟩ := (second_some_iff m j c).mp hrow
      have h := second_closed_error m j (point (N:ℝ) 2 (history p))
        (meshCell_subset_closedBox m j hj)
      change |(level2 m j:ℝ)-v (point (N:ℝ) 2 (history p) 1)| ≤ _
      rw [abs_of_nonpos (by linarith : (level2 m j:ℝ)-v (point (N:ℝ) 2 (history p) 1) ≤ 0)]
      linarith only [h.2]
    · obtain ⟨j,hj,hrow⟩ := P4AOriginalFiniteFallbackBank.read_some_iff.mp
        (show thirdRead m (N:ℝ) (history p)=some c from hr)
      obtain ⟨_,rfl⟩ := (third_some_iff m j c).mp hrow
      have h := third_closed_error m j (point (N:ℝ) 3 (history p))
        (meshCell_subset_closedBox m j hj)
      change |(level3 m j:ℝ)-v (point (N:ℝ) 3 (history p) 1+point (N:ℝ) 3 (history p) 2)| ≤ _
      rw [abs_of_nonpos (by linarith : (level3 m j:ℝ)-
        v (point (N:ℝ) 3 (history p) 1+point (N:ℝ) 3 (history p) 2) ≤ 0)]
      linarith only [h.2]
  unfold finiteCap retainedCap idealCap
  rw [hr]
  have h := _root_.abs_max_sub_max_le_abs (c:ℝ) (idealAt third N p)
    (originalSeed d (N:ℝ) (history p))
  exact (by simpa only [max_comm] using h : |max (originalSeed d (N:ℝ) (history p)) (c:ℝ)-
    max (originalSeed d (N:ℝ) (history p)) (idealAt third N p)| ≤
      |(c:ℝ)-idealAt third N p|).trans hgap

/-- Uniform bound on the actual normalized residuals on the positive
cube, including failed own cubes. Only the already-proved arithmetic
uniform-level approximation and extended lower profile are used. -/
theorem exists_actual_compact_residual_bound (a lower : ℝ) (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∃ N0 : ℕ, 2≤ N0 ∧ ∀ N≥ N0, Even N →
      ∀ cap : ℕ, (N:ℝ)^(19/96:ℝ)≤(cap:ℝ) →
      ∀ p∈cube a N, ∀ L∈Icc lower (299/500:ℝ),
        |actualPrimeTupleOwnCubeMinus N cap L p|≤ C := by
  let B := 1/(2*Real.exp Real.eulerMascheroniConstant)
  let C := 1+4*B/a
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨N0,hN0,H⟩ := P1VariableOwnCubeResidualUniformity.exists_actualPrimeTupleOwnCubeMinus_uniform_levels_threshold
    2 a (19/96) lower (299/500) ha 1 zero_lt_one
  refine ⟨C,by dsimp [C]; positivity,N0,hN0,?_⟩
  intro N hN hEven cap hcap p hp L hL
  let t := actualPrimeTupleLog N p
  have hz : a≤ t (Fin.last 2) :=
    (mem_logPrimeBox.mp ((mem_actualPrimeBoxTuples_log_iff (by omega : 1<N) _ _ p).mp hp).2 _).1
  have hz' := ha.trans_le hz
  have hf := H N hN hEven cap hcap p hp L hL
  rw [ownCube_profile_gate L _ hz'] at hf
  have hprofile : |primeTupleMinusProfile L t|≤4*B/a := by
    rw [profile_eq_canonical L t hz']
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (actualExtendedThirdLowerFactor_nonneg _)) hz'.le)]
    calc
      _ ≤ 4*B/t (Fin.last 2) := by
        apply div_le_div_of_nonneg_right _ hz'.le
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact actualExtendedThirdLowerFactor_le_normalization _
      _ ≤ 4*B/a := div_le_div_of_nonneg_left (by positivity) ha hz
  calc
    |actualPrimeTupleOwnCubeMinus N cap L p| ≤
      |actualPrimeTupleOwnCubeMinus N cap L p-primeTupleMinusProfile L t|+
        |primeTupleMinusProfile L t| := by
      simpa only [sub_zero] using abs_sub_le
        (actualPrimeTupleOwnCubeMinus N cap L p) (primeTupleMinusProfile L t) 0
    _ ≤ C := by dsimp [C]; linarith only [hf,hprofile]

private theorem guarded_subset_cube (third : Bool) (a : ℝ) (N : ℕ) :
    guarded third a N ⊆ cube a N := by
  cases third <;> exact Finset.filter_subset _ _

/-- The actual residual comparison on the full positive-cutoff guard,
not just on the supported interior. The missing-row expense is bounded
by its actual prime mass and the accepted rows use their original cap
approximation. The same bank pays both complete compact sectors. -/
theorem exists_joint_actual_complete_compact_residual_payment
    (d : OriginalData) (he : 0≤ d.e) (a eta : ℝ)
    (ha : 0<a) (hab : a<19/96) (heta : 0<eta) :
    ∃ m N0 : ℕ, 2≤ m ∧ 2≤ N0 ∧
      ∀ N≥ N0, Even N → ∀ cap : ℕ, (N:ℝ)^(19/96:ℝ)≤(cap:ℝ) →
      guardedDefect d false a m N cap+guardedDefect d true a m N cap<eta := by
  obtain ⟨lower,hwin⟩ := exists_originalSeed_window d he
  obtain ⟨C,hC,Nb,hNb,hbound⟩ := exists_actual_compact_residual_bound a lower ha
  obtain ⟨delta,hd,Nc,hNc,hpay⟩ := exists_weighted_cap_payment
    2 a (19/96) lower (299/500) (eta/4) ha hab (by norm_num) (by positivity)
  obtain ⟨m,Nw,hm,hNw,haccuracy,hmiss⟩ :=
    exists_joint_actual_omitted_mass_payment a (eta/(4*C)) delta ha hab (by positivity) hd
  let N0 := max Nb (max Nc Nw)
  refine ⟨m,N0,hm,hNb.trans (le_max_left _ _),?_⟩
  intro N hN hEven cap hcap
  have hb : Nb≤ N := (le_max_left _ _).trans hN
  have hc : Nc≤ N := ((le_max_left _ _).trans (le_max_right Nb _)).trans hN
  have hw : Nw≤ N := ((le_max_right _ _).trans (le_max_right Nb _)).trans hN
  have hrow (third : Bool) :
      guardedDefect d third a m N cap <
        eta/4+2*C*mass ((guarded third a N).filter (fun p => readAt third m N p=none)) := by
    let S := guarded third a N
    let A := S.filter (fun p => readAt third m N p≠none)
    let B := S.filter (fun p => readAt third m N p=none)
    let f := finiteCap d third m N
    let g := idealCap d third N
    have hA : A ⊆ cube a N := (Finset.filter_subset _ _).trans (guarded_subset_cube third a N)
    have hB : B ⊆ cube a N := (Finset.filter_subset _ _).trans (guarded_subset_cube third a N)
    have hhit : capDefect 2 N cap A f g<eta/4 := by
      apply hpay N hc hEven cap hcap A hA f g
      intro p hp
      have ho := hwin (N:ℝ) (history p)
      refine ⟨finiteCap_mem_window d third m N p lower ho,
        idealCap_mem_window d third N p lower ho,?_⟩
      have hne := (Finset.mem_filter.mp hp).2
      cases hr : readAt third m N p with
      | none => exact False.elim (hne hr)
      | some c => exact (finiteCap_hit_error d third m N p hr).trans haccuracy.le
    have hmissing : capDefect 2 N cap B f g ≤ 2*C*mass B := by
      unfold capDefect mass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have ho := hwin (N:ℝ) (history p)
      have h1 := hbound N hb hEven cap hcap p (hB hp) (f p)
        (finiteCap_mem_window d third m N p lower ho)
      have h2 := hbound N hb hEven cap hcap p (hB hp) (g p)
        (idealCap_mem_window d third N p lower ho)
      have habs := (abs_sub _ _).trans (add_le_add h1 h2)
      have hweight := actualPrimeBoxWeight_nonneg (hB hp)
      calc
        _ ≤ (∏ i,1/((p i:ℝ)-1))*(C+C) :=
          mul_le_mul_of_nonneg_left habs hweight
        _ = _ := by ring
    have hsplit : guardedDefect d third a m N cap =
        capDefect 2 N cap A f g+capDefect 2 N cap B f g := by
      unfold guardedDefect capDefect
      dsimp only [A,B,S,f,g]
      rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hr : readAt third m N p=none <;> simp [hr]
    rw [hsplit]
    dsimp only [B,S] at hmissing
    linarith only [hhit,hmissing]
  have h2 := hrow false
  have h3 := hrow true
  have H := hmiss N hw
  change mass ((guarded false a N).filter (fun p => readAt false m N p=none))+
    mass ((guarded true a N).filter (fun p => readAt true m N p=none))<eta/(4*C) at H
  have H' := (lt_div_iff₀ (show 0<4*C by positivity)).mp H
  nlinarith only [H',h2,h3]

/-- The named independent density reserve, for all positive-cutoff
guarded tuples including those missed by the finite bank. -/
theorem exists_joint_actual_complete_compact_residual_eighth
    (d : OriginalData) (he : 0≤ d.e) (a : ℝ) (ha : 0<a) (hab : a<19/96) :
    ∃ m N0 : ℕ, 2≤ m ∧ 2≤ N0 ∧
      ∀ N≥ N0, Even N → ∀ cap : ℕ, (N:ℝ)^(19/96:ℝ)≤(cap:ℝ) →
      guardedDefect d false a m N cap+guardedDefect d true a m N cap <
        P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve/8 :=
  exists_joint_actual_complete_compact_residual_payment d he a _ ha hab
    (div_pos P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve_pos (by norm_num))

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackGuardPayment

