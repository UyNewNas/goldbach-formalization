import ImbalancedChen.F075V4OwnerWallTransfer

/-!
F075: finite all-rank historical-wall mass for a fixed positive rough
lower exponent. The bound uses the rank of the ACTUAL retained owner.
A label's other members need not be retained themselves. The fixed-alpha
estimate does not authorize choosing alpha after its strip tolerance.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor
open P2LowerFiniteCellRounding (rawSupport label «universe»)
open P2OriginalLowerRoundedCellOwnership
open P5OriginalStartsCommonBetaCount

/-- Every active label, not just a mixed rounded cell, has the actual
rank ceiling furnished by the original raw support theorem. -/
theorem f075_active_label_rank_le (policy : List ℕ → Bool) (N cap d : ℕ)
    (alpha w tau : ℝ) (hN : 1 < (N : ℝ)) (ha : 0 < alpha)
    (hraw : ∀ e ∈ rawSupport policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w),
      (e : ℝ) ≤ (N : ℝ)^topCap)
    (hl : label N tau d ∈ retainedLabels policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w) tau) :
    roundingDivisorRank d ≤ ⌈topCap/alpha⌉₊ := by
  let owner := retainedCellOwner policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w)
    tau (label N tau d)
  obtain ⟨ho,hlabel⟩ := retainedCellOwner_raw_and_label policy N cap _ _ tau hl
  have hr := actual_policy_retained_rank_le_topCap policy alpha w hN ha hraw ho
  rw [rounding_label_rank_eq hlabel] at hr
  exact hr

/-- All historical-wall members of rank at least three, without
multiplying a prefix's weight by an unproved owner multiplicity. -/
def f075AllOwnerWallMembers (policy : List ℕ → Bool) (N cap : ℕ)
    (w z tau seed meshWidth : ℝ) : Finset ℕ :=
  («universe» N cap w z).filter fun d =>
    3 ≤ roundingDivisorRank d ∧
    d ∈ f075OwnerWallMembers policy (roundingDivisorRank d-3) N cap w z tau seed meshWidth

theorem f075_allOwnerWallMembers_rank_le
    (policy : List ℕ → Bool) (N cap d : ℕ) (alpha w tau seed meshWidth : ℝ)
    (hN : 1 < (N : ℝ)) (ha : 0 < alpha)
    (hraw : ∀ e ∈ rawSupport policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w),
      (e : ℝ) ≤ (N : ℝ)^topCap)
    (hd : d ∈ f075AllOwnerWallMembers policy N cap ((N : ℝ)^alpha)
      ((N : ℝ)^w) tau seed meshWidth) :
    roundingDivisorRank d ≤ ⌈topCap/alpha⌉₊ := by
  obtain ⟨_,_,hmem⟩ := Finset.mem_filter.mp hd
  exact f075_active_label_rank_le policy N cap d alpha w tau hN ha hraw
    (Finset.mem_filter.mp hmem).2.2.1

/-- For any upper bound M on the original retained ranks, partition
the actual all-rank member mass by its complete rank, minus three.
Each modulus is counted once. -/
theorem f075_allOwnerWall_mass_eq_rank_sum
    (policy : List ℕ → Bool) (N cap M : ℕ) (w z tau seed meshWidth : ℝ)
    (hrank : ∀ d ∈ f075AllOwnerWallMembers policy N cap w z tau seed meshWidth,
      roundingDivisorRank d ≤ M) :
    (∑ d ∈ f075AllOwnerWallMembers policy N cap w z tau seed meshWidth,
      1/(Nat.totient d : ℝ)) =
    ∑ k ∈ Finset.range (M+1),
      ∑ d ∈ f075OwnerWallMembers policy k N cap w z tau seed meshWidth,
        1/(Nat.totient d : ℝ) := by
  classical
  let U := f075AllOwnerWallMembers policy N cap w z tau seed meshWidth
  have hmap : ∀ d ∈ U, roundingDivisorRank d-3 ∈ Finset.range (M+1) := by
    intro d hd
    exact Finset.mem_range.mpr (by have h := hrank d hd; omega)
  have hfibre (k : ℕ) :
      U.filter (fun d => roundingDivisorRank d-3=k) =
        f075OwnerWallMembers policy k N cap w z tau seed meshWidth := by
    ext d
    constructor
    · intro hd
      obtain ⟨hu,hk⟩ := Finset.mem_filter.mp hd
      exact hk ▸ (Finset.mem_filter.mp hu).2.2
    · intro hd
      have hu := (Finset.mem_filter.mp hd).1
      have hr := (Finset.mem_filter.mp hd).2.1
      have hk : roundingDivisorRank d-3=k := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hu, by omega, hk.symm ▸ hd⟩, hk⟩
  have heq := Finset.sum_fiberwise_of_maps_to hmap (fun d => 1/(Nat.totient d : ℝ))
  calc
    _ = ∑ k ∈ Finset.range (M+1),
        ∑ d ∈ U.filter (fun d => roundingDivisorRank d-3=k),
          1/(Nat.totient d : ℝ) := heq.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hfibre k]

/-- A single positive width and threshold pay the full actual
rough-modulus wall mass for FIXED alpha. This does not claim the width
can be retained when alpha is subsequently decreased. -/
theorem exists_f075_allOwnerWall_mass_lt (alpha w eta : ℝ)
    (ha : 0 < alpha) (haw : alpha < w) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (policy : List ℕ → Bool) (N cap : ℕ) (rho meshWidth tau : ℝ),
        N0 ≤ N → 0 ≤ rho → 0 < tau → rho+4*meshWidth+4*tau ≤ width →
        (∀ e ∈ rawSupport policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w),
          (e : ℝ) ≤ (N : ℝ)^topCap) →
        (∑ d ∈ f075AllOwnerWallMembers policy N cap
          ((N : ℝ)^alpha) ((N : ℝ)^w) tau (baselineCap rho) meshWidth,
          1/(Nat.totient d : ℝ)) < eta := by
  classical
  let M := ⌈topCap/alpha⌉₊
  have hsmall : 0 < eta/(M+1:ℝ) := by positivity
  have hper (k : Fin (M+1)) := exists_f075_ownerWall_rank_mass_lt k.val
    alpha w (eta/(M+1:ℝ)) ha haw hsmall
  choose widths hwidths Nlarge hNlarge hmass using hper
  let W := (Finset.univ : Finset (Fin (M+1))).image widths
  have hW : W.Nonempty := ⟨widths 0, Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  let width := W.min' hW
  have hpos : 0 < width := by
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (Finset.min'_mem W hW)
    change 0 < W.min' hW
    rw [← he]
    exact hwidths i
  have hle (k : Fin (M+1)) : width ≤ widths k :=
    Finset.min'_le W _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  obtain ⟨Nstar,hstar⟩ := Finite.exists_le Nlarge
  refine ⟨width,hpos,max 2 Nstar,le_max_left _ _,?_⟩
  intro policy N cap rho meshWidth tau hN hrho ht hw hraw
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNr : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNstar : Nstar ≤ N := (le_max_right _ _).trans hN
  have hrank := f075_allOwnerWallMembers_rank_le policy N cap
  rw [f075_allOwnerWall_mass_eq_rank_sum policy N cap M _ _ tau (baselineCap rho)
    meshWidth (fun d hd => hrank d alpha w tau (baselineCap rho) meshWidth hNr ha hraw hd)]
  have hs (k : ℕ) (hk : k ∈ Finset.range (M+1)) :
      (∑ d ∈ f075OwnerWallMembers policy k N cap ((N : ℝ)^alpha)
        ((N : ℝ)^w) tau (baselineCap rho) meshWidth,1/(Nat.totient d : ℝ)) <
        eta/(M+1:ℝ) := by
    let i : Fin (M+1) := ⟨k,Finset.mem_range.mp hk⟩
    exact hmass i policy N cap rho meshWidth tau
      ((hstar i).trans hNstar) hrho ht (hw.trans (hle i))
  calc
    _ < ∑ _k ∈ Finset.range (M+1), eta/(M+1:ℝ) := by
      apply Finset.sum_lt_sum
      · intro k hk
        exact (hs k hk).le
      · exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos M),
          hs 0 (Finset.mem_range.mpr (Nat.succ_pos M))⟩
    _ = eta := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp


/-- The two literal original lower policies share an all-rank wall
budget after a fixed positive rough lower exponent has been chosen.
The reserve is independent of the actual table and covering cap.
The inequality still requires both coarse widths plus rho and fine
tau to fit the resulting wall tolerance. -/
theorem exists_f075_actual_both_allOwnerWall_mass_lt (alpha eta : ℝ)
    (ha : 0 < alpha) (haw : alpha < 417/5000) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (Sa Sh : CompactStart) (m N cap : ℕ) (e : ℚ) (rho tau : ℝ),
        N0 ≤ N → 0 ≤ rho → rho ≤ 1/2500 → 0 < tau →
        rho + 4*logPrimeMeshStep (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) m + 4*tau ≤ width →
        rho + 4*logPrimeMeshStep (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) m + 4*tau ≤ width →
        let ra := P2LowerCapPlanIntegerRetention.retainEven
          (compactPlan Sa (originalLowerSourceTable Sa m e rho) rho)
          (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) (baselineCap rho) N
        let rh := sourceBankRestoredPolicyFromTable Sh (originalLowerSourceTable Sh m e rho) rho N
        3 * (∑ d ∈ f075AllOwnerWallMembers ra N cap ((N : ℝ)^alpha)
          (cutoffA N) tau (baselineCap rho)
          (logPrimeMeshStep (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) m),
          1/(Nat.totient d : ℝ)) +
        (∑ d ∈ f075AllOwnerWallMembers rh N cap ((N : ℝ)^alpha)
          (cutoffH N) tau (baselineCap rho)
          (logPrimeMeshStep (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) m),
          1/(Nat.totient d : ℝ)) < eta := by
  have hsmall : 0 < eta/4 := by positivity
  have hawH : alpha < 19/125 := haw.trans (by norm_num)
  obtain ⟨wa,hwa,Na,hNa,haMass⟩ :=
    exists_f075_allOwnerWall_mass_lt alpha (417/5000) (eta/4) ha haw hsmall
  obtain ⟨wh,hwh,Nh,hNh,hhMass⟩ :=
    exists_f075_allOwnerWall_mass_lt alpha (19/125) (eta/4) ha hawH hsmall
  refine ⟨min wa wh,lt_min hwa hwh,max Na Nh,hNa.trans (le_max_left _ _),?_⟩
  intro Sa Sh m N cap e rho tau hN hrho hrhoMax ht hwa' hwh'
  dsimp only
  let ra := P2LowerCapPlanIntegerRetention.retainEven
    (compactPlan Sa (originalLowerSourceTable Sa m e rho) rho)
    (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicyFromTable Sh (originalLowerSourceTable Sh m e rho) rho N
  have hN2 : 2 ≤ N := hNa.trans ((le_max_left _ _).trans hN)
  have hNr : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hmargin : 2 * (417/5000 : ℝ) < baselineCap rho := by
    unfold baselineCap
    linarith only [hrhoMax]
  have hbase : baselineCap rho ≤ topCap := by
    unfold baselineCap topCap
    linarith only [hrho]
  have hA := haMass ra N cap rho
    (logPrimeMeshStep (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) m) tau
    ((le_max_left _ _).trans hN) hrho ht (hwa'.trans (min_le_left _ _))
    (fun d hd => compact_raw_modulus_le_topCap Sa
      (originalLowerSourceTable Sa m e rho) rho hNr cap ((N : ℝ)^alpha)
      (417/5000) hmargin hbase hd)
  have hH := hhMass rh N cap rho
    (logPrimeMeshStep (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) m) tau
    ((le_max_right _ _).trans hN) hrho ht (hwh'.trans (min_le_right _ _))
    (fun d hd => sourceBank_restored_raw_modulus_le_topCap_of_table Sh
      (originalLowerSourceTable Sh m e rho) rho hrho hrhoMax hNr cap
      ((N : ℝ)^alpha) hd)
  change (∑ d ∈ f075AllOwnerWallMembers ra N cap ((N : ℝ)^alpha) (cutoffA N)
    tau (baselineCap rho) (logPrimeMeshStep (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) m),
    1/(Nat.totient d : ℝ)) < eta/4 at hA
  change (∑ d ∈ f075AllOwnerWallMembers rh N cap ((N : ℝ)^alpha) (cutoffH N)
    tau (baselineCap rho) (logPrimeMeshStep (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) m),
    1/(Nat.totient d : ℝ)) < eta/4 at hH
  linarith only [hA,hH]

/-- The prescribed ceiling J is exactly the retained-rank bound at
the actual common presieve exponent. This is the arithmetic part of
the scale interface, not a claim of a positive complete cover margin. -/
theorem f075_scaleJ_eq_actual_rank_ceiling (epsilon : ℝ) :
    f075ScaleJ epsilon = ⌈topCap/(ordinaryNu*epsilon^2)⌉₊ := by
  rfl



/-- At the actual common presieve of the original two-start compiler,
the two wall sums have one fixed-epsilon tolerance. In particular this
is NOT a selection of epsilon after the width. -/
theorem exists_f075_common_presieve_ownerWall_budget (epsilon eta : ℝ)
    (he : 0 < epsilon) (heSmall : epsilon < 1/10000) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (Sa Sh : CompactStart) (m N : ℕ) (e : ℚ) (rho tau : ℝ),
        N0 ≤ N → 0 ≤ rho → rho ≤ 1/2500 → 0 < tau →
        rho + 4*logPrimeMeshStep (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) m + 4*tau ≤ width →
        rho + 4*logPrimeMeshStep (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) m + 4*tau ≤ width →
        let ra := P2LowerCapPlanIntegerRetention.retainEven
          (compactPlan Sa (originalLowerSourceTable Sa m e rho) rho)
          (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) (baselineCap rho) N
        let rh := sourceBankRestoredPolicyFromTable Sh (originalLowerSourceTable Sh m e rho) rho N
        3 * (∑ d ∈ f075AllOwnerWallMembers ra N (commonCap N) (commonPresieve epsilon N)
          (cutoffA N) tau (baselineCap rho)
          (logPrimeMeshStep (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) m),
          1/(Nat.totient d : ℝ)) +
        (∑ d ∈ f075AllOwnerWallMembers rh N (commonCap N) (commonPresieve epsilon N)
          (cutoffH N) tau (baselineCap rho)
          (logPrimeMeshStep (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) m),
          1/(Nat.totient d : ℝ)) < eta := by
  let alpha := ordinaryNu * epsilon^2
  have ha : 0 < alpha := mul_pos (by norm_num [ordinaryNu]) (sq_pos_of_pos he)
  have hs : epsilon^2 ≤ (1/10000 : ℝ)^2 := by nlinarith
  have haw : alpha < 417/5000 := by
    dsimp [alpha]
    norm_num [ordinaryNu]
    linarith only [hs]
  obtain ⟨width, hw, N0, hN0, hmass⟩ :=
    exists_f075_actual_both_allOwnerWall_mass_lt alpha eta ha haw heta
  refine ⟨width,hw,N0,hN0,?_⟩
  intro Sa Sh m N e rho tau hN hrho hrhoMax ht hA hH
  have hN2 : 2 ≤ N := hN0.trans hN
  have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hpre : commonPresieve epsilon N = (N : ℝ)^alpha := by
    unfold commonPresieve rootLevel alpha
    rw [Real.rpow_mul hNpos]
  dsimp only
  rw [hpre]
  exact hmass Sa Sh m N (commonCap N) e rho tau hN hrho hrhoMax ht hA hH


/-- Conditional scale.rev1 displacement budget for the literal actual
owner of an active rounded label, including rank zero. The original
raw support cap fixes J. No complete cover margin is manufactured
here, and the two local scale conditions remain separate. -/
theorem f075_active_label_actual_scale_displacement
    (policy : List ℕ → Bool) (N cap d : ℕ)
    (m0 epsilon w tau : ℝ) (he : 0 < epsilon)
    (hN : 1 < (N : ℝ)) (ht : 0 < tau)
    (hmesh : tau ≤ f075ScaleTauMax m0 epsilon)
    (hraw : ∀ e ∈ rawSupport policy N cap
      ((N : ℝ)^(ordinaryNu*epsilon^2)) ((N : ℝ)^w),
      (e : ℝ) ≤ (N : ℝ)^topCap)
    (hl : label N tau d ∈ retainedLabels policy N cap
      ((N : ℝ)^(ordinaryNu*epsilon^2)) ((N : ℝ)^w) tau) :
    let owner := retainedCellOwner policy N cap
      ((N : ℝ)^(ordinaryNu*epsilon^2)) ((N : ℝ)^w) tau (label N tau d)
    let r := roundingDivisorRank d
    |(∑ i : Fin r, P2LowerCapPlanIntegerRetention.coordinate N
        (roundingDivisorTuple r d i)) -
      (∑ i : Fin r, P2LowerCapPlanIntegerRetention.coordinate N
        (roundingDivisorTuple r owner i))| + 2*tau ≤ m0/256 := by
  dsimp only
  let alpha := ordinaryNu*epsilon^2
  let owner := retainedCellOwner policy N cap
    ((N : ℝ)^alpha) ((N : ℝ)^w) tau (label N tau d)
  let r := roundingDivisorRank d
  have ha : 0 < alpha := mul_pos (by norm_num [ordinaryNu]) (sq_pos_of_pos he)
  have hr : r ≤ f075ScaleJ epsilon := by
    rw [f075_scaleJ_eq_actual_rank_ceiling]
    exact f075_active_label_rank_le policy N cap d alpha w tau hN ha hraw hl
  have hlabel : label N tau owner = label N tau d :=
    (retainedCellOwner_raw_and_label policy N cap _ _ tau hl).2
  have hor : roundingDivisorRank owner = r := rounding_label_rank_eq hlabel
  exact f075_scale_coordinate_sum_budget m0 epsilon tau r ht.le hmesh hr
    (fun i => P2LowerCapPlanIntegerRetention.coordinate N (roundingDivisorTuple r d i))
    (fun i => P2LowerCapPlanIntegerRetention.coordinate N (roundingDivisorTuple r owner i))
    (fun i => rounding_same_label_close ht rfl hor hlabel.symm i)


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_active_label_rank_le
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_allOwnerWall_mass_eq_rank_sum
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_allOwnerWall_mass_lt

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_actual_both_allOwnerWall_mass_lt
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_scaleJ_eq_actual_rank_ceiling

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_common_presieve_ownerWall_budget

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_active_label_actual_scale_displacement
