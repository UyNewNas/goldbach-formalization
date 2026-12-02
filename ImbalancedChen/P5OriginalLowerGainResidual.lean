import ImbalancedChen.P5OriginalLowerGainTelescope
import ImbalancedChen.RosserShortPrefixAdmissibility

/-! F089 ordinary residual dictionary for the exact frozen lower trace.
No asymptotic or historical numerical certificate is used here. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators List
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable Code prefixCode)
open P2OriginalLowerCompactTraceBinding (codeAt)
open P5OriginalStartsCommonBetaCount
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

/-- Adding the new least prime at an even rank checks its own cube;
every inherited lower cube remains the literal previous test. -/
private theorem lowerGain_even_insert_iff (Q : ℝ) (p : ℕ) (pre : List ℕ)
    (hp : p.Prime) (hsort : (p::pre).Pairwise (· < ·))
    (hEven : Even (p::pre).length)
    (hpre : ordinaryRosserPrefixAdmissible true Q pre) :
    ordinaryRosserPrefixAdmissible true Q (p::pre) ↔
      (pre.prod : ℝ) * (p:ℝ)^3 < Q := by
  have hnd := (List.pairwise_cons.mp hsort).2.nodup
  have hmin := (List.pairwise_cons.mp hsort).1
  have hn : p ∉ pre.toFinset := by
    intro h
    exact (lt_irrefl p) (hmin p (List.mem_toFinset.mp h))
  have hprod : pre.toFinset.prod id = pre.prod := by
    simpa using List.prod_toFinset (fun q : ℕ => q) hnd
  have hfilter : (insert p pre.toFinset).filter (fun q => p ≤ q) = insert p pre.toFinset :=
    Finset.filter_eq_self.mpr fun q hq => by
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact le_rfl
      · exact (hmin q (List.mem_toFinset.mp hq)).le
  have hcard : Even (insert p pre.toFinset).card := by
    rw [Finset.card_insert_of_notMem hn, List.toFinset_card_of_nodup hnd]
    simpa only [List.length_cons] using hEven
  constructor
  · intro h
    have hc := h.2 p (by simp) (by simpa only [List.toFinset_cons,hfilter] using hcard)
    rw [List.toFinset_cons, hfilter, Finset.prod_insert hn, hprod, Nat.cast_mul] at hc
    convert hc using 1
    simp only [id_eq]
    ring
  · intro hc
    constructor
    · have hp2 : (1:ℝ) ≤ (p:ℝ)^2 := by
        have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
        nlinarith
      have hmul : (pre.prod:ℝ) * p ≤ (pre.prod:ℝ)*p^3 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        nlinarith [mul_nonneg (show (0:ℝ) ≤ p by positivity) (sub_nonneg.mpr hp2)]
      simpa only [List.prod_cons, Nat.cast_mul, mul_comm] using hmul.trans_lt hc
    · intro q hq hqc
      rw [List.toFinset_cons] at hq hqc ⊢
      rcases Finset.mem_insert.mp hq with rfl|hq
      · rw [hfilter, Finset.prod_insert hn, hprod, Nat.cast_mul]
        convert hc using 1
        simp only [id_eq]
        ring
      · have hqp : ¬ q ≤ p := not_le.mpr (hmin q (List.mem_toFinset.mp hq))
        have hf : (insert p pre.toFinset).filter (fun r => q ≤ r) =
            pre.toFinset.filter (fun r => q ≤ r) := by simp [Finset.filter_insert,hqp]
        rw [hf] at hqc ⊢
        exact hpre.2 q hq hqc

private theorem lowerGain_parity (pre : List ℕ) :
    evenListLength pre = decide (Even pre.length) := by
  induction pre with
  | nil => rfl
  | cons p ps ih =>
      simp only [evenListLength,ih,List.length_cons,Nat.even_add_one,decide_not]

private theorem lowerGain_codeAt_append_prefix (S : CompactStart) (m r s : ℕ)
    (xs ys : List ℝ) (hr : r ≤ xs.length) (hrs : r ≤ s) :
    prefixCode r (codeAt S m s (xs++ys)) = prefixCode r (codeAt S m r xs) := by
  funext i
  by_cases hi : i.val < r
  · have his : i.val < s := lt_of_lt_of_le hi hrs
    have hix : i.val < xs.length := lt_of_lt_of_le hi hr
    simp only [prefixCode, if_pos hi,codeAt,incomingCode,physicalCode,marked,
      List.map_append,List.getD_eq_getElem?_getD,List.getElem?_take,if_pos his,
      List.getElem?_append,if_pos (show i.val < (xs.map (fun x => (x,false))).length by simpa using hix)]
  · simp [prefixCode,hi]

private theorem lowerGain_cap3_congr (S : CompactStart) {m : ℕ}
    (T : BranchTable m) (rho : ℝ) (c d : Code m)
    (h : prefixCode 3 c = prefixCode 3 d) :
    cap3 S T rho c = cap3 S T rho d := by
  simp only [cap3,checkedCap,checkedChoice,show (3:Fin 6).val = 3 from rfl,h]

private theorem lowerGain_cap4_congr (S : CompactStart) {m : ℕ}
    (T : BranchTable m) (rho : ℝ) (c d : Code m)
    (h3 : prefixCode 3 c = prefixCode 3 d) (h4 : prefixCode 4 c = prefixCode 4 d) :
    cap4 S T rho c = cap4 S T rho d := by
  simp only [cap4,checkedCap,checkedChoice,show (4:Fin 6).val = 4 from rfl,
    lowerGain_cap3_congr S T rho c d h3,h4]

private theorem lowerGain_compact_trace_cap3 (S : CompactStart) {m : ℕ}
    (T : BranchTable m) (rho : ℝ) (N : ℕ) (pre : List ℕ) (h : pre.length = 3) :
    (integerTrace (compactPlan S T rho) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
      (baselineCap rho) N pre).cap = cap3 S T rho (codeAt S m 3 (physicalWord N pre)) := by
  obtain ⟨p,q,r,rfl⟩ : ∃ p q r, pre = [p,q,r] := by
    match pre with
    | a::b::c::rest =>
      have hrest : rest.length = 0 := by
        change rest.length + 1 + 1 + 1 = 3 at h
        omega
      have : rest = [] := List.length_eq_zero_iff.mp hrest
      subst rest
      exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] => simp at h
  rw [integerTrace_cons]
  have hcap : (integerTrace (compactPlan S T rho) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
      (baselineCap rho) N [q,r]).cap = baselineCap rho := by
    simp [integerTrace,physicalWord,run,step,root,planChoice,CapChoice.freeze]
  rw [P2OriginalLowerCompactTraceBinding.compact_step_three_cap S T rho
    (coordinate N p) _ (by simp [physicalWord]) hcap]
  simp [physicalWord]

private theorem lowerGain_compact_trace_cap4 (S : CompactStart) {m : ℕ}
    (T : BranchTable m) (rho : ℝ) (N : ℕ) (pre : List ℕ) (h : pre.length = 4) :
    (integerTrace (compactPlan S T rho) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
      (baselineCap rho) N pre).cap = cap4 S T rho (codeAt S m 4 (physicalWord N pre)) := by
  cases pre with
  | nil => simp at h
  | cons p pre =>
    have h3 : pre.length = 3 := by simp at h; omega
    rw [integerTrace_cons]
    have hcode : prefixCode 3 (codeAt S m 4 (physicalWord N (p::pre))) =
        prefixCode 3 (codeAt S m 3 (physicalWord N pre)) := by
      rw [physicalWord_cons]
      exact lowerGain_codeAt_append_prefix S m 3 4 _ _ (by simp [physicalWord,h3]) (by decide)
    have hcap := lowerGain_compact_trace_cap3 S T rho N pre h3
    rw [← lowerGain_cap3_congr S T rho _ _ hcode] at hcap
    rw [P2OriginalLowerCompactTraceBinding.compact_step_four_cap S T rho
      (coordinate N p) _ (by simp [physicalWord,h3]) (by simpa only [physicalWord_cons,integerTrace_word] using hcap)]
    simp only [integerTrace_word,physicalWord_cons]

/-- The original compact trace can only raise its actual frozen cap.
The rank-4 and rank-5 cases explicitly read the same earlier code. -/
theorem lowerGain_compact_step_cap_mono (S : CompactStart) {m : ℕ}
    (T : BranchTable m) (rho : ℝ) (N p : ℕ) (pre : List ℕ) :
    (integerTrace (compactPlan S T rho) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
      (baselineCap rho) N pre).cap ≤
    (integerTrace (compactPlan S T rho) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
      (baselineCap rho) N (p::pre)).cap := by
  let P := compactPlan S T rho
  let H := integerTrace P (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N pre
  have hword : (H.word++[coordinate N p]).length = pre.length+1 := by simp [H,physicalWord]
  change H.cap ≤ (integerTrace P _ _ _ N (p::pre)).cap
  rw [integerTrace_cons]
  by_cases h3 : pre.length = 2
  · have hseed : H.cap = baselineCap rho := by
      obtain ⟨q,r,rfl⟩ : ∃ q r, pre = [q,r] := by
        match pre with
        | q::r::rest =>
          have hrest : rest.length = 0 := by
            change rest.length + 1 + 1 = 2 at h3
            omega
          have : rest = [] := List.length_eq_zero_iff.mp hrest
          subst rest
          exact ⟨q,r,rfl⟩
        | [] | [_] => simp at h3
      simp [H,P,integerTrace,physicalWord,run,step,root,planChoice,CapChoice.freeze]
    rw [P2OriginalLowerCompactTraceBinding.compact_step_three_cap S T rho
      (coordinate N p) H (by simp [H,physicalWord,h3]) hseed,hseed]
    exact checkedCap_monotone S T 3 _ _
  · by_cases h4 : pre.length = 3
    · have hc : prefixCode 3 (codeAt S m 4 (H.word++[coordinate N p])) =
          prefixCode 3 (codeAt S m 3 (physicalWord N pre)) := by
        rw [show H.word = physicalWord N pre by simp [H]]
        exact lowerGain_codeAt_append_prefix S m 3 4 _ _ (by simp [physicalWord,h4]) (by decide)
      have hcap : H.cap = cap3 S T rho (codeAt S m 4 (H.word++[coordinate N p])) := by
        rw [lowerGain_cap3_congr S T rho _ _ hc]
        exact lowerGain_compact_trace_cap3 S T rho N pre h4
      rw [P2OriginalLowerCompactTraceBinding.compact_step_four_cap S T rho
        (coordinate N p) H (by simp [H,physicalWord,h4]) hcap,hcap]
      exact checkedCap_monotone S T 4 _ _
    · by_cases h5 : pre.length = 4
      · have hc3 : prefixCode 3 (codeAt S m 5 (H.word++[coordinate N p])) =
            prefixCode 3 (codeAt S m 4 (physicalWord N pre)) := by
          rw [show H.word = physicalWord N pre by simp [H]]
          calc
            _ = prefixCode 3 (codeAt S m 3 (physicalWord N pre)) :=
              lowerGain_codeAt_append_prefix S m 3 5 _ _ (by simp [physicalWord,h5]) (by decide)
            _ = _ := by
              simpa only [List.append_nil] using
                (lowerGain_codeAt_append_prefix S m 3 4 (physicalWord N pre) []
                  (by simp [physicalWord,h5]) (by decide)).symm
        have hc4 : prefixCode 4 (codeAt S m 5 (H.word++[coordinate N p])) =
            prefixCode 4 (codeAt S m 4 (physicalWord N pre)) := by
          rw [show H.word = physicalWord N pre by simp [H]]
          exact lowerGain_codeAt_append_prefix S m 4 5 _ _ (by simp [physicalWord,h5]) (by decide)
        have hcap : H.cap = cap4 S T rho (codeAt S m 5 (H.word++[coordinate N p])) := by
          rw [lowerGain_cap4_congr S T rho _ _ hc3 hc4]
          exact lowerGain_compact_trace_cap4 S T rho N pre h5
        rw [P2OriginalLowerCompactTraceBinding.compact_step_five_cap S T rho
          (coordinate N p) H (by simp [H,physicalWord,h5]) hcap,hcap]
        exact checkedCap_monotone S T 5 _ _
      · rw [no_new_cap_outside_345 P _ _ H _ (by rw [hword]; omega)]

private theorem lowerGain_stage_step_cap_mono (S : CompactStart) {m : ℕ}
    (T : BranchTable m) (rho : ℝ) (k : ℕ) (hk : k ≤ 5) (N p : ℕ) (pre : List ℕ) :
    (integerTrace (lowerGainStagePlan (compactPlan S T rho) k)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N pre).cap ≤
    (integerTrace (lowerGainStagePlan (compactPlan S T rho) k)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N (p::pre)).cap := by
  by_cases h : k ≤ pre.length
  · rw [lowerGainStage_cap_after _ k _ _ _ N p pre h]
  · have hl : (p::pre).length ≤ k := by simp only [List.length_cons]; omega
    have hnew := lowerGainStage_trace_agree (compactPlan S T rho) k 5
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N (p::pre) hl (hl.trans hk)
    have hold := lowerGainStage_trace_agree (compactPlan S T rho) k 5
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N pre (by simp at hl; omega)
      (by simp at hl; omega)
    rw [hnew, hold, lowerGainStagePlan_five]
    exact lowerGain_compact_step_cap_mono S T rho N p pre

private theorem lowerGain_stage_cap_ge_seed (S : CompactStart) {m : ℕ}
    (T : BranchTable m) (rho : ℝ) (k : ℕ) (hk : k ≤ 5) (N : ℕ) (pre : List ℕ) :
    baselineCap rho ≤ (integerTrace (lowerGainStagePlan (compactPlan S T rho) k)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N pre).cap := by
  induction pre with
  | nil => exact le_rfl
  | cons p pre ih => exact ih.trans (lowerGain_stage_step_cap_mono S T rho k hk N p pre)

private theorem lowerGain_prime_lt_level {N p : ℕ} (hN : 1 < (N:ℝ))
    (hp : p.Prime) {seed cap : ℝ} (hs : 2*coordinate N p < seed) (hc : seed ≤ cap) :
    (p:ℝ) < (N:ℝ)^cap := by
  rw [← coordinate_power hN hp.pos]
  apply Real.rpow_lt_rpow_of_exponent_lt hN
  have hcoord : 0 ≤ coordinate N p := by
    unfold coordinate
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (Real.log_pos hN).le
  linarith

/-- Actual accepted prefixes of every truncated source stage satisfy
all ordinary inherited tests at their ACTUAL frozen cap. -/
theorem lowerGain_stage_trace_admissible (S : CompactStart) {m : ℕ}
    (T : BranchTable m) (rho : ℝ) (k : ℕ) (hk : k ≤ 5) (N : ℕ)
    (hN : 1 < (N:ℝ)) (hseed : 0 < baselineCap rho) (pre : List ℕ)
    (hprime : ∀ p ∈ pre, p.Prime) (hsort : pre.Pairwise (· < ·))
    (hinit : ∀ p ∈ pre, 2*coordinate N p < baselineCap rho)
    (hret : retainEven (lowerGainStagePlan (compactPlan S T rho) k)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N pre = true) :
    ordinaryRosserPrefixAdmissible true
      ((N:ℝ)^(integerTrace (lowerGainStagePlan (compactPlan S T rho) k)
        (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N pre).cap) pre := by
  let P := lowerGainStagePlan (compactPlan S T rho) k
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed := baselineCap rho
  change retainEven P a b seed N pre = true at hret
  change ordinaryRosserPrefixAdmissible true ((N:ℝ)^(integerTrace P a b seed N pre).cap) pre
  induction pre with
  | nil => exact ordinaryRosserPrefixAdmissible_nil true (Real.one_lt_rpow hN hseed)
  | cons p pre ih =>
    obtain ⟨hretpre,hadm⟩ := (retainEven_cons_iff P a b seed N p pre).mp hret
    have hp := hprime p (by simp)
    have hp' : ∀ q ∈ pre, q.Prime := fun q hq => hprime q (by simp [hq])
    have hpre := ih hp' (List.pairwise_cons.mp hsort).2
      (fun q hq => hinit q (by simp [hq])) hretpre
    let C := (integerTrace P a b seed N pre).cap
    have hc : seed ≤ C := lowerGain_stage_cap_ge_seed S T rho k hk N pre
    have hlevel := lowerGain_prime_lt_level hN hp (hinit p (by simp)) hc
    have hnext : ordinaryRosserPrefixAdmissible true ((N:ℝ)^C) (p::pre) := by
      by_cases he : Even pre.length
      · have hsign : evenListLength pre = true := by rw [lowerGain_parity]; simp [he]
        have heq := ordinaryParityRosserPolicy_eq_full_on_valid_prefix true ((N:ℝ)^C)
          pre true p hpre hsign.symm hp (fun _ => hlevel) hsort
        have htest : ordinaryParityRosserPolicy true ((N:ℝ)^C) (!true) (p::pre) = true := by
          simp [ordinaryParityRosserPolicy]
        rw [heq] at htest
        exact of_decide_eq_true htest
      · have hne : 0 < pre.length := by
          by_contra hn
          have hz : pre.length = 0 := by omega
          exact he (by simp [hz])
        have hEven : Even (p::pre).length := by
          rw [List.length_cons,Nat.even_add_one]
          exact he
        have hmod : (pre.length+1)%2=0 := Nat.even_iff.mp (by simpa only [List.length_cons] using hEven)
        have hcube := (even_rank_cube P a b seed N p pre hne hmod).mp hadm
        have htest := (cube_test_integer_iff hN hp.pos pre
          (fun q hq => (hp' q hq).pos) C).mp hcube
        exact (lowerGain_even_insert_iff _ p pre hp hsort hEven hpre).mpr htest
    apply ordinaryRosserPrefixAdmissible_mono true (p::pre) _ hnext
    exact Real.rpow_le_rpow_of_exponent_le hN.le
      (lowerGain_stage_step_cap_mono S T rho k hk N p pre)


/-- Below a frozen positive-rank prefix, the actual stage policy is
exactly the ordinary lower parity continuation at that frozen level.
The full prior admissibility is obtained from the checked trace. -/
private theorem lowerGain_stage_frozen_polynomial (S : CompactStart) {m : ℕ}
    (T : BranchTable m) (rho : ℝ) (k : ℕ) (hk : k ≤ 5) (N : ℕ)
    (hN : 1 < (N:ℝ)) (hseed : 0 < baselineCap rho)
    (pre remaining : List ℕ) (positive : Bool) (mass : ℝ)
    (hdepth : k ≤ pre.length) (hne : 0 < pre.length)
    (hsign : positive = evenListLength pre)
    (hprime : ∀ p ∈ remaining.reverse ++ pre, p.Prime)
    (hsort : (remaining.reverse ++ pre).Pairwise (· < ·))
    (hinit : ∀ p ∈ remaining.reverse ++ pre, 2*coordinate N p < baselineCap rho)
    (hret : retainEven (lowerGainStagePlan (compactPlan S T rho) k)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N pre = true) :
    let P := lowerGainStagePlan (compactPlan S T rho) k
    let a : ℝ := S.epsilon
    let b : ℝ := startCutoff S.start
    let seed := baselineCap rho
    let C := (integerTrace P a b seed N pre).cap
    firstExitRetainedPolynomial (evenFirstExitPolicy (retainEven P a b seed N))
      (fun p : ℕ => 1/((p:ℝ)-1)) pre positive mass remaining =
    firstExitRetainedPolynomial (ordinaryParityRosserPolicy true ((N:ℝ)^C))
      (fun p : ℕ => 1/((p:ℝ)-1)) pre positive mass remaining := by
  dsimp only
  let P := lowerGainStagePlan (compactPlan S T rho) k
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed := baselineCap rho
  let h : ℕ → ℝ := fun p => 1/((p:ℝ)-1)
  change retainEven P a b seed N pre = true at hret
  change firstExitRetainedPolynomial (evenFirstExitPolicy (retainEven P a b seed N))
      h pre positive mass remaining =
    firstExitRetainedPolynomial (ordinaryParityRosserPolicy true
      ((N:ℝ)^(integerTrace P a b seed N pre).cap)) h pre positive mass remaining
  induction remaining generalizing pre positive mass with
  | nil => rfl
  | cons q qs ih =>
    let C := (integerTrace P a b seed N pre).cap
    have hsort' : (qs.reverse ++ q::pre).Pairwise (· < ·) := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hsort
    have hprime' : ∀ p ∈ qs.reverse ++ q::pre, p.Prime := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hprime
    have hinit' : ∀ p ∈ qs.reverse ++ q::pre, 2*coordinate N p < seed := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hinit
    have hsub : qs.reverse ++ pre <+ qs.reverse ++ q::pre :=
      (List.Sublist.refl qs.reverse).append ((List.Sublist.refl pre).cons q)
    have hpre := lowerGain_stage_trace_admissible S T rho k hk N hN hseed pre
      (fun p hp => hprime' p (by simp [hp]))
      (List.pairwise_cons.mp (List.pairwise_append.mp hsort').2.1).2
      (fun p hp => hinit' p (by simp [hp])) hret
    have hq := hprime' q (by simp)
    have hqR := lowerGain_prime_lt_level hN hq (hinit' q (by simp))
      (lowerGain_stage_cap_ge_seed S T rho k hk N pre)
    have htest :
        evenFirstExitPolicy (retainEven P a b seed N) (!positive) (q::pre) =
        ordinaryParityRosserPolicy true ((N:ℝ)^C) (!positive) (q::pre) := by
      cases hp : positive with
      | true => simp [ordinaryParityRosserPolicy,evenFirstExitPolicy]
      | false =>
        have he : ¬Even pre.length := by
          have hs := hsign.symm
          rw [hp,lowerGain_parity] at hs
          exact of_decide_eq_false hs
        have heven : Even (q::pre).length := by
          rw [List.length_cons,Nat.even_add_one]
          exact he
        have hmod : (pre.length+1)%2=0 := Nat.even_iff.mp (by simpa only [List.length_cons] using heven)
        have htest : retainEven P a b seed N (q::pre) = true ↔
            ordinaryRosserPrefixAdmissible true ((N:ℝ)^C) (q::pre) := by
          rw [retainEven_cons_iff, and_iff_right hret,
            even_rank_cube P a b seed N q pre hne hmod,
            cube_test_integer_iff hN hq.pos pre (fun p hp => (hprime' p (by simp [hp])).pos),
            lowerGain_even_insert_iff _ q pre hq (List.pairwise_append.mp hsort').2.1 heven hpre]
        simp only [ordinaryParityRosserPolicy,if_true,Bool.not_false,evenFirstExitPolicy,
          Bool.not_true,Bool.false_or]
        cases hr : retainEven P a b seed N (q::pre)
        · exact (decide_eq_false (fun h => by simpa [hr] using htest.mpr h)).symm
        · exact (decide_eq_true (htest.mp hr)).symm
    have hfreeze : (integerTrace P a b seed N (q::pre)).cap = C :=
      lowerGainStage_cap_after _ k _ _ _ N q pre hdepth
    have hskip := ih pre positive mass hdepth hne hsign
      (fun p hp => hprime' p (hsub.subset hp)) (hsort'.sublist hsub)
      (fun p hp => hinit' p (hsub.subset hp)) hret
    change firstExitRetainedPolynomial (evenFirstExitPolicy (retainEven P a b seed N))
      h pre positive mass (q::qs) =
        firstExitRetainedPolynomial (ordinaryParityRosserPolicy true ((N:ℝ)^C)) h
          pre positive mass (q::qs)
    simp only [firstExitRetainedPolynomial]
    rw [hskip,htest]
    by_cases ht : ordinaryParityRosserPolicy true ((N:ℝ)^C) (!positive) (q::pre) = true
    · have hr : retainEven P a b seed N (q::pre) = true := by
        have hh := htest.trans ht
        cases hp : positive with
        | false => simpa [hp,evenFirstExitPolicy] using hh
        | true =>
          have he : Even pre.length := by
            have hs := hsign.symm
            rw [hp,lowerGain_parity] at hs
            exact of_decide_eq_true hs
          have hodd : (pre.length+1)%2≠0 := by
            rw [Nat.even_iff] at he
            omega
          exact (odd_rank_bypass P a b seed N q pre hne hodd).mpr hret
      have hselect := ih (q::pre) (!positive) (mass*h q)
        (by simp; omega) (by simp) (by rw [hsign]; rfl) hprime' hsort' hinit' hr
      rw [hfreeze] at hselect
      simp only [if_pos ht,hselect]
      rfl
    · simp only [if_neg ht]
      rfl

/-- The actual frozen cap is expressed at the exact integer history. -/
def lowerGainLevel (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (k N : ℕ) (pre : List ℕ) : ℝ :=
  (N:ℝ)^(integerTrace (lowerGainStagePlan
    (compactPlan S (originalLowerSourceTable S m e rho) rho) k)
    (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N pre).cap

/-- Both stages use the same actual frontier. At that frontier the
subtree polynomial is the literal signed ordinary residual density,
with no supplied prefix-admissibility or mass hypothesis. -/
private theorem lowerGain_actual_frontier_residual (S : CompactStart) (m : ℕ)
    (e : ℚ) (rho w : ℝ) (k N : ℕ) (hk : 2 ≤ k) (hk5 : k+1 ≤ 5)
    (hN : 1 < (N:ℝ)) (hw : 0 < w) (hmargin : 2*w < baselineCap rho)
    (state : FirstExitDepthState ℕ)
    (hstate : state ∈ firstExitDepthFrontier (k+1)
      (evenFirstExitPolicy (lowerGainPolicy S m e rho k N))
      (fun p : ℕ => 1/((p:ℝ)-1)) [] true 1
      (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^w)))
    (j : ℕ) (hj : j=k ∨ j=k+1) :
    firstExitRetainedPolynomial (evenFirstExitPolicy (lowerGainPolicy S m e rho j N))
      (fun p : ℕ => 1/((p:ℝ)-1)) state.selectedPrefix state.positive
        state.mass state.remaining =
      actualFrozenFrontierDensityTerm true N (commonCap N)
        (lowerGainLevel S m e rho j N) state.selectedPrefix := by
  let carrier := roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^w)
  let parent := evenFirstExitPolicy (lowerGainPolicy S m e rho k N)
  let h : ℕ → ℝ := fun p => 1/((p:ℝ)-1)
  let T := originalLowerSourceTable S m e rho
  obtain ⟨hlen,hsort,hprod,hcut,hrem,hsign,hmass⟩ :=
    actualPrimeFrontier_geometry (k+1) (by omega) parent N (commonCap N) ((N:ℝ)^w) state hstate
  have hsub : state.selectedPrefix.reverse ++ state.remaining <+ carrier := by
    simpa using firstExitDepthFrontier_selected_remaining_sublist (k+1) parent h
      [] carrier true 1 state hstate
  have hprime : ∀ p ∈ state.remaining.reverse ++ state.selectedPrefix, p.Prime := by
    intro p hp
    apply mem_roughPrimeUniverse_prime
    apply hsub.subset
    simpa only [List.mem_append,List.mem_reverse,or_comm] using hp
  have hinit : ∀ p ∈ state.remaining.reverse ++ state.selectedPrefix,
      2*coordinate N p < baselineCap rho := by
    intro p hp
    apply P2LowerIntegerRetainedSupport.actual_prime_initial_square hN 0 w _ hmargin
    apply hsub.subset
    simpa only [List.mem_append,List.mem_reverse,or_comm] using hp
  have hsort' : (state.remaining.reverse ++ state.selectedPrefix).Pairwise (· < ·) := by
    have hs := (roughPrimeUniverse_pairwise_gt N (commonCap N) 0 ((N:ℝ)^w)).sublist hsub
    have hr : (state.selectedPrefix.reverse ++ state.remaining).reverse.Pairwise (· < ·) :=
      List.pairwise_reverse.mpr hs
    simpa only [List.reverse_append,List.reverse_reverse] using hr
  have hleaf := firstExitDepthFrontier_toLeaf_mem (k+1) parent h [] carrier true 1 state hstate
  obtain ⟨chosen,hchosen,hvalid,heq⟩ :=
    exists_validSelection_of_mem_firstExitRetainedLeaves parent h [] carrier true 1 _ hleaf
  have hret : lowerGainPolicy S m e rho k N state.selectedPrefix = true := by
    have hh := (P2LowerIntegerRetainedSupport.validSelection_iff_computed_trace
      (lowerGainStagePlan (compactPlan S T rho) k) (S.epsilon:ℝ) (startCutoff S.start:ℝ)
      (baselineCap rho) N chosen [] rfl (fun p hp =>
        P2LowerIntegerRetainedSupport.actual_prime_initial_square hN 0 w _ hmargin
          (hchosen.subset hp))).mp hvalid
    change state.selectedPrefix = chosen.reverse ++ [] at heq
    rw [heq]
    exact hh
  have hretj : lowerGainPolicy S m e rho j N state.selectedPrefix = true := by
    rcases hj with rfl|rfl
    · exact hret
    · unfold lowerGainPolicy
      rw [lowerGainStage_accept_agree _ k _ _ _ N _ hlen.le]
      exact hret
  have hjlen : j ≤ state.selectedPrefix.length := by omega
  have hj5 : j ≤ 5 := by omega
  have hseed : 0 < baselineCap rho := by linarith
  have hpre := lowerGain_stage_trace_admissible S T rho j hj5 N hN hseed state.selectedPrefix
    (fun p hp => hprime p (by simp [hp])) hsort (fun p hp => hinit p (by simp [hp])) hretj
  have hpoly := lowerGain_stage_frozen_polynomial S T rho j hj5 N hN hseed
    state.selectedPrefix state.remaining state.positive state.mass hjlen (by omega)
    hsign hprime hsort' hinit hretj
  dsimp only at hpoly
  change firstExitRetainedPolynomial (evenFirstExitPolicy (lowerGainPolicy S m e rho j N))
    h state.selectedPrefix state.positive state.mass state.remaining =
    firstExitRetainedPolynomial (ordinaryParityRosserPolicy true
    (lowerGainLevel S m e rho j N state.selectedPrefix)) h state.selectedPrefix
    state.positive state.mass state.remaining at hpoly
  change ordinaryRosserPrefixAdmissible true
    (lowerGainLevel S m e rho j N state.selectedPrefix) state.selectedPrefix at hpre
  rw [hpoly,hrem]
  change firstExitRetainedPolynomial (ordinaryParityRosserPolicy true
    (lowerGainLevel S m e rho j N state.selectedPrefix))
    (fun p : ℕ => 1/((p:ℝ)-1)) state.selectedPrefix state.positive state.mass
    (roughPrimeUniverse N (commonCap N) 0 (state.selectedPrefix.headD 0 : ℝ)) = _
  rw [firstExitRetainedPolynomial_ordinaryParityRosser_continuation_actualDensity
    true N (commonCap N) _ _ _ hpre hsort hprod
      (by intro he; rw [he] at hlen; simp at hlen)
      hcut _ _ hsign,hsign,hmass]
  rfl

/-- Exact signed ordinary residual differences on the actual parent
frontier, for ranks 3,4,5. The sign is negative at ranks 3 and 5 and
positive at rank 4, encoded by the original evenListLength. -/
def actualLowerStageGain (S : CompactStart) (m : ℕ) (e : ℚ) (rho w : ℝ)
    (k N : ℕ) : ℝ :=
  ((firstExitDepthFrontier (k+1)
    (evenFirstExitPolicy (lowerGainPolicy S m e rho k N))
    (fun p : ℕ => 1/((p:ℝ)-1)) [] true 1
      (roughPrimeUniverse N (commonCap N) 0 ((N:ℝ)^w))).map
    (fun state => actualFrozenFrontierDensityTerm true N (commonCap N)
      (lowerGainLevel S m e rho (k+1) N) state.selectedPrefix -
      actualFrozenFrontierDensityTerm true N (commonCap N)
      (lowerGainLevel S m e rho k N) state.selectedPrefix)).sum

theorem lowerGainDensity_stage_ordinary (S : CompactStart) (m : ℕ)
    (e : ℚ) (rho w : ℝ) (k N : ℕ) (hk : 2 ≤ k) (hk5 : k+1 ≤ 5)
    (hN : 1 < (N:ℝ)) (hw : 0 < w) (hmargin : 2*w < baselineCap rho) :
    lowerGainDensity S m e rho (k+1) N ((N:ℝ)^w) -
      lowerGainDensity S m e rho k N ((N:ℝ)^w) =
        actualLowerStageGain S m e rho w k N := by
  rw [lowerGainDensity_stage_difference]
  unfold actualLowerStageGain
  apply congrArg List.sum
  apply List.map_congr_left
  intro state hstate
  rw [lowerGain_actual_frontier_residual S m e rho w k N hk hk5 hN hw hmargin state hstate
    (k+1) (Or.inr rfl),
    lowerGain_actual_frontier_residual S m e rho w k N hk hk5 hN hw hmargin state hstate
      k (Or.inl rfl)]

/-- F089 finite arithmetic form of the three ordinary density gains:
all three terms have literal ordinary residual densities, on the same
source-generated cap trace and the respective genuine parent frontier. -/
theorem lowerGainDensity_three_four_five_ordinary (S : CompactStart) (m : ℕ)
    (e : ℚ) (rho w : ℝ) (N : ℕ) (hN : 1 < (N:ℝ)) (hw : 0 < w)
    (hmargin : 2*w < baselineCap rho) :
    rawFullStart N ((N:ℝ)^w) (retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
        (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N) -
      lowerGainDensity S m e rho 2 N ((N:ℝ)^w) =
      actualLowerStageGain S m e rho w 2 N +
        actualLowerStageGain S m e rho w 3 N + actualLowerStageGain S m e rho w 4 N := by
  have h3 := lowerGainDensity_stage_ordinary S m e rho w 2 N (by decide) (by decide) hN hw hmargin
  have h4 := lowerGainDensity_stage_ordinary S m e rho w 3 N (by decide) (by decide) hN hw hmargin
  have h5 := lowerGainDensity_stage_ordinary S m e rho w 4 N (by decide) (by decide) hN hw hmargin
  rw [← lowerGainPolicy_five S m e rho N]
  change lowerGainDensity S m e rho 5 N ((N:ℝ)^w) -
    lowerGainDensity S m e rho 2 N ((N:ℝ)^w) = _
  linarith only [h3,h4,h5]


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
