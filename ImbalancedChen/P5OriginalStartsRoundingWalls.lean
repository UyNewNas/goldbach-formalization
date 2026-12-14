import ImbalancedChen.P5OriginalStartsRoundedSupport
import ImbalancedChen.AffinePrimeWallReserve

/-! F075: finite coarse-code walls and the literal even-rank cube gates
of the same compact lower-start trace. A fine-cell change is harmless
away from this finite family of affine walls. -/
namespace ImbalancedChen.P5OriginalStartsCommonBetaCount

noncomputable section
open scoped Classical BigOperators List
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open P2LowerFiniteCellRounding
open P2LowerCanonicalRetainedTrace
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable Code)
open Filter Topology

private abbrev CapIndex (m : ℕ) := Option (Fin 6 × (Fin 5 → CellCode m × Bool))

private def capValue {m : ℕ} (P : CapPlan 5 m) (seed : ℝ) : CapIndex m → ℝ
  | none => seed
  | some (rank,code) =>
      match P.choose rank code with
      | .inherit _ => seed
      | .fresh c _ => c

private theorem step_cap_in_range {m : ℕ} (P : CapPlan 5 m)
    (a b seed : ℝ) (H : Trace) (x : ℝ)
    (h : ∃ c : CapIndex m, H.cap = capValue P seed c) :
    ∃ c : CapIndex m, (step P a b H x).cap = capValue P seed c := by
  change ∃ c : CapIndex m,
    (planChoice P a b (H.word++[x])).freeze H.cap = capValue P seed c
  unfold planChoice
  split_ifs
  · unfold incomingChoice
    generalize hr : (⟨min (H.word++[x]).length 5, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin 6) = rank
    let code := incomingCode a b 5 m (H.word++[x]).length (marked (H.word++[x]))
    change ∃ c : CapIndex m, (P.choose rank code).freeze H.cap = capValue P seed c
    cases hc : P.choose rank code with
    | inherit s => simpa only [CapChoice.freeze] using h
    | fresh c s =>
        exact ⟨some (rank,code), by simp only [capValue,hc,CapChoice.freeze]⟩
  · simpa only [CapChoice.freeze] using h

private theorem side_stable (x y c e : ℝ) (hxy : |x-y| ≤ e)
    (haway : e < |x-c|) : (x < c ↔ y < c) ∧ (c≤x ↔ c≤y) := by
  have h := abs_le.mp hxy
  by_cases hx : x < c
  · rw [abs_of_neg (sub_neg.mpr hx)] at haway
    have hy : y < c := by linarith
    simp [hx,hy,not_le_of_gt hx,not_le_of_gt hy]
  · have hx' : c≤x := le_of_not_gt hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx')] at haway
    have hy : c < y := by linarith
    simp [hx,not_lt_of_ge hy.le,hx',hy.le]

private theorem coarseCode_stable {a b x y tau : ℝ} (m : ℕ) (hab : a < b)
    (hxy : |x-y| ≤ tau)
    (haway : ∀ j : ℕ, j ≤ m + 1 → tau < |x-logPrimeMeshPoint a b m j|) :
    exponentCode a b m x = exponentCode a b m y := by
  have ha := side_stable x y a tau hxy (by simpa using haway 0 (by omega))
  have hb := side_stable x y b tau hxy (by simpa using haway (m+1) le_rfl)
  have hr : x∈Set.Ico a b ↔ y∈Set.Ico a b := by
    exact and_congr ha.2 hb.1
  by_cases hx : x∈Set.Ico a b
  · have hy := hr.mp hx
    obtain ⟨j,hj⟩ := exists_logPrimeMeshInterval a b m hx
    have hl := side_stable x y (logPrimeMeshPoint a b m j.val) tau hxy
      (haway j.val (by omega))
    have hu := side_stable x y (logPrimeMeshPoint a b m (j.val+1)) tau hxy
      (haway (j.val+1) (by omega))
    have hjy : y∈exponentCell a b m (some j) := ⟨hl.2.mp hj.1,hu.1.mp hj.2⟩
    have hjx : x∈exponentCell a b m (some j) := hj
    exact (exponentCode_eq_of_cell hab ⟨hx.1,hx.2.le⟩ hjx).trans
      (exponentCode_eq_of_cell hab ⟨hy.1,hy.2.le⟩ hjy).symm
  · have hy : y∉Set.Ico a b := fun h => hx (hr.mpr h)
    simp [exponentCode,hx,hy]

private def cubeForm {r : ℕ} (i : Fin r) : (Fin r → ℝ) →L[ℝ] ℝ :=
  (∑ j : Fin r, if j.val < i.val then ContinuousLinearMap.proj j else 0) +
    (3:ℝ) • ContinuousLinearMap.proj i

private theorem cubeForm_apply {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    cubeForm i x = (∑ j : Fin r, if j.val < i.val then x j else 0)+3*x i := by
  simp [cubeForm, sum_apply, apply_ite]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

private theorem cubeForm_ne_zero {r : ℕ} (i : Fin r) : cubeForm i ≠ 0 := by
  intro h
  have h' := congrArg (fun f : (Fin r → ℝ) →L[ℝ] ℝ => f (fun _ => 1)) h
  rw [cubeForm_apply] at h'
  have hn : 0 ≤ ∑ j : Fin r, (if j.val < i.val then (1:ℝ) else 0) :=
    Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  change (∑ j : Fin r, if j.val < i.val then (1:ℝ) else 0)+3*1=0 at h'
  linarith

private theorem prefix_sum {r : ℕ} (x : Fin r → ℝ) (k : ℕ) (hk : k ≤ r) :
    (∑ j : Fin r, if j.val < k then x j else 0)=((List.ofFn x).take k).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k < r := by omega
      have hj : k < (List.ofFn x).length := by simpa using hk'
      rw [List.sum_take_succ _ _ hj, ← ih (by omega)]
      have he (j : Fin r) :
          (if j.val < k+1 then x j else 0) =
          (if j.val < k then x j else 0)+(if j=⟨k,hk'⟩ then x j else 0) := by
        by_cases h : j.val = k
        · have hfin : j=⟨k,hk'⟩ := Fin.ext h
          simp [hfin]
        · have hfin : j≠⟨k,hk'⟩ := fun hf => h (congrArg Fin.val hf)
          by_cases hjk : j.val < k
          · simp [hjk,show j.val < k+1 by omega,hfin]
          · simp [hjk,show ¬j.val < k+1 by omega,hfin]
      simp_rw [he]
      rw [Finset.sum_add_distrib]
      simp

private theorem cubeForm_prefix {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    cubeForm i x = ((List.ofFn x).take i.val).sum+3*x i := by
  rw [cubeForm_apply,prefix_sum x i.val i.isLt.le]

private theorem cubeForm_close {r : ℕ} (i : Fin r) (x y : Fin r → ℝ)
    (tau : ℝ) (ht : 0 ≤ tau) (hxy : ∀ j, |x j-y j| ≤ tau) :
    |cubeForm i x-cubeForm i y| ≤ ((r:ℝ)+3)*tau := by
  rw [cubeForm_apply,cubeForm_apply]
  have hsub : (∑ j : Fin r, if j.val < i.val then x j else 0) -
      (∑ j : Fin r, if j.val < i.val then y j else 0) =
      ∑ j : Fin r, if j.val < i.val then x j-y j else 0 := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hS : |∑ j : Fin r, if j.val < i.val then x j-y j else 0|≤(r:ℝ)*tau := by
    calc
      _ ≤ ∑ j : Fin r, |if j.val < i.val then x j-y j else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin r, tau := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · exact hxy j
        · simpa only [abs_zero] using ht
      _ = _ := by simp
  have he : (∑ j : Fin r, if j.val < i.val then x j else 0)+3*x i -
      ((∑ j : Fin r, if j.val < i.val then y j else 0)+3*y i) =
      (∑ j : Fin r, if j.val < i.val then x j-y j else 0)+3*(x i-y i) := by
    rw [←hsub]
    ring
  rw [he]
  calc
    _ ≤ |∑ j : Fin r, if j.val < i.val then x j-y j else 0|+|3*(x i-y i)| := abs_add_le _ _
    _ ≤ (r:ℝ)*tau+3*tau := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
      exact add_le_add hS (mul_le_mul_of_nonneg_left (hxy i) (by norm_num))
    _ = _ := by ring

private theorem prefixChoice_stable {r m : ℕ} (P : CapPlan 5 m)
    (a b : ℝ) (x y : Fin r → ℝ) (k : ℕ) (hk : k ≤ r)
    (hcode : ∀ j, exponentCode a b m (x j)=exponentCode a b m (y j)) :
    planChoice P a b ((List.ofFn x).take k) =
      planChoice P a b ((List.ofFn y).take k) := by
  have hlenX : ((List.ofFn x).take k).length=k := by simp [Nat.min_eq_left hk]
  have hlenY : ((List.ofFn y).take k).length=k := by simp [Nat.min_eq_left hk]
  unfold planChoice
  simp only [hlenX,hlenY]
  split_ifs
  · unfold incomingChoice
    congr 1
    unfold incomingCode
    rw [show (marked ((List.ofFn x).take k)).take k=marked ((List.ofFn x).take k) by
          apply List.take_of_length_le
          simp [marked, Nat.min_eq_left hk],
        show (marked ((List.ofFn y).take k)).take k=marked ((List.ofFn y).take k) by
          apply List.take_of_length_le
          simp [marked, Nat.min_eq_left hk]]
    funext j
    unfold physicalCode
    by_cases hj : j.val < k
    · have hjx : j.val < (marked ((List.ofFn x).take k)).length := by rw [marked,List.length_map,hlenX]; exact hj
      have hjy : j.val < (marked ((List.ofFn y).take k)).length := by rw [marked,List.length_map,hlenY]; exact hj
      rw [List.getD_eq_getElem _ _ hjx,List.getD_eq_getElem _ _ hjy]
      simp only [marked,List.getElem_map,List.getElem_take,List.getElem_ofFn]
      exact congrArg (fun c => (c,false)) (hcode ⟨j.val, hj.trans_le hk⟩)
    · have hjx : (marked ((List.ofFn x).take k)).length ≤ j.val := by rw [marked,List.length_map,hlenX]; exact Nat.le_of_not_gt hj
      have hjy : (marked ((List.ofFn y).take k)).length ≤ j.val := by rw [marked,List.length_map,hlenY]; exact Nat.le_of_not_gt hj
      rw [List.getD_eq_default _ _ hjx,List.getD_eq_default _ _ hjy]
  · rfl

/-- If the source point avoids every coarse wall and every actual possible
frozen cube wall, every chronological test (including inherited caps)
has exactly the same outcome at the fine-cell witness. -/
private theorem trace_stable_after_prefix {r m : ℕ} (P : CapPlan 5 m)
    (a b seed tau : ℝ) (hab : a < b) (ht : 0 < tau) (x y : Fin r → ℝ)
    (start : ℕ) (hstart : start ≤ r)
    (hxy : ∀ i, |x i-y i| ≤ tau)
    (hfirstX : start = 0 → ∀ i, 2*x i < seed)
    (hfirstY : start = 0 → ∀ i, 2*y i < seed)
    (hgrid : ∀ i j, j ≤ m + 1 → tau < |x i-logPrimeMeshPoint a b m j|)
    (hcube : ∀ i (c : CapIndex m), ((r:ℝ)+3)*tau < |cubeForm i x-capValue P seed c|) :
    let initial (z : Fin r → ℝ) : Trace := ⟨(List.ofFn z).take start, seed, [], true⟩
    (run P a b (initial x) ((List.ofFn x).drop start)).accepted =
      (run P a b (initial y) ((List.ofFn y).drop start)).accepted := by
  let initial (z : Fin r → ℝ) : Trace := ⟨(List.ofFn z).take start, seed, [], true⟩
  let prefixTrace (z : Fin r → ℝ) (k : ℕ) :=
    run P a b (initial z) (((List.ofFn z).take k).drop start)
  have hword (z : Fin r → ℝ) (k : ℕ) (hk : start ≤ k) :
      (prefixTrace z k).word = (List.ofFn z).take k := by
    simp only [prefixTrace, run_word]
    change (List.ofFn z).take start ++ ((List.ofFn z).take k).drop start = _
    have htake : (List.ofFn z).take start = ((List.ofFn z).take k).take start := by
      rw [List.take_take, Nat.min_eq_left hk]
    rw [htake, List.take_append_drop]
  have hstep (z : Fin r → ℝ) {k : ℕ} (hk : start ≤ k) (hkr : k < r) :
      prefixTrace z (k + 1) = step P a b (prefixTrace z k) (z ⟨k,hkr⟩) := by
    have hi : k < (List.ofFn z).length := by simpa using hkr
    have hlen : start ≤ ((List.ofFn z).take k).length := by simpa [Nat.min_eq_left hkr.le] using hk
    unfold prefixTrace
    rw [List.take_succ_eq_append_getElem hi, List.drop_append_of_le_length hlen,
      run_append]
    simp only [List.getElem_ofFn]
    rfl
  have hcode : ∀ i, exponentCode a b m (x i)=exponentCode a b m (y i) :=
    fun i => coarseCode_stable m hab (hxy i) (hgrid i)
  have hprefix : ∀ k : ℕ, start ≤ k → k ≤ r →
      let X := prefixTrace x k
      let Y := prefixTrace y k
      X.cap=Y.cap ∧ (∃ c : CapIndex m, X.cap=capValue P seed c) ∧
        X.accepted=Y.accepted := by
    intro k hsk
    induction k, hsk using Nat.le_induction with
    | base =>
        intro _
        simp only [prefixTrace, List.drop_take_self, run, List.foldl_nil, initial]
        exact ⟨trivial,⟨none,rfl⟩,trivial⟩
    | succ k hsk ih =>
        intro hk
        have hkr : k < r := by omega
        let i : Fin r := ⟨k,hkr⟩
        let X := prefixTrace x k
        let Y := prefixTrace y k
        obtain ⟨hc,hmem,ha⟩ := ih (by omega)
        change X.cap=Y.cap at hc
        change ∃ c : CapIndex m, X.cap=capValue P seed c at hmem
        change X.accepted=Y.accepted at ha
        have hX : X.word=(List.ofFn x).take k := hword x k hsk
        have hY : Y.word=(List.ofFn y).take k := hword y k hsk
        have hlenX : X.word.length=k := by rw [hX]; simp [Nat.min_eq_left hkr.le]
        have hlenY : Y.word.length=k := by rw [hY]; simp [Nat.min_eq_left hkr.le]
        have htakeX : (List.ofFn x).take (k+1)= (List.ofFn x).take k++[x i] := by
          rw [List.take_succ_eq_append_getElem (by simpa using hkr)]
          simp [i]
        have htakeY : (List.ofFn y).take (k+1)= (List.ofFn y).take k++[y i] := by
          rw [List.take_succ_eq_append_getElem (by simpa using hkr)]
          simp [i]
        have hchoice : planChoice P a b (X.word++[x i])=planChoice P a b (Y.word++[y i]) := by
          rw [hX,hY,←htakeX,←htakeY]
          exact prefixChoice_stable P a b x y (k+1) hk hcode
        have htest : admission X (x i) ↔ admission Y (y i) := by
          unfold admission
          rw [hlenX,hlenY]
          by_cases hz : k=0
          · have hcx : X.cap=seed := by simp [X,prefixTrace,hz,run,initial]
            have hcy : Y.cap=seed := by simp [Y,prefixTrace,hz,run,initial]
            simp only [if_pos hz,hcx,hcy]
            have hzero : start = 0 := by omega
            exact iff_of_true (hfirstX hzero i) (hfirstY hzero i)
          · simp only [if_neg hz]
            by_cases he : (k+1)%2=0
            · simp only [if_pos he]
              rw [hX,hY,←cubeForm_prefix i x,←cubeForm_prefix i y,←hc]
              obtain ⟨c,hcval⟩ := hmem
              rw [hcval]
              exact (side_stable _ _ _ _
                (cubeForm_close i x y tau ht.le hxy) (hcube i c)).1
            · simp [he]
        change (prefixTrace x (k+1)).cap =
            (prefixTrace y (k+1)).cap ∧
          (∃ c : CapIndex m, (prefixTrace x (k+1)).cap=capValue P seed c) ∧
          (prefixTrace x (k+1)).accepted =
            (prefixTrace y (k+1)).accepted
        rw [hstep x hsk hkr, hstep y hsk hkr]
        change (step P a b X (x i)).cap=(step P a b Y (y i)).cap ∧
          (∃ c : CapIndex m,(step P a b X (x i)).cap=capValue P seed c) ∧
          (step P a b X (x i)).accepted=(step P a b Y (y i)).accepted
        refine ⟨?_,step_cap_in_range P a b seed X (x i) hmem,?_⟩
        · change (planChoice P a b (X.word++[x i])).freeze X.cap=
            (planChoice P a b (Y.word++[y i])).freeze Y.cap
          rw [hchoice,hc]
        · simp only [step,ha,htest]
  have hx : (List.ofFn x).take r=List.ofFn x := List.take_of_length_le (by simp)
  have hy : (List.ofFn y).take r=List.ofFn y := List.take_of_length_le (by simp)
  simpa only [prefixTrace,hx,hy] using (hprefix r hstart le_rfl).2.2

private theorem trace_stable {r m : ℕ} (P : CapPlan 5 m)
    (a b seed tau : ℝ) (hab : a < b) (ht : 0 < tau) (x y : Fin r → ℝ)
    (hxy : ∀ i, |x i-y i| ≤ tau)
    (hfirstX : ∀ i, 2*x i < seed) (hfirstY : ∀ i, 2*y i < seed)
    (hgrid : ∀ i j, j ≤ m + 1 → tau < |x i-logPrimeMeshPoint a b m j|)
    (hcube : ∀ i (c : CapIndex m), ((r:ℝ)+3)*tau < |cubeForm i x-capValue P seed c|) :
    (run P a b (root seed) (List.ofFn x)).accepted =
      (run P a b (root seed) (List.ofFn y)).accepted := by
  simpa only [root, List.take_zero, List.drop_zero] using
    trace_stable_after_prefix P a b seed tau hab ht x y 0 (Nat.zero_le r) hxy
      (fun _ => hfirstX) (fun _ => hfirstY) hgrid hcube

/-- The actual ALL/ANY difference can only arise in a mixed fibre.
The witness is another divisor of the SAME rough prime product. -/
theorem rounding_difference_has_mixed_witness
    (policy : List ℕ → Bool) (N cap : ℕ) (w z tau : ℝ) {d : ℕ}
    (hd : d ∈ «universe» N cap w z)
    (h : coefficient policy N cap w z tau d ≠ raw policy N cap w z d) :
    ∃ e ∈ «universe» N cap w z, label N tau d=label N tau e ∧
      ¬(d∈rawSupport policy N cap w z ↔ e∈rawSupport policy N cap w z) := by
  by_contra hn
  have hc : ∀ e ∈ cell N cap w z tau d,
      (e∈rawSupport policy N cap w z ↔ d∈rawSupport policy N cap w z) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    by_contra hbad
    exact hn ⟨e,he'.1,he'.2.symm,fun hh => hbad hh.symm⟩
  apply h
  by_cases hr : d∈rawSupport policy N cap w z
  · have hi : inner policy N cap w z tau d := fun e he => (hc e he).2 hr
    have ho : outer policy N cap w z tau d :=
      ⟨d,Finset.mem_inter.mpr ⟨self_mem_cell N cap w z tau hd,hr⟩⟩
    simp [raw_value,coefficient,hd,hr,hi,ho]
  · have hi : ¬inner policy N cap w z tau d :=
      fun hi => hr (hi (self_mem_cell N cap w z tau hd))
    have ho : ¬outer policy N cap w z tau d := by
      rintro ⟨e,he⟩
      obtain ⟨hec,her⟩ := Finset.mem_inter.mp he
      exact hr ((hc e hec).1 her)
    simp [raw_value,coefficient,hd,hr,hi,ho]

private theorem abs_rounding_difference_le_one
    (policy : List ℕ → Bool) (N cap : ℕ) (w z tau : ℝ) (d : ℕ) :
    |coefficient policy N cap w z tau d-raw policy N cap w z d|≤1 := by
  rw [raw_value]
  unfold coefficient
  split_ifs <;> simp only [abs_neg,sub_zero,zero_sub,sub_self,abs_zero]
  all_goals first | exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d)) | norm_num

private def divisorTuple (r d : ℕ) : Fin r → ℕ :=
  fun i => d.primeFactorsList.reverse.getD i.val 0

private def divisorRank (d : ℕ) : ℕ := d.primeFactorsList.reverse.length

private theorem divisorTuple_word {r d : ℕ} (h : divisorRank d=r) :
    List.ofFn (divisorTuple r d)=d.primeFactorsList.reverse := by
  apply List.ext_getElem
  · simpa [divisorRank] using h.symm
  · intro i h1 h2
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2

private theorem divisorTuple_product {r d : ℕ} (h : divisorRank d=r) (hd : d≠0) :
    (∏ i, divisorTuple r d i)=d := by
  rw [←List.prod_ofFn,divisorTuple_word h,List.prod_reverse,Nat.prod_primeFactorsList hd]

private theorem divisorTuple_injective {r N cap d : ℕ} (w z : ℝ)
    (hd : d∈«universe» N cap w z) (hr : divisorRank d=r) :
    Function.Injective (divisorTuple r d) := by
  obtain ⟨hsub,_⟩ := canonical_subword_of_universe N cap w z hd
  have hnd := (roughPrimeUniverse_nodup N cap w z).sublist hsub
  intro i j hij
  apply Fin.ext
  have hi : i.val < d.primeFactorsList.reverse.length := by simpa [←hr,divisorRank] using i.isLt
  have hj : j.val < d.primeFactorsList.reverse.length := by simpa [←hr,divisorRank] using j.isLt
  unfold divisorTuple at hij
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at hij
  exact hnd.getElem_inj_iff.mp hij

private theorem divisorTuple_mem_carrier {r N cap d : ℕ} (w z : ℝ)
    (hd : d∈«universe» N cap w z) (hr : divisorRank d=r) (i : Fin r) :
    divisorTuple r d i∈roughPrimeUniverse N cap w z := by
  obtain ⟨hs,_⟩ := canonical_subword_of_universe N cap w z hd
  have hi : i.val < d.primeFactorsList.reverse.length := by simpa [←hr,divisorRank] using i.isLt
  apply hs.subset
  unfold divisorTuple
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem label_rank_eq {N d e : ℕ} {tau : ℝ}
    (h : label N tau d=label N tau e) : divisorRank d=divisorRank e := by
  simpa only [label,divisorRank,List.length_map] using congrArg List.length h

private theorem same_label_close {r N d e : ℕ} {tau : ℝ}
    (ht : 0 < tau) (hd : divisorRank d=r) (he : divisorRank e=r)
    (hl : label N tau d=label N tau e) (i : Fin r) :
    |coordinate N (divisorTuple r d i)-coordinate N (divisorTuple r e i)|≤tau := by
  unfold label at hl
  rw [←divisorTuple_word hd,←divisorTuple_word he,List.map_ofFn,List.map_ofFn,List.ofFn_inj] at hl
  have h := congrFun hl i
  have hx := primeLabel_halfopen N ht (divisorTuple r d i)
  have hy := primeLabel_halfopen N ht (divisorTuple r e i)
  change primeLabel N tau (divisorTuple r d i)=primeLabel N tau (divisorTuple r e i) at h
  rw [h] at hx
  unfold coordinate
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

private abbrev WallIndex (r m : ℕ) := Fin r × (Fin (m+2) ⊕ CapIndex m)

private def wallLinear {r m : ℕ} (j : WallIndex r m) : (Fin r → ℝ) →L[ℝ] ℝ :=
  match j.2 with
  | .inl _ => ContinuousLinearMap.proj j.1
  | .inr _ => cubeForm j.1

private def wallHeight {r m : ℕ} (P : CapPlan 5 m) (a b seed : ℝ)
    (j : WallIndex r m) : ℝ :=
  match j.2 with
  | .inl k => logPrimeMeshPoint a b m k.val
  | .inr c => capValue P seed c

private theorem wallLinear_ne_zero {r m : ℕ} (j : WallIndex r m) :
    wallLinear j ≠ 0 := by
  rcases j with ⟨i,k|c⟩
  · intro h
    have h' := congrArg (fun F : (Fin r → ℝ) →L[ℝ] ℝ => F (fun _=>1)) h
    change (1:ℝ)=0 at h'
    norm_num at h'
  · exact cubeForm_ne_zero i

private def wallEnum (r m : ℕ) := Fintype.equivFin (WallIndex r m)

private def forms (r m : ℕ) : Fin (Fintype.card (WallIndex r m)) → (Fin r → ℝ) →L[ℝ] ℝ :=
  fun j => wallLinear ((wallEnum r m).symm j)

private def heights {r m : ℕ} (P : CapPlan 5 m) (a b seed : ℝ) :
    Fin (Fintype.card (WallIndex r m)) → ℝ :=
  fun j => wallHeight P a b seed ((wallEnum r m).symm j)

private theorem away_of_not_wall {r m : ℕ} (P : CapPlan 5 m) (a b seed delta : ℝ)
    (x : Fin r → ℝ) (h : x∉primeAffineWallStrip (forms r m) (heights P a b seed) delta) :
    ∀ j : WallIndex r m, delta < |wallLinear j x-wallHeight P a b seed j| := by
  intro j
  by_contra hn
  apply h
  refine ⟨wallEnum r m j,?_⟩
  simpa only [forms,heights,Equiv.symm_apply_apply] using le_of_not_gt hn

private theorem rounding_difference_in_wall {r m N cap d : ℕ}
    (P : CapPlan 5 m) (a b seed alpha w tau delta : ℝ) (hab : a < b)
    (hN : 1 < (N:ℝ)) (ht : 0 < tau) (hwidth : ((r:ℝ)+3)*tau≤delta)
    (hm : 2*w < seed) (hd : d∈«universe» N cap ((N:ℝ)^alpha) ((N:ℝ)^w))
    (hr : divisorRank d=r)
    (hbad : coefficient (retainEven P a b seed N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau d ≠
        raw (retainEven P a b seed N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) d) :
    actualPrimeTupleLog N (divisorTuple r d)∈
      primeAffineWallStrip (forms r m) (heights P a b seed) delta := by
  obtain ⟨e,he,hl,hopp⟩ := rounding_difference_has_mixed_witness _ N cap _ _ tau hd hbad
  have hre : divisorRank e=r := (label_rank_eq hl).symm.trans hr
  let x : Fin r→ℝ := actualPrimeTupleLog N (divisorTuple r d)
  let y : Fin r→ℝ := actualPrimeTupleLog N (divisorTuple r e)
  have hclose : ∀ i, |x i-y i|≤tau := fun i => same_label_close ht hr hre hl i
  have hfx : ∀ i, 2*x i < seed := fun i =>
    P2LowerIntegerRetainedSupport.actual_prime_initial_square hN _ w seed hm
      (divisorTuple_mem_carrier _ _ hd hr i)
  have hfy : ∀ i, 2*y i < seed := fun i =>
    P2LowerIntegerRetainedSupport.actual_prime_initial_square hN _ w seed hm
      (divisorTuple_mem_carrier _ _ he hre i)
  by_contra hwall
  have ha := away_of_not_wall P a b seed delta x hwall
  have htauD : tau≤delta := by
    have hr0 : 0≤(r:ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hr0 ht.le]
  have hgrid : ∀ i j, j ≤ m + 1 → tau < |x i-logPrimeMeshPoint a b m j| := by
    intro i j hj
    have h := ha (i,.inl ⟨j,by omega⟩)
    exact htauD.trans_lt h
  have hcube : ∀ i (c : CapIndex m), ((r:ℝ)+3)*tau < |cubeForm i x-capValue P seed c| :=
    fun i c => hwidth.trans_lt (ha (i,.inr c))
  have htrace := trace_stable P a b seed tau hab ht x y hclose hfx hfy hgrid hcube
  have hdx : List.ofFn x=physicalWord N d.primeFactorsList := by
    change List.ofFn ((coordinate N) ∘ divisorTuple r d)=_
    rw [←List.map_ofFn,divisorTuple_word hr]
    rfl
  have hey : List.ofFn y=physicalWord N e.primeFactorsList := by
    change List.ofFn ((coordinate N) ∘ divisorTuple r e)=_
    rw [←List.map_ofFn,divisorTuple_word hre]
    rfl
  rw [hdx,hey] at htrace
  change retainEven P a b seed N d.primeFactorsList =
    retainEven P a b seed N e.primeFactorsList at htrace
  apply hopp
  rw [raw_support_iff_canonical_trace P a b seed hN cap _ w hm d,
    raw_support_iff_canonical_trace P a b seed hN cap _ w hm e]
  simp only [hd,he,true_and,htrace]

private theorem retained_rank_bound
    (S : CompactStart) {m N cap d : ℕ} (table : BranchTable m) (buffer alpha w : ℝ)
    (hN : 1 < (N:ℝ)) (ha : 0 < alpha)
    (hm : 2*w < baselineCap buffer) (hb : baselineCap buffer≤topCap)
    (hd : d∈rawSupport (retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (baselineCap buffer) N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w)) :
    divisorRank d≤⌈topCap/alpha⌉₊ := by
  have hU := rawSupport_subset_universe _ N cap _ _ hd
  have hraw := compact_raw_modulus_le_topCap S table buffer hN cap _ w hm hb hd
  let r := divisorRank d
  have hl (i : Fin r) : alpha≤coordinate N (divisorTuple r d i) := by
    have hi := divisorTuple_mem_carrier _ _ hU (r:=r) rfl i
    apply (Real.rpow_le_rpow_left_iff hN).mp
    rw [coordinate_power hN (mem_roughPrimeUniverse_prime hi).pos]
    exact mem_roughPrimeUniverse_lower hi
  have hsum : (r:ℝ)*alpha≤∑ i : Fin r, coordinate N (divisorTuple r d i) := by
    simpa using (Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin r))) => hl i) :
      (∑ _i : Fin r, alpha)≤∑ i : Fin r, coordinate N (divisorTuple r d i))
  have hpow := physicalWord_power hN d.primeFactorsList (fun p hp =>
    (mem_roughPrimeUniverse_prime ((canonical_subword_of_universe N cap _ _ hU).1.subset
      (List.mem_reverse.mpr hp))).pos)
  rw [Nat.prod_primeFactorsList (universe_squarefree N cap _ _ hU).ne_zero] at hpow
  have hsum' : (physicalWord N d.primeFactorsList).sum =
      ∑ i : Fin r, coordinate N (divisorTuple r d i) := by
    unfold physicalWord
    rw [←divisorTuple_word (r:=r) (d:=d) rfl,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [hsum'] at hpow
  have hbound : (∑ i : Fin r, coordinate N (divisorTuple r d i))≤topCap :=
    (Real.rpow_le_rpow_left_iff hN).mp (hpow.trans_le hraw)
  have hR : (r:ℝ)≤topCap/alpha := (le_div_iff₀ ha).mpr (hsum.trans hbound)
  exact_mod_cast hR.trans (Nat.le_ceil _)

private theorem bad_rank_bound
    (S : CompactStart) {m N cap d : ℕ} (table : BranchTable m) (buffer alpha w tau : ℝ)
    (hN : 1 < (N:ℝ)) (ha : 0 < alpha)
    (hm : 2*w < baselineCap buffer) (hb : baselineCap buffer≤topCap)
    (hd : d∈«universe» N cap ((N:ℝ)^alpha) ((N:ℝ)^w))
    (hbad : coefficient (retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (baselineCap buffer) N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau d ≠
      raw (retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (baselineCap buffer) N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) d) :
    divisorRank d≤⌈topCap/alpha⌉₊ := by
  let policy := retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (baselineCap buffer) N
  by_cases hr : d∈rawSupport policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w)
  · exact retained_rank_bound S table buffer alpha w hN ha hm hb hr
  · obtain ⟨e,_he,hl,hopp⟩ := rounding_difference_has_mixed_witness policy N cap _ _ tau hd hbad
    have her : e∈rawSupport policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) := by
      by_contra he
      exact hopp (iff_of_false hr he)
    rw [label_rank_eq hl]
    exact retained_rank_bound S table buffer alpha w hN ha hm hb her

private def badDivisors (policy : List ℕ → Bool) (N cap : ℕ) (w z tau : ℝ) : Finset ℕ :=
  («universe» N cap w z).filter (fun d => coefficient policy N cap w z tau d ≠ raw policy N cap w z d)

private theorem roundingLoss_le_bad_mass (policy : List ℕ → Bool) (N cap : ℕ) (w z tau : ℝ) :
    roundingLoss policy N cap w z tau ≤
      ∑ d ∈ badDivisors policy N cap w z tau, 1/(Nat.totient d:ℝ) := by
  unfold roundingLoss reciprocalTotientDensity badDivisors
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d _
  split_ifs with h
  · exact div_le_div_of_nonneg_right (abs_rounding_difference_le_one policy N cap w z tau d)
      (Nat.cast_nonneg _)
  · have he := not_ne_iff.mp h
    dsimp only
    rw [he,sub_self,abs_zero,zero_div]

private theorem rank_bad_mass_le_wall {r m N cap : ℕ}
    (P : CapPlan 5 m) (a b seed alpha w tau delta : ℝ) (hab : a < b)
    (hN : 1 < (N:ℝ)) (ht : 0 < tau) (hwidth : ((r:ℝ)+3)*tau≤delta)
    (hm : 2*w < seed) :
    (∑ d ∈ (badDivisors (retainEven P a b seed N) N cap
        ((N:ℝ)^alpha) ((N:ℝ)^w) tau).filter (fun d => divisorRank d=r),
        1/(Nat.totient d:ℝ)) ≤
      actualPrimeAffineWallStripMass N (fun _ : Fin r => alpha) (fun _ : Fin r => w)
        (forms r m) (heights P a b seed) delta := by
  let U := (badDivisors (retainEven P a b seed N) N cap
    ((N:ℝ)^alpha) ((N:ℝ)^w) tau).filter (fun d=>divisorRank d=r)
  let T := (actualPrimeBoxTuples N (fun _ : Fin r => alpha) (fun _ : Fin r => w)).filter
    (fun p => actualPrimeTupleLog N p∈primeAffineWallStrip (forms r m) (heights P a b seed) delta)
  have hdata (d : ℕ) (hd : d∈U) :
      d∈«universe» N cap ((N:ℝ)^alpha) ((N:ℝ)^w) ∧ divisorRank d=r ∧
        coefficient (retainEven P a b seed N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau d ≠
          raw (retainEven P a b seed N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) d := by
    obtain ⟨hbad,hr⟩ := Finset.mem_filter.mp hd
    obtain ⟨hU,hb⟩ := Finset.mem_filter.mp hbad
    exact ⟨hU,hr,hb⟩
  have hT (d : ℕ) (hd : d∈U) : divisorTuple r d∈T := by
    obtain ⟨hU,hr,hbad⟩ := hdata d hd
    apply Finset.mem_filter.mpr
    refine ⟨mem_actualPrimeBoxTuples_iff.mpr (fun i => ?_),?_⟩
    · exact (mem_roughPrimeUniverse.mp (divisorTuple_mem_carrier _ _ hU hr i)).2
    · exact rounding_difference_in_wall P a b seed alpha w tau delta hab hN ht hwidth hm hU hr hbad
  have hprod (d : ℕ) (hd : d∈U) : (∏ i, divisorTuple r d i)=d :=
    divisorTuple_product (hdata d hd).2.1
      (universe_squarefree N cap _ _ (hdata d hd).1).ne_zero
  have hinj : Set.InjOn (divisorTuple r) ↑U := by
    intro d hd e he hh
    rw [←hprod d hd,←hprod e he,hh]
  have hsub : U.image (divisorTuple r) ⊆ T := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    exact hT d hd
  change (∑ d ∈ U, 1/(Nat.totient d:ℝ)) ≤
    ∑ p ∈ T, ∏ i, 1/((p i:ℝ)-1)
  calc
    _ = ∑ d ∈ U, ∏ i, 1/((divisorTuple r d i:ℝ)-1) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [←actualPrimeBoxTuple_reciprocalTotient (Finset.mem_filter.mp (hT d hd)).1
        (divisorTuple_injective _ _ (hdata d hd).1 (hdata d hd).2.1),hprod d hd]
    _ = ∑ p ∈ U.image (divisorTuple r), ∏ i, 1/((p i:ℝ)-1) := (Finset.sum_image (f:=fun p : Fin r → ℕ => ∏ i, 1/((p i:ℝ)-1)) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1)

/-- Actual finite-cell rounding loss for a FIXED compact original-start
policy, uniformly in the target, enumeration cap and every sufficiently
fine fixed mesh. The proof is a finite sum of the actual prime-wall
strip masses, not an assumed continuity of an arithmetic counting
measure. All parameters of the coarse policy precede the fine mesh. -/
theorem exists_compact_roundingLoss_lt
    (S : CompactStart) {m : ℕ} (table : BranchTable m) (buffer alpha w eta : ℝ)
    (ha : 0 < alpha) (haw : alpha < w) (heta : 0 < eta)
    (hm : 2*w < baselineCap buffer) (hb : baselineCap buffer≤topCap) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2≤N0 ∧
      ∀ N : ℕ, N0≤N → ∀ cap : ℕ, ∀ tau : ℝ, 0 < tau → tau≤tau0 →
        roundingLoss (retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
          (startCutoff S.start:ℝ) (baselineCap buffer) N) N cap
          ((N:ℝ)^alpha) ((N:ℝ)^w) tau < eta := by
  let P := compactPlan S table buffer
  let a := (S.epsilon:ℝ)
  let b := (startCutoff S.start:ℝ)
  let seed := baselineCap buffer
  let M := ⌈topCap/alpha⌉₊
  have hab : a < b := by
    change (S.epsilon:ℝ) < (startCutoff S.start:ℝ)
    exact_mod_cast S.epsilon_lt_start
  have heta' : 0 < eta/(M+1:ℝ) := by positivity
  have hstrip (r : Fin (M+1)) :
      ∃ delta : ℝ, 0 < delta ∧ ∃ N0 : ℕ, 2≤N0 ∧ ∀ N : ℕ, N0≤N →
        actualPrimeAffineWallStripMass N (fun _ : Fin r.val => alpha) (fun _ : Fin r.val => w)
          (forms r.val m) (heights P a b seed) delta < eta/(M+1:ℝ) :=
    exists_actualPrimeAffineWallStrip_mass_lt ha haw (forms r.val m)
      (heights P a b seed) (fun j => wallLinear_ne_zero ((wallEnum r.val m).symm j)) _ heta'
  choose delta hdelta Nlarge hNlarge hbound using hstrip
  let deltas := (Finset.univ : Finset (Fin (M+1))).image delta
  have hnon : deltas.Nonempty := ⟨delta 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  let dmin := deltas.min' hnon
  have hdmin : 0 < dmin := by
    obtain ⟨r,_hr,he⟩ := Finset.mem_image.mp (Finset.min'_mem deltas hnon)
    change 0 < deltas.min' hnon
    rw [←he]
    exact hdelta r
  have hdmin_le (r : Fin (M+1)) : dmin≤delta r :=
    Finset.min'_le deltas _ (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)
  obtain ⟨Nstar,hstar⟩ := Finite.exists_le Nlarge
  refine ⟨dmin/(M+3:ℝ),by positivity,max 2 Nstar,le_max_left _ _,?_⟩
  intro N hN cap tau ht htMax
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNstar : Nstar≤N := (le_max_right _ _).trans hN
  let U := badDivisors (retainEven P a b seed N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau
  have hrank (d : ℕ) (hd : d∈U) : divisorRank d∈Finset.range (M+1) := by
    obtain ⟨hU,hbad⟩ := Finset.mem_filter.mp hd
    have hh := bad_rank_bound S table buffer alpha w tau hNr ha hm hb hU hbad
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hh)
  have hwidth0 : (M+3:ℝ)*tau≤dmin := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < M+3)).mp htMax
    linarith only [hh]
  have hs (r : ℕ) (hr : r∈Finset.range (M+1)) :
      (∑ d ∈ U.filter (fun d=>divisorRank d=r),1/(Nat.totient d:ℝ)) < eta/(M+1:ℝ) := by
    let i : Fin (M+1) := ⟨r,Finset.mem_range.mp hr⟩
    have hrM : r≤M := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hw : ((r:ℝ)+3)*tau≤delta i := by
      have hh : (r:ℝ)≤M := by exact_mod_cast hrM
      exact ((mul_le_mul_of_nonneg_right (by linarith only [hh] : (r:ℝ)+3≤M+3) ht.le).trans
        hwidth0).trans (hdmin_le i)
    exact (rank_bad_mass_le_wall (r:=r) P a b seed alpha w tau (delta i) hab hNr ht hw hm).trans_lt
      (hbound i N ((hstar i).trans hNstar))
  have hsum := Finset.sum_fiberwise_of_maps_to hrank (fun d=>1/(Nat.totient d:ℝ))
  calc
    roundingLoss (retainEven P a b seed N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau
      ≤ ∑ d ∈ U,1/(Nat.totient d:ℝ) := roundingLoss_le_bad_mass _ N cap _ _ tau
    _ = ∑ r ∈ Finset.range (M+1),∑ d ∈ U.filter (fun d=>divisorRank d=r),
        1/(Nat.totient d:ℝ) := hsum.symm
    _ < ∑ _r ∈ Finset.range (M+1), eta/(M+1:ℝ) := by
      apply Finset.sum_lt_sum
      · intro r hr
        exact (hs r hr).le
      · exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos M),hs 0 (Finset.mem_range.mpr (Nat.succ_pos M))⟩
    _ = eta := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp

/-- Pay the entire actual fixed-policy rounding loss at the original
singular-series density scale. The compact policy and positive presieve
are fixed before the fine mesh; the threshold is uniform in covering caps. -/
theorem exists_compact_roundingLoss_paid
    (S : CompactStart) {m : ℕ} (table : BranchTable m) (buffer alpha w delta : ℝ)
    (ha : 0 < alpha) (haw : alpha < w) (hd : 0 < delta)
    (hm : 2*w < baselineCap buffer) (hb : baselineCap buffer≤topCap) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2≤N0 ∧
      ∀ N : ℕ, N0≤N → Even N → ∀ cap : ℕ, (N:ℝ)^alpha≤(cap:ℝ) →
        ∀ tau : ℝ, 0 < tau → tau≤tau0 →
          actualSmallEulerProduct N cap ((N:ℝ)^alpha) *
            roundingLoss (retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
              (startCutoff S.start:ℝ) (baselineCap buffer) N) N cap
              ((N:ℝ)^alpha) ((N:ℝ)^w) tau ≤ delta*singularSeries N/Real.log (N:ℝ) := by
  obtain ⟨B,hB,hEuler⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  obtain ⟨tau0,htau0,N0,hN0,hround⟩ :=
    exists_compact_roundingLoss_lt S table buffer alpha w (delta*alpha/B)
      ha haw (by positivity) hm hb
  have hp : Filter.Tendsto (fun N : ℕ => (N:ℝ)^alpha) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nlarge,hNlarge⟩ := Filter.eventually_atTop.mp
    (hp.eventually (Filter.eventually_ge_atTop (4:ℝ)))
  refine ⟨tau0,htau0,max N0 Nlarge,hN0.trans (le_max_left _ _),?_⟩
  intro N hN hEven cap hcap tau ht htMax
  have hN2 := hN0.trans ((le_max_left _ _).trans hN)
  have hNpos : 0 < N := by omega
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNposR : 0 < (N:ℝ) := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  have hw := hNlarge N ((le_max_right _ _).trans hN)
  have hV := hEuler N cap hNpos hEven ((N:ℝ)^alpha) hw hcap
  rw [Real.log_rpow hNposR] at hV
  have hV0 := (actualSmallEulerProduct_pos N cap ((N:ℝ)^alpha) hEven).le
  have hR := hround N ((le_max_left _ _).trans hN) cap tau ht htMax
  calc
    _ ≤ actualSmallEulerProduct N cap ((N:ℝ)^alpha)*(delta*alpha/B) :=
      mul_le_mul_of_nonneg_left hR.le hV0
    _ ≤ (B*singularSeries N/(alpha*Real.log (N:ℝ)))*(delta*alpha/B) :=
      mul_le_mul_of_nonneg_right hV (by positivity)
    _ = _ := by field_simp [hB.ne',ha.ne',hlog.ne']

/-- The literal signed full-policy density for the start, before either
box rounding or the small-beta attachment. -/
def rawFullStart (N : ℕ) (z : ℝ) (policy : List ℕ → Bool) : ℝ :=
  reciprocalTotientDensity (fixedEvenRoughSupport policy N (commonCap N) 0 z)
    (fixedEvenRoughCoefficient policy N (commonCap N) 0 z)

/-- F075 in the original grouped count: the actual beta AND box losses
are absorbed by arbitrary density reserves. Both physical coefficients
have the proved active modulus bound. The fine mesh is fixed after the
two compact policies but before N, and may satisfy any positive ceiling.
The remaining actual density and same-rho signed PP are not assumed here. -/
theorem exists_original_starts_count_and_level_paid_rounding
    (delta eta epsilonMax : ℝ) (hd : 0 < delta) (heta : 0 < eta)
    (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1/10000 ∧ epsilon < epsilonMax ∧
      ∀ (Sa Sh : CompactStart) (ma mh : ℕ)
        (Ta : BranchTable ma) (Th : BranchTable mh),
        Sa.start = .first → Sh.start = .second →
        ∀ buffer tauMax : ℝ, 0 < buffer → buffer < 1/1000 → 0 < tauMax →
          ∃ tau : ℝ, 0 < tau ∧ tau≤tauMax ∧ tau≤ordinaryNu*epsilon^2/10000 ∧
          ∃ N0 : ℕ, 2≤N0 ∧ ∀ N : ℕ, N0≤N → Even N →
          let ra := retainEven (compactPlan Sa Ta buffer) (Sa.epsilon:ℝ)
            (startCutoff Sa.start:ℝ) (baselineCap buffer) N
          let rh := retainEven (compactPlan Sh Th buffer) (Sh.epsilon:ℝ)
            (startCutoff Sh.start:ℝ) (baselineCap buffer) N
          (((chenPrimePrefix N).card:ℝ) *
            (3*rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
                8*delta*singularSeries N/Real.log (N:ℝ)) +
            3*sharpError epsilon N (cutoffA N) tau ra +
              sharpError epsilon N (cutoffH N) tau rh -
                eta*singularNormalization N ≤ 3*currentChenUpsilon1 N + currentChenUpsilon2 N) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q:ℝ) < (N:ℝ)^(299/500:ℝ)) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q:ℝ) < (N:ℝ)^(299/500:ℝ)) := by
  obtain ⟨epsilon,he,heSmall,heMax,Nc,hNc,hcount⟩ :=
    exists_original_starts_count_and_level delta eta epsilonMax hd heta hepsilonMax
  refine ⟨epsilon,he,heSmall,heMax,?_⟩
  intro Sa Sh ma mh Ta Th hSa hSh buffer tauMax hbuf hbufMax htMax
  let alpha := ordinaryNu*epsilon^2
  have ha : 0 < alpha := mul_pos (by norm_num [ordinaryNu]) (sq_pos_of_pos he)
  have hsq : epsilon^2≤(1/10000:ℝ)^2 := by nlinarith
  have haA : alpha < 417/5000 := by
    dsimp [alpha]
    norm_num [ordinaryNu]
    linarith only [hsq]
  have haH : alpha < 19/125 := by linarith only [haA]
  have hbase : baselineCap buffer≤topCap := by
    norm_num [baselineCap,topCap]
    linarith
  have hmA : 2*(417/5000:ℝ) < baselineCap buffer := by
    norm_num [baselineCap]
    linarith
  have hmH : 2*(19/125:ℝ) < baselineCap buffer := by
    norm_num [baselineCap]
    linarith
  obtain ⟨ta,hta,Na,hNa,hroundA⟩ :=
    exists_compact_roundingLoss_paid Sa Ta buffer alpha (417/5000) delta ha haA hd hmA hbase
  obtain ⟨th,hth,Nh,hNh,hroundH⟩ :=
    exists_compact_roundingLoss_paid Sh Th buffer alpha (19/125) delta ha haH hd hmH hbase
  let tau := min (min ta th) (min tauMax (alpha/10000))
  have ht : 0 < tau := lt_min (lt_min hta hth) (lt_min htMax (by positivity))
  have htA : tau≤ta := (min_le_left _ _).trans (min_le_left _ _)
  have htH : tau≤th := (min_le_left _ _).trans (min_le_right _ _)
  have htM : tau≤tauMax := (min_le_right _ _).trans (min_le_left _ _)
  have htP : tau≤ordinaryNu*epsilon^2/10000 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨tau,ht,htM,htP,max Nc (max Na Nh),hNc.trans (le_max_left _ _),?_⟩
  intro N hN hEven
  have hNc' := (le_max_left Nc (max Na Nh)).trans hN
  have hNa' := (le_max_left Na Nh).trans ((le_max_right Nc (max Na Nh)).trans hN)
  have hNh' := (le_max_right Na Nh).trans ((le_max_right Nc (max Na Nh)).trans hN)
  obtain ⟨hc,hqa,hqh⟩ := hcount Sa Sh ma mh Ta Th hSa hSh buffer tau hbuf hbufMax ht htP N hNc' hEven
  dsimp only at hc hqa hqh ⊢
  refine ⟨?_,hqa,hqh⟩
  let ra := retainEven (compactPlan Sa Ta buffer) (Sa.epsilon:ℝ)
    (startCutoff Sa.start:ℝ) (baselineCap buffer) N
  let rh := retainEven (compactPlan Sh Th buffer) (Sh.epsilon:ℝ)
    (startCutoff Sh.start:ℝ) (baselineCap buffer) N
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hpre : commonPresieve epsilon N = (N:ℝ)^alpha := by
    unfold commonPresieve rootLevel alpha
    rw [Real.rpow_mul (by positivity : (0:ℝ)≤N)]
  have hcover : (N:ℝ)^alpha≤(commonCap N:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le haH.le).trans (Nat.le_ceil _)
  have haPaid := hroundA N hNa' hEven (commonCap N) hcover tau ht htA
  have hhPaid := hroundH N hNh' hEven (commonCap N) hcover tau ht htH
  rw [←hpre] at haPaid hhPaid
  change actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
    roundingLoss ra N (commonCap N) (commonPresieve epsilon N) (cutoffA N) tau ≤ _ at haPaid
  change actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
    roundingLoss rh N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau ≤ _ at hhPaid
  have hmain :
      3*rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
        8*(delta*singularSeries N/Real.log (N:ℝ)) ≤
      3*rawRoundedMain epsilon N (cutoffA N) tau ra +
        rawRoundedMain epsilon N (cutoffH N) tau rh -
          4*(delta*singularSeries N/Real.log (N:ℝ)) := by
    unfold rawFullStart rawRoundedMain
    linarith only [haPaid,hhPaid]
  have hpi := mul_le_mul_of_nonneg_left hmain
    (Nat.cast_nonneg (chenPrimePrefix N).card : (0:ℝ)≤(chenPrimePrefix N).card)
  change ((chenPrimePrefix N).card:ℝ) *
    (3*rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
      8*delta*singularSeries N/Real.log (N:ℝ)) +
    3*sharpError epsilon N (cutoffA N) tau ra +
      sharpError epsilon N (cutoffH N) tau rh - eta*singularNormalization N ≤ _
  change ((chenPrimePrefix N).card:ℝ) *
    (3*rawRoundedMain epsilon N (cutoffA N) tau ra +
      rawRoundedMain epsilon N (cutoffH N) tau rh -
        4*delta*singularSeries N/Real.log (N:ℝ)) +
      3*sharpError epsilon N (cutoffA N) tau ra +
        sharpError epsilon N (cutoffH N) tau rh - eta*singularNormalization N ≤ _ at hc
  rw [show 4*delta*singularSeries N/Real.log (N:ℝ) =
    4*(delta*singularSeries N/Real.log (N:ℝ)) by ring] at hc
  rw [show 8*delta*singularSeries N/Real.log (N:ℝ) =
    8*(delta*singularSeries N/Real.log (N:ℝ)) by ring]
  linarith only [hpi,hc]

/-- Canonical rank shared by the actual rounding and restoration suppliers. -/
abbrev roundingDivisorRank (d : ℕ) : ℕ := divisorRank d

/-- Canonical chronological tuple of an actual rough divisor. -/
abbrev roundingDivisorTuple (r d : ℕ) : Fin r → ℕ := divisorTuple r d

theorem roundingDivisorTuple_word {r d : ℕ}
    (h : roundingDivisorRank d=r) :
    List.ofFn (roundingDivisorTuple r d)=d.primeFactorsList.reverse :=
  divisorTuple_word h

/-- The product and injectivity ports are the existing complete-tuple
lemmas, not an assertion of injectivity of a shorter prefix. -/
theorem roundingDivisorTuple_product {r d : ℕ}
    (hr : roundingDivisorRank d = r) (hd : d ≠ 0) :
    (∏ i, roundingDivisorTuple r d i) = d :=
  divisorTuple_product hr hd

theorem roundingDivisorTuple_injective {r N cap d : ℕ} (w z : ℝ)
    (hd : d ∈ «universe» N cap w z) (hr : roundingDivisorRank d = r) :
    Function.Injective (roundingDivisorTuple r d) :=
  divisorTuple_injective w z hd hr

theorem roundingDivisorTuple_mem_carrier {r N cap d : ℕ} (w z : ℝ)
    (hd : d∈«universe» N cap w z) (hr : roundingDivisorRank d=r) (i : Fin r) :
    roundingDivisorTuple r d i∈roughPrimeUniverse N cap w z :=
  divisorTuple_mem_carrier w z hd hr i

theorem rounding_label_rank_eq {N d e : ℕ} {tau : ℝ}
    (h : label N tau d=label N tau e) :
    roundingDivisorRank d=roundingDivisorRank e :=
  label_rank_eq h

theorem rounding_same_label_close {r N d e : ℕ} {tau : ℝ}
    (ht : 0 < tau) (hd : roundingDivisorRank d=r) (he : roundingDivisorRank e=r)
    (hl : label N tau d=label N tau e) (i : Fin r) :
    |coordinate N (roundingDivisorTuple r d i)-
      coordinate N (roundingDivisorTuple r e i)|≤tau :=
  same_label_close ht hd he hl i

/-- Number of coarse-grid and possible frozen-cap walls for the old
compact chronological trace at a fixed rank. -/
abbrev compactPolicyWallCount (r m : ℕ) : ℕ :=
  Fintype.card (WallIndex r m)

abbrev compactPolicyWallForms (r m : ℕ) :
    Fin (compactPolicyWallCount r m) → (Fin r → ℝ) →L[ℝ] ℝ :=
  forms r m

abbrev compactPolicyWallHeights {r m : ℕ} (P : CapPlan 5 m) (a b seed : ℝ) :
    Fin (compactPolicyWallCount r m) → ℝ :=
  heights (r:=r) P a b seed

theorem compactPolicyWallForms_ne_zero {r m : ℕ}
    (j : Fin (compactPolicyWallCount r m)) :
    compactPolicyWallForms r m j ≠ 0 :=
  wallLinear_ne_zero ((wallEnum r m).symm j)

/-- The same finite wall family controls the actual continuation from an
already admitted pair. The two marked slots are present in every later
cap lookup and cube form. The continuation starts after both slots. -/
theorem compact_pair_continuation_stable {r m : ℕ}
    (P : CapPlan 5 m) (a b seed tau delta : ℝ)
    (hab : a < b) (ht : 0 < tau) (x y : Fin r → ℝ) (hr : 2 ≤ r)
    (hxy : ∀ i, |x i-y i| ≤ tau) (hwidth : ((r:ℝ)+3)*tau ≤ delta)
    (haway : x ∉ primeAffineWallStrip (compactPolicyWallForms r m)
      (compactPolicyWallHeights P a b seed) delta) :
    let initial (z : Fin r → ℝ) : Trace := ⟨(List.ofFn z).take 2, seed, [], true⟩
    (run P a b (initial x) ((List.ofFn x).drop 2)).accepted =
      (run P a b (initial y) ((List.ofFn y).drop 2)).accepted := by
  have ha := away_of_not_wall P a b seed delta x haway
  have htau : tau ≤ delta := by
    calc
      _ ≤ ((r : ℝ) + 3) * tau := by nlinarith only [Nat.cast_nonneg (α := ℝ) r, ht]
      _ ≤ _ := hwidth
  exact trace_stable_after_prefix P a b seed tau hab ht x y 2 hr hxy
    (by omega) (by omega)
    (fun i j hj => htau.trans_lt (ha (i, .inl ⟨j, by omega⟩)))
    (fun i c => hwidth.trans_lt (ha (i, .inr c)))

/-- Avoiding the fixed old compact-wall family preserves acceptance at
every chronological prefix, including inherited-cap steps. The proof
restricts the existing full-trace stability theorem to each prefix. -/
theorem compact_prefix_acceptance_stable {r m : ℕ}
    (P : CapPlan 5 m) (a b seed tau delta : ℝ)
    (hab : a < b) (ht : 0 < tau) (x y : Fin r → ℝ)
    (hxy : ∀ i, |x i-y i|≤tau)
    (hfirstX : ∀ i, 2*x i < seed) (hfirstY : ∀ i, 2*y i < seed)
    (hwidth : ((r:ℝ)+6)*tau≤delta)
    (haway : x∉primeAffineWallStrip (compactPolicyWallForms r m)
      (compactPolicyWallHeights P a b seed) delta) :
    ∀ k : ℕ, k≤r →
      (run P a b (root seed) ((List.ofFn x).take k)).accepted =
        (run P a b (root seed) ((List.ofFn y).take k)).accepted := by
  have ha := away_of_not_wall P a b seed delta x haway
  have htau : tau≤delta := by
    have hr0 : 0≤(r:ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hr0 ht.le]
  intro k hk
  let ix : Fin k → Fin r := fun i => ⟨i.val,i.isLt.trans_le hk⟩
  let xk : Fin k → ℝ := fun i => x (ix i)
  let yk : Fin k → ℝ := fun i => y (ix i)
  have hofn (z : Fin r → ℝ) :
      List.ofFn (fun i : Fin k => z (ix i))=(List.ofFn z).take k := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_take,ix]
  have hxk : List.ofFn xk=(List.ofFn x).take k := hofn x
  have hyk : List.ofFn yk=(List.ofFn y).take k := hofn y
  have hcube_restrict (i : Fin k) : cubeForm i xk=cubeForm (ix i) x := by
    rw [cubeForm_prefix,cubeForm_prefix,hxk]
    simp only [List.take_take,Nat.min_eq_left i.isLt.le,
      xk,ix]
  have hprefixWidth : ((k:ℝ)+3)*tau≤delta := by
    have hkr : (k:ℝ)≤r := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_right
      (by linarith only [hkr] : (k:ℝ)+3≤(r:ℝ)+6) ht.le).trans hwidth
  have hgrid : ∀ i : Fin k, ∀ j : ℕ, j ≤ m + 1 →
      tau < |xk i-logPrimeMeshPoint a b m j| := by
    intro i j hj
    exact htau.trans_lt (ha (ix i,.inl ⟨j,by omega⟩))
  have hcube : ∀ i : Fin k, ∀ c : CapIndex m,
      ((k:ℝ)+3)*tau < |cubeForm i xk-capValue P seed c| := by
    intro i c
    rw [hcube_restrict i]
    exact hprefixWidth.trans_lt (ha (ix i,.inr c))
  have hstable := trace_stable P a b seed tau hab ht xk yk
    (fun i => hxy (ix i)) (fun i => hfirstX (ix i)) (fun i => hfirstY (ix i))
    hgrid hcube
  simpa only [hxk,hyk] using hstable

private theorem policy_retained_rank_bound
    (policy : List ℕ → Bool) {N cap d : ℕ} (alpha w : ℝ)
    (hN : 1 < (N:ℝ)) (ha : 0 < alpha)
    (hraw : ∀ e : ℕ,
      e∈rawSupport policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) →
        (e:ℝ)≤(N:ℝ)^topCap)
    (hd : d∈rawSupport policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w)) :
    divisorRank d≤⌈topCap/alpha⌉₊ := by
  have hU := rawSupport_subset_universe _ N cap _ _ hd
  have hmod := hraw d hd
  let r := divisorRank d
  have hl (i : Fin r) : alpha≤coordinate N (divisorTuple r d i) := by
    have hi := divisorTuple_mem_carrier _ _ hU (r:=r) rfl i
    apply (Real.rpow_le_rpow_left_iff hN).mp
    rw [coordinate_power hN (mem_roughPrimeUniverse_prime hi).pos]
    exact mem_roughPrimeUniverse_lower hi
  have hsum : (r:ℝ)*alpha≤∑ i : Fin r, coordinate N (divisorTuple r d i) := by
    simpa using (Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin r))) => hl i) :
      (∑ _i : Fin r, alpha)≤∑ i : Fin r, coordinate N (divisorTuple r d i))
  have hpow := physicalWord_power hN d.primeFactorsList (fun p hp =>
    (mem_roughPrimeUniverse_prime ((canonical_subword_of_universe N cap _ _ hU).1.subset
      (List.mem_reverse.mpr hp))).pos)
  rw [Nat.prod_primeFactorsList (universe_squarefree N cap _ _ hU).ne_zero] at hpow
  have hsum' : (physicalWord N d.primeFactorsList).sum =
      ∑ i : Fin r, coordinate N (divisorTuple r d i) := by
    unfold physicalWord
    rw [←divisorTuple_word (r:=r) (d:=d) rfl,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [hsum'] at hpow
  have hbound : (∑ i : Fin r, coordinate N (divisorTuple r d i))≤topCap :=
    (Real.rpow_le_rpow_left_iff hN).mp (hpow.trans_le hmod)
  have hR : (r:ℝ)≤topCap/alpha := (le_div_iff₀ ha).mpr (hsum.trans hbound)
  exact_mod_cast hR.trans (Nat.le_ceil _)

/-- Public rank port for a literal retained modulus of a policy whose raw
support obeys the original cap. This is just the existing private rank
bound, exposed for the F075 owner (which need not be a mixed cell). -/
theorem actual_policy_retained_rank_le_topCap
    (policy : List ℕ → Bool) {N cap d : ℕ} (alpha w : ℝ)
    (hN : 1 < (N : ℝ)) (ha : 0 < alpha)
    (hraw : ∀ e : ℕ,
      e ∈ rawSupport policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w) →
        (e : ℝ) ≤ (N : ℝ)^topCap)
    (hd : d ∈ rawSupport policy N cap ((N : ℝ)^alpha) ((N : ℝ)^w)) :
    roundingDivisorRank d ≤ ⌈topCap/alpha⌉₊ :=
  policy_retained_rank_bound policy alpha w hN ha hraw hd

private theorem policy_bad_rank_bound
    (policy : List ℕ → Bool) {N cap d : ℕ} (alpha w tau : ℝ)
    (hN : 1 < (N:ℝ)) (ha : 0 < alpha)
    (hraw : ∀ e : ℕ,
      e∈rawSupport policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) →
        (e:ℝ)≤(N:ℝ)^topCap)
    (hd : d∈«universe» N cap ((N:ℝ)^alpha) ((N:ℝ)^w))
    (hbad : coefficient policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau d ≠
      raw policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) d) :
    divisorRank d≤⌈topCap/alpha⌉₊ := by
  by_cases hr : d∈rawSupport policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w)
  · exact policy_retained_rank_bound policy alpha w hN ha hraw hr
  · obtain ⟨e,_he,hl,hopp⟩ :=
      rounding_difference_has_mixed_witness policy N cap _ _ tau hd hbad
    have her : e∈rawSupport policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) := by
      by_contra he
      exact hopp (iff_of_false hr he)
    rw [label_rank_eq hl]
    exact policy_retained_rank_bound policy alpha w hN ha hraw her

private theorem policy_rank_bad_mass_le_wall {r N cap k : ℕ}
    (policy : List ℕ → Bool) (alpha w tau delta : ℝ)
    (wallForms : Fin k → (Fin r → ℝ) →L[ℝ] ℝ)
    (wallHeights : Fin k → ℝ)
    (hwall : ∀ d : ℕ,
      d∈«universe» N cap ((N:ℝ)^alpha) ((N:ℝ)^w) →
      divisorRank d=r →
      coefficient policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau d ≠
        raw policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) d →
      actualPrimeTupleLog N (divisorTuple r d)∈
        primeAffineWallStrip wallForms wallHeights delta) :
    (∑ d ∈ (badDivisors policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau).filter
        (fun d => divisorRank d=r), 1/(Nat.totient d:ℝ)) ≤
      actualPrimeAffineWallStripMass N (fun _ : Fin r => alpha) (fun _ : Fin r => w)
        wallForms wallHeights delta := by
  let U := (badDivisors policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau).filter
    (fun d=>divisorRank d=r)
  let T := (actualPrimeBoxTuples N (fun _ : Fin r => alpha) (fun _ : Fin r => w)).filter
    (fun p => actualPrimeTupleLog N p∈primeAffineWallStrip wallForms wallHeights delta)
  have hdata (d : ℕ) (hd : d∈U) :
      d∈«universe» N cap ((N:ℝ)^alpha) ((N:ℝ)^w) ∧ divisorRank d=r ∧
        coefficient policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau d ≠
          raw policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) d := by
    obtain ⟨hbad,hr⟩ := Finset.mem_filter.mp hd
    obtain ⟨hU,hb⟩ := Finset.mem_filter.mp hbad
    exact ⟨hU,hr,hb⟩
  have hT (d : ℕ) (hd : d∈U) : divisorTuple r d∈T := by
    obtain ⟨hU,hr,hbad⟩ := hdata d hd
    apply Finset.mem_filter.mpr
    refine ⟨mem_actualPrimeBoxTuples_iff.mpr (fun i => ?_),?_⟩
    · exact (mem_roughPrimeUniverse.mp (divisorTuple_mem_carrier _ _ hU hr i)).2
    · exact hwall d hU hr hbad
  have hprod (d : ℕ) (hd : d∈U) : (∏ i, divisorTuple r d i)=d :=
    divisorTuple_product (hdata d hd).2.1
      (universe_squarefree N cap _ _ (hdata d hd).1).ne_zero
  have hinj : Set.InjOn (divisorTuple r) ↑U := by
    intro d hd e he hh
    rw [←hprod d hd,←hprod e he,hh]
  have hsub : U.image (divisorTuple r) ⊆ T := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    exact hT d hd
  change (∑ d ∈ U, 1/(Nat.totient d:ℝ)) ≤
    ∑ p ∈ T, ∏ i, 1/((p i:ℝ)-1)
  calc
    _ = ∑ d ∈ U, ∏ i, 1/((divisorTuple r d i:ℝ)-1) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [←actualPrimeBoxTuple_reciprocalTotient (Finset.mem_filter.mp (hT d hd)).1
        (divisorTuple_injective _ _ (hdata d hd).1 (hdata d hd).2.1),hprod d hd]
    _ = ∑ p ∈ U.image (divisorTuple r), ∏ i, 1/((p i:ℝ)-1) :=
      (Finset.sum_image (f:=fun p : Fin r → ℕ => ∏ i, 1/((p i:ℝ)-1)) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1)

/-- A fixed policy whose actual mixed fibres lie in a fixed finite family
of nonzero affine walls has arbitrarily small actual rounding loss.
The mesh and target threshold are uniform in the enumeration cap.
The wall-localization premise must be proved for the actual policy. -/
theorem exists_policy_roundingLoss_lt_of_affine_walls
    (policy : ℕ → List ℕ → Bool) (alpha w eta : ℝ)
    (wallCount : ℕ → ℕ)
    (wallForms : ∀ r : ℕ, Fin (wallCount r) → (Fin r → ℝ) →L[ℝ] ℝ)
    (wallHeights : ∀ r : ℕ, Fin (wallCount r) → ℝ)
    (ha : 0 < alpha) (haw : alpha < w) (heta : 0 < eta)
    (hforms : ∀ r j, wallForms r j ≠ 0)
    (hraw : ∀ N : ℕ, 2≤N → ∀ cap d : ℕ,
      d∈rawSupport (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) →
        (d:ℝ)≤(N:ℝ)^topCap)
    (hwall : ∀ r N cap : ℕ, ∀ tau delta : ℝ, ∀ d : ℕ,
      2≤N → 0 < tau → ((r:ℝ)+6)*tau≤delta →
      d∈«universe» N cap ((N:ℝ)^alpha) ((N:ℝ)^w) →
      roundingDivisorRank d=r →
      coefficient (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau d ≠
        raw (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) d →
      actualPrimeTupleLog N (roundingDivisorTuple r d)∈
        primeAffineWallStrip (wallForms r) (wallHeights r) delta) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2≤N0 ∧
      ∀ N : ℕ, N0≤N → ∀ cap : ℕ, ∀ tau : ℝ, 0 < tau → tau≤tau0 →
        roundingLoss (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau < eta := by
  let M := ⌈topCap/alpha⌉₊
  have heta' : 0 < eta/(M+1:ℝ) := by positivity
  have hstrip (r : Fin (M+1)) :
      ∃ delta : ℝ, 0 < delta ∧ ∃ N0 : ℕ, 2≤N0 ∧ ∀ N : ℕ, N0≤N →
        actualPrimeAffineWallStripMass N (fun _ : Fin r.val => alpha)
          (fun _ : Fin r.val => w) (wallForms r.val) (wallHeights r.val)
          delta < eta/(M+1:ℝ) :=
    exists_actualPrimeAffineWallStrip_mass_lt ha haw (wallForms r.val)
      (wallHeights r.val) (hforms r.val) _ heta'
  choose delta hdelta Nlarge hNlarge hbound using hstrip
  let deltas := (Finset.univ : Finset (Fin (M+1))).image delta
  have hnon : deltas.Nonempty :=
    ⟨delta 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  let dmin := deltas.min' hnon
  have hdmin : 0 < dmin := by
    obtain ⟨r,_hr,he⟩ := Finset.mem_image.mp (Finset.min'_mem deltas hnon)
    change 0 < deltas.min' hnon
    rw [←he]
    exact hdelta r
  have hdmin_le (r : Fin (M+1)) : dmin≤delta r :=
    Finset.min'_le deltas _ (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)
  obtain ⟨Nstar,hstar⟩ := Finite.exists_le Nlarge
  refine ⟨dmin/(M+6:ℝ),by positivity,max 2 Nstar,le_max_left _ _,?_⟩
  intro N hN cap tau ht htMax
  have hN2 : 2≤N := (le_max_left _ _).trans hN
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNstar : Nstar≤N := (le_max_right _ _).trans hN
  let U := badDivisors (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau
  have hrank (d : ℕ) (hd : d∈U) : divisorRank d∈Finset.range (M+1) := by
    obtain ⟨hU,hbad⟩ := Finset.mem_filter.mp hd
    have hh := policy_bad_rank_bound (policy N) alpha w tau hNr ha
      (hraw N hN2 cap) hU hbad
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hh)
  have hwidth0 : (M+6:ℝ)*tau≤dmin := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < M+6)).mp htMax
    linarith only [hh]
  have hs (r : ℕ) (hr : r∈Finset.range (M+1)) :
      (∑ d ∈ U.filter (fun d=>divisorRank d=r),1/(Nat.totient d:ℝ)) <
        eta/(M+1:ℝ) := by
    let i : Fin (M+1) := ⟨r,Finset.mem_range.mp hr⟩
    have hrM : r≤M := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hw : ((r:ℝ)+6)*tau≤delta i := by
      have hh : (r:ℝ)≤M := by exact_mod_cast hrM
      exact ((mul_le_mul_of_nonneg_right
        (by linarith only [hh] : (r:ℝ)+6≤M+6) ht.le).trans hwidth0).trans (hdmin_le i)
    exact (policy_rank_bad_mass_le_wall (r:=r) (policy N) alpha w tau (delta i)
      (wallForms r) (wallHeights r)
      (fun d hU hd hbad => hwall r N cap tau (delta i) d hN2 ht hw hU hd hbad)).trans_lt
        (hbound i N ((hstar i).trans hNstar))
  have hsum := Finset.sum_fiberwise_of_maps_to hrank (fun d=>1/(Nat.totient d:ℝ))
  calc
    roundingLoss (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau
      ≤ ∑ d ∈ U,1/(Nat.totient d:ℝ) := roundingLoss_le_bad_mass _ N cap _ _ tau
    _ = ∑ r ∈ Finset.range (M+1),∑ d ∈ U.filter (fun d=>divisorRank d=r),
        1/(Nat.totient d:ℝ) := hsum.symm
    _ < ∑ _r ∈ Finset.range (M+1), eta/(M+1:ℝ) := by
      apply Finset.sum_lt_sum
      · intro r hr
        exact (hs r hr).le
      · exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos M),
          hs 0 (Finset.mem_range.mpr (Nat.succ_pos M))⟩
    _ = eta := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp

/-- Pay the policy's affine-wall rounding loss at the original
singular-series scale. All actual-policy localization premises are
unchanged; the same fixed mesh works uniformly over covering caps. -/
theorem exists_policy_roundingLoss_paid_of_affine_walls
    (policy : ℕ → List ℕ → Bool) (alpha w delta : ℝ)
    (wallCount : ℕ → ℕ)
    (wallForms : ∀ r : ℕ, Fin (wallCount r) → (Fin r → ℝ) →L[ℝ] ℝ)
    (wallHeights : ∀ r : ℕ, Fin (wallCount r) → ℝ)
    (ha : 0 < alpha) (haw : alpha < w) (hd : 0 < delta)
    (hforms : ∀ r j, wallForms r j ≠ 0)
    (hraw : ∀ N : ℕ, 2≤N → ∀ cap d : ℕ,
      d∈rawSupport (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) →
        (d:ℝ)≤(N:ℝ)^topCap)
    (hwall : ∀ r N cap : ℕ, ∀ tau width : ℝ, ∀ d : ℕ,
      2≤N → 0 < tau → ((r:ℝ)+6)*tau≤width →
      d∈«universe» N cap ((N:ℝ)^alpha) ((N:ℝ)^w) →
      roundingDivisorRank d=r →
      coefficient (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau d ≠
        raw (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) d →
      actualPrimeTupleLog N (roundingDivisorTuple r d)∈
        primeAffineWallStrip (wallForms r) (wallHeights r) width) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2≤N0 ∧
      ∀ N : ℕ, N0≤N → Even N → ∀ cap : ℕ, (N:ℝ)^alpha≤(cap:ℝ) →
        ∀ tau : ℝ, 0 < tau → tau≤tau0 →
          actualSmallEulerProduct N cap ((N:ℝ)^alpha) *
            roundingLoss (policy N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau ≤
              delta*singularSeries N/Real.log (N:ℝ) := by
  obtain ⟨B,hB,hEuler⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  obtain ⟨tau0,htau0,N0,hN0,hround⟩ :=
    exists_policy_roundingLoss_lt_of_affine_walls policy alpha w (delta*alpha/B)
      wallCount wallForms wallHeights ha haw (by positivity) hforms hraw hwall
  have hp : Filter.Tendsto (fun N : ℕ => (N:ℝ)^alpha) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nlarge,hNlarge⟩ := Filter.eventually_atTop.mp
    (hp.eventually (Filter.eventually_ge_atTop (4:ℝ)))
  refine ⟨tau0,htau0,max N0 Nlarge,hN0.trans (le_max_left _ _),?_⟩
  intro N hN hEven cap hcap tau ht htMax
  have hN2 := hN0.trans ((le_max_left _ _).trans hN)
  have hNpos : 0 < N := by omega
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNposR : 0 < (N:ℝ) := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  have hw := hNlarge N ((le_max_right _ _).trans hN)
  have hV := hEuler N cap hNpos hEven ((N:ℝ)^alpha) hw hcap
  rw [Real.log_rpow hNposR] at hV
  have hV0 := (actualSmallEulerProduct_pos N cap ((N:ℝ)^alpha) hEven).le
  have hR := hround N ((le_max_left _ _).trans hN) cap tau ht htMax
  calc
    _ ≤ actualSmallEulerProduct N cap ((N:ℝ)^alpha)*(delta*alpha/B) :=
      mul_le_mul_of_nonneg_left hR.le hV0
    _ ≤ (B*singularSeries N/(alpha*Real.log (N:ℝ)))*(delta*alpha/B) :=
      mul_le_mul_of_nonneg_right hV (by positivity)
    _ = _ := by field_simp [hB.ne',ha.ne',hlog.ne']

end
end ImbalancedChen.P5OriginalStartsCommonBetaCount
