import ImbalancedChen.P5OriginalRestoredRetainedSupport
import ImbalancedChen.PrimeHistoryLogCoordinates

/-! F075: stability of the complete restored selection path.
The finite walls include every nonempty chronological product and cube
at the actual frozen exponents. The literal restored policy, full
ordinary predicate, fourth ancestor, and odd bypass are preserved.
-/

namespace ImbalancedChen.P5OriginalStartsCommonBetaCount

noncomputable section
open scoped Classical BigOperators List
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2LowerCanonicalRetainedTrace
open MathlibNt.SieveTheory

/-- The newest chronological cube of a reverse-stored history. -/
def restoredHeadCubeLog (N : ℕ) : List ℕ → ℝ
  | [] => 0
  | p :: pre => (physicalWord N pre).sum + 3 * coordinate N p

private theorem restored_side_stable (x y c e : ℝ)
    (hxy : |x - y| ≤ e) (haway : e < |x - c|) :
    x < c ↔ y < c := by
  have hab := abs_le.mp hxy
  by_cases hx : x < c
  · rw [abs_of_neg (sub_neg.mpr hx)] at haway
    have hy : y < c := by linarith
    simp [hx, hy]
  · have hx' : c ≤ x := le_of_not_gt hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx')] at haway
    have hy : c < y := by linarith
    simp [hx, not_lt_of_ge hy.le]

private theorem restored_forall₂_of_getD
    (R : ℕ → ℕ → Prop) (pre post : List ℕ)
    (hlen : pre.length = post.length)
    (h : ∀ k, k < pre.length → R (pre.getD k 0) (post.getD k 0)) :
    List.Forall₂ R pre post := by
  induction pre generalizing post with
  | nil =>
      have hp : post = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      subst post
      exact List.Forall₂.nil
  | cons p pre ih =>
      cases post with
      | nil => simp at hlen
      | cons q post =>
          apply List.Forall₂.cons
          · simpa using h 0 (by simp)
          · apply ih post (by simpa using hlen)
            intro k hk
            simpa using h (k + 1) (by simpa using Nat.succ_lt_succ hk)

private theorem restored_forall₂_drop
    {R : ℕ → ℕ → Prop} {pre post : List ℕ}
    (h : List.Forall₂ R pre post) (k : ℕ) :
    List.Forall₂ R (pre.drop k) (post.drop k) := by
  induction k generalizing pre post with
  | zero => simpa using h
  | succ k ih =>
      cases h with
      | nil => exact List.Forall₂.nil
      | cons hp ht => simpa using ih ht

/-- Coordinate closeness is transferred to the actual stored histories;
no replacement ordering is chosen. -/
theorem restored_history_close_of_coordinates
    {N r : ℕ} (pre post : List ℕ)
    (hlenPre : pre.length = r) (hlenPost : post.length = r)
    (tau : ℝ)
    (hxy : ∀ i, |primeHistoryLogCoordinates (N : ℝ) r pre i -
      primeHistoryLogCoordinates (N : ℝ) r post i| ≤ tau) :
    List.Forall₂ (fun p q => |coordinate N p - coordinate N q| ≤ tau) pre post := by
  apply restored_forall₂_of_getD _ pre post (hlenPre.trans hlenPost.symm)
  intro k hk
  have hkr : k < r := by simpa only [hlenPre] using hk
  let i : Fin r := ⟨r - 1 - k, by omega⟩
  have hi : r - 1 - i.val = k := by dsimp [i]; omega
  have hh := hxy i
  simpa only [primeHistoryLogCoordinates,
    primeHistoryTuple_eq_getD hlenPre, primeHistoryTuple_eq_getD hlenPost,
    hi, coordinate] using hh

private theorem restored_physical_sum_close
    {N : ℕ} {tau : ℝ} {pre post : List ℕ}
    (h : List.Forall₂ (fun p q => |coordinate N p - coordinate N q| ≤ tau) pre post) :
    |(physicalWord N pre).sum - (physicalWord N post).sum| ≤
      (pre.length : ℝ) * tau := by
  induction h with
  | nil => simp [physicalWord]
  | @cons p q pre post hp ht ih =>
      simp only [physicalWord_cons, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero]
      calc
        _ = |((physicalWord N pre).sum - (physicalWord N post).sum) +
              (coordinate N p - coordinate N q)| := by congr 1; ring
        _ ≤ |(physicalWord N pre).sum - (physicalWord N post).sum| +
              |coordinate N p - coordinate N q| := abs_add_le _ _
        _ ≤ (pre.length : ℝ) * tau + tau := add_le_add ih hp
        _ = ((p :: pre).length : ℝ) * tau := by simp; ring

private theorem restored_cube_close
    {N r : ℕ} {tau : ℝ} {pre post : List ℕ} (htau : 0 ≤ tau)
    (h : List.Forall₂ (fun p q => |coordinate N p - coordinate N q| ≤ tau) pre post)
    (hsize : pre.length ≤ r) :
    |restoredHeadCubeLog N pre - restoredHeadCubeLog N post| ≤
      ((r : ℝ) + 3) * tau := by
  cases h with
  | nil => simp only [restoredHeadCubeLog, sub_self, abs_zero]; positivity
  | @cons p q pre post hp ht =>
      have hsum := restored_physical_sum_close ht
      have hlen : (pre.length : ℝ) ≤ r := by exact_mod_cast (show pre.length ≤ r by simpa using Nat.le_trans (Nat.le_succ _) hsize)
      have hmul := mul_le_mul_of_nonneg_right hlen htau
      simp only [restoredHeadCubeLog]
      calc
        _ = |((physicalWord N pre).sum - (physicalWord N post).sum) +
              3 * (coordinate N p - coordinate N q)| := by congr 1; ring
        _ ≤ |(physicalWord N pre).sum - (physicalWord N post).sum| +
              |3 * (coordinate N p - coordinate N q)| := abs_add_le _ _
        _ ≤ (pre.length : ℝ) * tau + 3 * tau := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
          exact add_le_add hsum (mul_le_mul_of_nonneg_left hp (by norm_num))
        _ ≤ ((r : ℝ) + 3) * tau := by nlinarith

/-- Exact insert-min decomposition of the provider's complete lower tests.
The current cube is selected precisely by the full-prefix parity. -/
theorem restored_lowerSet_cons_iff (R : ℝ) (p : ℕ) (pre : List ℕ)
    (hsort : (p :: pre).Pairwise (· < ·)) :
    LiLiuPrereqWF.SmallRosser.LowerAdmissibleSet R (p :: pre).toFinset ↔
      LiLiuPrereqWF.SmallRosser.LowerAdmissibleSet R pre.toFinset ∧
        (Even (p :: pre).length → (pre.prod : ℝ) * (p : ℝ) ^ 3 < R) := by
  have hmin := (List.pairwise_cons.mp hsort).1
  have hfmin : (p :: pre).toFinset.filter (fun q => p ≤ q) = (p :: pre).toFinset := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    rcases List.mem_cons.mp (List.mem_toFinset.mp hq) with rfl | hq
    · exact le_rfl
    · exact (hmin q hq).le
  have hfold (q : ℕ) (hq : q ∈ pre.toFinset) :
      (p :: pre).toFinset.filter (fun t => q ≤ t) =
        pre.toFinset.filter (fun t => q ≤ t) := by
    have hpq : p < q := hmin q (List.mem_toFinset.mp hq)
    simp only [List.toFinset_cons, Finset.filter_insert, not_le_of_gt hpq, if_false]
  have hcard : (p :: pre).toFinset.card = (p :: pre).length :=
    List.toFinset_card_of_nodup hsort.nodup
  have hprod : (p :: pre).toFinset.prod id = (p :: pre).prod := by
    simpa using List.prod_toFinset (fun q : ℕ => q) hsort.nodup
  have hcube : (((p :: pre).toFinset.prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 =
      (pre.prod : ℝ) * (p : ℝ) ^ 3 := by
    rw [hprod, List.prod_cons, Nat.cast_mul]
    ring
  constructor
  · intro h
    constructor
    · intro q hq heven
      have hh := h q (List.mem_toFinset.mpr (List.mem_cons_of_mem p (List.mem_toFinset.mp hq)))
      have hh' : Even (pre.toFinset.filter (fun t => q ≤ t)).card →
          (((pre.toFinset.filter (fun t => q ≤ t)).prod id : ℕ) : ℝ) * (q : ℝ) ^ 2 < R := by
        simpa only [hfold q hq] using hh
      exact hh' heven
    · intro heven
      have hh := h p (List.mem_toFinset.mpr List.mem_cons_self)
      rw [hfmin, hcard, hcube] at hh
      exact hh heven
  · rintro ⟨hold, hnew⟩ q hq heven
    rcases List.mem_cons.mp (List.mem_toFinset.mp hq) with rfl | hq
    · rw [hfmin, hcard] at heven
      rw [hfmin, hcube]
      exact hnew heven
    · have hq' := List.mem_toFinset.mpr hq
      rw [hfold q hq'] at heven ⊢
      exact hold q hq' heven

private theorem restored_lowerSet_stable_of_cube_sides
    {N : ℕ} (hN : 1 < (N : ℝ)) (c : ℝ) (pre post : List ℕ)
    (hlen : pre.length = post.length)
    (hposPre : ∀ p ∈ pre, 0 < p) (hposPost : ∀ p ∈ post, 0 < p)
    (hsortPre : pre.Pairwise (· < ·)) (hsortPost : post.Pairwise (· < ·))
    (hsides : ∀ k, k < pre.length →
      (restoredHeadCubeLog N (pre.drop k) < c ↔
        restoredHeadCubeLog N (post.drop k) < c)) :
    LiLiuPrereqWF.SmallRosser.LowerAdmissibleSet ((N : ℝ) ^ c) pre.toFinset ↔
      LiLiuPrereqWF.SmallRosser.LowerAdmissibleSet ((N : ℝ) ^ c) post.toFinset := by
  induction pre generalizing post with
  | nil =>
      have hp : post = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      subst post
      rfl
  | cons p pre ih =>
      cases post with
      | nil => simp at hlen
      | cons q post =>
          have hlen' : pre.length = post.length := by simpa using hlen
          have hposPre' : ∀ a ∈ pre, 0 < a := fun a ha => hposPre a (List.mem_cons_of_mem p ha)
          have hposPost' : ∀ a ∈ post, 0 < a := fun a ha => hposPost a (List.mem_cons_of_mem q ha)
          have htail := ih post hlen' hposPre' hposPost'
            (List.pairwise_cons.mp hsortPre).2 (List.pairwise_cons.mp hsortPost).2
            (fun k hk => by simpa using hsides (k + 1) (by simpa using Nat.succ_lt_succ hk))
          have hhead :
              ((pre.prod : ℝ) * (p : ℝ) ^ 3 < (N : ℝ) ^ c ↔
                (post.prod : ℝ) * (q : ℝ) ^ 3 < (N : ℝ) ^ c) := by
            rw [← cube_test_integer_iff hN (hposPre p List.mem_cons_self) pre hposPre' c,
              ← cube_test_integer_iff hN (hposPost q List.mem_cons_self) post hposPost' c]
            simpa only [List.drop_zero, restoredHeadCubeLog] using hsides 0 (by simp)
          rw [restored_lowerSet_cons_iff _ p pre hsortPre,
            restored_lowerSet_cons_iff _ q post hsortPost]
          exact and_congr htail (by simpa only [List.length_cons, hlen'] using imp_congr Iff.rfl hhead)

/-- The full ordinary lower predicate is stable away from all of its
literal product and cube walls. In particular the total-product test
has not been silently omitted. -/
theorem restored_full_lower_stable_of_log_walls
    {N r : ℕ} (hN : 1 < (N : ℝ)) (c tau delta : ℝ) (htau : 0 ≤ tau)
    (hwidth : ((r : ℝ) + 3) * tau ≤ delta) (pre post : List ℕ)
    (hclose : List.Forall₂ (fun p q => |coordinate N p - coordinate N q| ≤ tau) pre post)
    (hsize : pre.length ≤ r)
    (hposPre : ∀ p ∈ pre, 0 < p) (hposPost : ∀ p ∈ post, 0 < p)
    (hsortPre : pre.Pairwise (· < ·)) (hsortPost : post.Pairwise (· < ·))
    (hproduct : delta < |(physicalWord N pre).sum - c|)
    (hcubes : ∀ k, k < pre.length → delta < |restoredHeadCubeLog N (pre.drop k) - c|) :
    ordinaryRosserPrefixAdmissible true ((N : ℝ) ^ c) pre ↔
      ordinaryRosserPrefixAdmissible true ((N : ℝ) ^ c) post := by
  have hlen : pre.length = post.length := hclose.length_eq
  have hsum := restored_physical_sum_close hclose
  have hsizeR : (pre.length : ℝ) ≤ r := by exact_mod_cast hsize
  have hprodClose : |(physicalWord N pre).sum - (physicalWord N post).sum| ≤ delta := by
    have hm := mul_le_mul_of_nonneg_right hsizeR htau
    have hh : (pre.length : ℝ) * tau ≤ ((r : ℝ) + 3) * tau := by nlinarith
    exact hsum.trans (hh.trans hwidth)
  have hprodSide := restored_side_stable _ _ c delta hprodClose hproduct
  have hprod : (pre.prod : ℝ) < (N : ℝ) ^ c ↔ (post.prod : ℝ) < (N : ℝ) ^ c := by
    rw [← physicalWord_power hN pre hposPre, ← physicalWord_power hN post hposPost,
      Real.rpow_lt_rpow_left_iff hN, Real.rpow_lt_rpow_left_iff hN]
    exact hprodSide
  have hsides (k : ℕ) (hk : k < pre.length) :
      restoredHeadCubeLog N (pre.drop k) < c ↔ restoredHeadCubeLog N (post.drop k) < c := by
    apply restored_side_stable _ _ c delta
    · exact (restored_cube_close htau (restored_forall₂_drop hclose k)
        (by simp only [List.length_drop]; omega)).trans hwidth
    · exact hcubes k hk
  exact and_congr hprod (restored_lowerSet_stable_of_cube_sides hN c pre post hlen
    hposPre hposPost hsortPre hsortPost hsides)

/-- `false` is the product through slot `i`; `true` is its own cube.
All slots are included, so the finite family covers every inherited test. -/
def restoredRosserGateForm {r : ℕ} (i : Fin r) (cube : Bool) :
    (Fin r → ℝ) →L[ℝ] ℝ :=
  (∑ j : Fin r, if j.val < i.val then ContinuousLinearMap.proj j else 0) +
    (if cube then (3 : ℝ) else 1) • ContinuousLinearMap.proj i

theorem restoredRosserGateForm_apply {r : ℕ} (i : Fin r) (cube : Bool) (x : Fin r → ℝ) :
    restoredRosserGateForm i cube x =
      (∑ j : Fin r, if j.val < i.val then x j else 0) +
        (if cube then (3 : ℝ) else 1) * x i := by
  cases cube <;> simp [restoredRosserGateForm, apply_ite]
  all_goals
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp

theorem restoredRosserGateForm_ne_zero {r : ℕ} (i : Fin r) (cube : Bool) :
    restoredRosserGateForm i cube ≠ 0 := by
  intro h
  have hh := congrArg (fun f : (Fin r → ℝ) →L[ℝ] ℝ => f (fun _ => 1)) h
  rw [restoredRosserGateForm_apply] at hh
  have hs : 0 ≤ ∑ j : Fin r, (if j.val < i.val then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  have hc : (0 : ℝ) < if cube then 3 else 1 := by cases cube <;> norm_num
  change (∑ j : Fin r, if j.val < i.val then (1 : ℝ) else 0) +
    (if cube then (3 : ℝ) else 1) * 1 = 0 at hh
  linarith

private theorem restored_prefix_sum {r : ℕ} (x : Fin r → ℝ) (k : ℕ) (hk : k ≤ r) :
    (∑ j : Fin r, if j.val < k then x j else 0) = ((List.ofFn x).take k).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k < r := by omega
      have hj : k < (List.ofFn x).length := by simpa using hk'
      rw [List.sum_take_succ _ _ hj, ← ih (by omega)]
      have he (j : Fin r) :
          (if j.val < k + 1 then x j else 0) =
            (if j.val < k then x j else 0) + (if j = ⟨k, hk'⟩ then x j else 0) := by
        by_cases h : j.val = k
        · have hfin : j = ⟨k, hk'⟩ := Fin.ext h
          simp [hfin]
        · have hfin : j ≠ ⟨k, hk'⟩ := fun hf => h (congrArg Fin.val hf)
          by_cases hjk : j.val < k
          · simp [hjk, show j.val < k + 1 by omega, hfin]
          · simp [hjk, show ¬ j.val < k + 1 by omega, hfin]
      simp_rw [he]
      rw [Finset.sum_add_distrib]
      simp

private theorem restored_gate_product_prefix {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    restoredRosserGateForm i false x = ((List.ofFn x).take (i.val + 1)).sum := by
  rw [restoredRosserGateForm_apply, restored_prefix_sum x i.val i.isLt.le,
    List.sum_take_succ _ _ (by simp)]
  simp

private theorem restored_gate_cube_prefix {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    restoredRosserGateForm i true x = ((List.ofFn x).take i.val).sum + 3 * x i := by
  rw [restoredRosserGateForm_apply, restored_prefix_sum x i.val i.isLt.le]
  simp

private theorem restored_physicalWord_drop (N : ℕ) (pre : List ℕ) (k : ℕ) :
    physicalWord N (pre.drop k) = (physicalWord N pre).take (pre.length - k) := by
  simp only [physicalWord, List.reverse_drop, List.map_take]

private theorem restored_headCube_drop (N : ℕ) (pre : List ℕ) (k : ℕ) :
    restoredHeadCubeLog N (pre.drop k) =
      (physicalWord N (pre.drop (k + 1))).sum + 3 * coordinate N (pre.getD k 0) := by
  induction k generalizing pre with
  | zero => cases pre <;> simp [restoredHeadCubeLog, physicalWord, coordinate]
  | succ k ih =>
      cases pre with
      | nil => simp [restoredHeadCubeLog, physicalWord, coordinate]
      | cons p pre => simpa using ih pre

/-- The finite affine coordinates are exactly the two literal log gates
of each canonical chronological prefix. -/
theorem restored_gate_history_prefix
    {N r : ℕ} (pre : List ℕ) (hlen : pre.length = r) (k : ℕ) (hk : k < r) :
    let i : Fin r := ⟨r - 1 - k, by omega⟩
    let x := primeHistoryLogCoordinates (N : ℝ) r pre
    restoredRosserGateForm i false x = (physicalWord N (pre.drop k)).sum ∧
      restoredRosserGateForm i true x = restoredHeadCubeLog N (pre.drop k) := by
  let i : Fin r := ⟨r - 1 - k, by omega⟩
  let x := primeHistoryLogCoordinates (N : ℝ) r pre
  change restoredRosserGateForm i false x = (physicalWord N (pre.drop k)).sum ∧
    restoredRosserGateForm i true x = restoredHeadCubeLog N (pre.drop k)
  have hi₁ : i.val + 1 = r - k := by dsimp [i]; omega
  have hi₂ : i.val = r - (k + 1) := by dsimp [i]; omega
  have hi₃ : r - 1 - i.val = k := by dsimp [i]; omega
  have hword : List.ofFn x = physicalWord N pre := by
    change List.ofFn ((coordinate N) ∘ primeHistoryTuple r pre) = _
    rw [← List.map_ofFn, primeHistoryTuple_ofFn hlen]
    rfl
  have hxi : x i = coordinate N (pre.getD k 0) := by
    simp only [x, primeHistoryLogCoordinates, primeHistoryTuple_eq_getD hlen, hi₃, coordinate]
  constructor
  · rw [restored_gate_product_prefix, hword, hi₁]
    exact congrArg List.sum (by simpa only [hlen] using (restored_physicalWord_drop N pre k).symm)
  · rw [restored_gate_cube_prefix, hword, hi₂, restored_headCube_drop, hxi]
    congr 1
    exact congrArg List.sum (by simpa only [hlen] using
      (restored_physicalWord_drop N pre (k + 1)).symm)

abbrev RestoredRosserWallIndex (r : ℕ) (caps : Finset ℝ) :=
  Fin r × Bool × {c : ℝ // c ∈ caps}

private def restoredRosserWallEnum (r : ℕ) (caps : Finset ℝ) :=
  Fintype.equivFin (RestoredRosserWallIndex r caps)

/-- Finite complete product/cube wall family at the actual frozen caps. -/
def restoredRosserForms (r : ℕ) (caps : Finset ℝ) :
    Fin (Fintype.card (RestoredRosserWallIndex r caps)) → (Fin r → ℝ) →L[ℝ] ℝ :=
  fun j =>
    let w := (restoredRosserWallEnum r caps).symm j
    restoredRosserGateForm w.1 w.2.1

def restoredRosserHeights (r : ℕ) (caps : Finset ℝ) :
    Fin (Fintype.card (RestoredRosserWallIndex r caps)) → ℝ :=
  fun j => ((restoredRosserWallEnum r caps).symm j).2.2.val

theorem restoredRosserForms_ne_zero (r : ℕ) (caps : Finset ℝ)
    (j : Fin (Fintype.card (RestoredRosserWallIndex r caps))) :
    restoredRosserForms r caps j ≠ 0 :=
  restoredRosserGateForm_ne_zero _ _

/-- Being outside the displayed finite affine family supplies every
product and inherited cube margin used by the complete Rosser predicate. -/
theorem restored_log_walls_of_not_mem
    {N r : ℕ} (caps : Finset ℝ) (pre : List ℕ) (hlen : pre.length = r) (delta : ℝ)
    (haway : primeHistoryLogCoordinates (N : ℝ) r pre ∉
      primeAffineWallStrip (restoredRosserForms r caps) (restoredRosserHeights r caps) delta) :
    ∀ c ∈ caps, ∀ k, k < pre.length →
      delta < |(physicalWord N (pre.drop k)).sum - c| ∧
        delta < |restoredHeadCubeLog N (pre.drop k) - c| := by
  intro c hc k hk
  have hkr : k < r := by simpa only [hlen] using hk
  let i : Fin r := ⟨r - 1 - k, by omega⟩
  have hh (cube : Bool) : delta <
      |restoredRosserGateForm i cube (primeHistoryLogCoordinates (N : ℝ) r pre) - c| := by
    by_contra hn
    apply haway
    let w : RestoredRosserWallIndex r caps := (i, cube, ⟨c, hc⟩)
    refine ⟨restoredRosserWallEnum r caps w, ?_⟩
    simpa only [restoredRosserForms, restoredRosserHeights,
      Equiv.symm_apply_apply, w] using le_of_not_gt hn
  obtain ⟨hp, hq⟩ := restored_gate_history_prefix (N := N) pre hlen k hkr
  change restoredRosserGateForm i false (primeHistoryLogCoordinates (N : ℝ) r pre) =
    (physicalWord N (pre.drop k)).sum at hp
  change restoredRosserGateForm i true (primeHistoryLogCoordinates (N : ℝ) r pre) =
    restoredHeadCubeLog N (pre.drop k) at hq
  have hpAway := hh false
  have hqAway := hh true
  rw [hp] at hpAway
  rw [hq] at hqAway
  exact ⟨hpAway, hqAway⟩

private theorem restored_validSelection_append_singleton
    (policy : Bool → List ℕ → Bool) (q : ℕ) (chosen : List ℕ) :
    ∀ (pre : List ℕ) (positive : Bool), positive = evenListLength pre →
      (FirstExitValidSelection policy pre positive (chosen ++ [q]) ↔
        FirstExitValidSelection policy pre positive chosen ∧
          policy (evenListLength (q :: chosen.reverse ++ pre))
            (q :: chosen.reverse ++ pre) = true) := by
  induction chosen with
  | nil =>
      intro pre positive hsign
      simp [FirstExitValidSelection, hsign, evenListLength]
  | cons p ps ih =>
      intro pre positive hsign
      have hsign' : (!positive) = evenListLength (p :: pre) := by rw [hsign]; rfl
      simp only [List.cons_append, FirstExitValidSelection,
        ih (p :: pre) (!positive) hsign', List.reverse_cons,
        List.append_assoc, List.nil_append, and_assoc]

private theorem restored_validSelection_reverse_cons_iff
    (policy : Bool → List ℕ → Bool) (q : ℕ) (pre : List ℕ) :
    FirstExitValidSelection policy [] true (q :: pre).reverse ↔
      FirstExitValidSelection policy [] true pre.reverse ∧
        policy (evenListLength (q :: pre)) (q :: pre) = true := by
  simpa only [List.reverse_cons, List.reverse_reverse, List.append_nil] using
    restored_validSelection_append_singleton policy q pre.reverse [] true rfl

private theorem restored_validSelection_history_congr
    (policy : Bool → List ℕ → Bool) (pre post : List ℕ)
    (hlen : pre.length = post.length)
    (htests : ∀ k, k < pre.length →
      policy (evenListLength (pre.drop k)) (pre.drop k) =
        policy (evenListLength (post.drop k)) (post.drop k)) :
    FirstExitValidSelection policy [] true pre.reverse ↔
      FirstExitValidSelection policy [] true post.reverse := by
  induction pre generalizing post with
  | nil =>
      have hp : post = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      subst post
      rfl
  | cons p pre ih =>
      cases post with
      | nil => simp at hlen
      | cons q post =>
          rw [restored_validSelection_reverse_cons_iff,
            restored_validSelection_reverse_cons_iff]
          apply and_congr
          · apply ih post (by simpa using hlen)
            intro k hk
            simpa using htests (k + 1) (by simpa using Nat.succ_lt_succ hk)
          · have hh := htests 0 (by simp)
            simp only [List.drop_zero] at hh
            rw [hh]

private theorem restored_evenListLength_eq_decide_even (pre : List ℕ) :
    evenListLength pre = decide (Even pre.length) := by
  induction pre with
  | nil => simp [evenListLength]
  | cons p pre ih =>
      simp only [evenListLength, ih, List.length_cons, Nat.even_add_one, decide_not]

/-- Every prefix at or beyond rank four uses exactly the final history's
rank-four ancestor; no later suffix can reselect a level. -/
theorem restored_ancestor_drop (pre : List ℕ) (k : ℕ)
    (hlen : 4 ≤ (pre.drop k).length) :
    rosserAncestor 4 (pre.drop k) = rosserAncestor 4 pre := by
  simp only [List.length_drop] at hlen
  simp only [rosserAncestor, List.length_drop, List.drop_drop]
  congr 1
  omega

/-- Literal restored histories are stable. The old decisions are needed
at every chronological prefix; the actual pick and level are compared
only at the common rank-four ancestor when the history reaches rank four.
Full Rosser gates are supplied by
the concrete finite product/cube wall family, not by a free equality of
retention predicates. -/
theorem restored_valid_history_stable_of_finite_walls
    {N r : ℕ} (hN : 1 < (N : ℝ))
    (old pick : List ℕ → Bool) (Q : List ℕ → ℝ) (caps : Finset ℝ)
    (pre post : List ℕ) (hlenPre : pre.length = r) (hlenPost : post.length = r)
    (hposPre : ∀ p ∈ pre, 0 < p) (hposPost : ∀ p ∈ post, 0 < p)
    (hsortPre : pre.Pairwise (· < ·)) (hsortPost : post.Pairwise (· < ·))
    (tau delta : ℝ) (htau : 0 ≤ tau) (hwidth : ((r : ℝ) + 3) * tau ≤ delta)
    (hxy : ∀ i, |primeHistoryLogCoordinates (N : ℝ) r pre i -
      primeHistoryLogCoordinates (N : ℝ) r post i| ≤ tau)
    (hOld : ∀ k, k ≤ r → old (pre.drop k) = old (post.drop k))
    (hPick : 4 ≤ r → pick (rosserAncestor 4 pre) = pick (rosserAncestor 4 post))
    (hQ : 4 ≤ r → Q (rosserAncestor 4 pre) = Q (rosserAncestor 4 post))
    (hLevels : 4 ≤ r → restoreFlag old pick (rosserAncestor 4 pre) = true →
      ∃ c ∈ caps, Q (rosserAncestor 4 pre) = (N : ℝ) ^ c)
    (haway : primeHistoryLogCoordinates (N : ℝ) r pre ∉
      primeAffineWallStrip (restoredRosserForms r caps) (restoredRosserHeights r caps) delta) :
    FirstExitValidSelection (evenFirstExitPolicy (restoredStartRetain old pick Q))
      [] true pre.reverse ↔
    FirstExitValidSelection (evenFirstExitPolicy (restoredStartRetain old pick Q))
      [] true post.reverse := by
  have hclose := restored_history_close_of_coordinates pre post hlenPre hlenPost tau hxy
  have hwalls := restored_log_walls_of_not_mem caps pre hlenPre delta haway
  apply restored_validSelection_history_congr _ pre post (hlenPre.trans hlenPost.symm)
  intro k hk
  have hkr : k ≤ r := by rw [hlenPre] at hk; omega
  have hlen : (pre.drop k).length = (post.drop k).length := by
    simp only [List.length_drop, hlenPre, hlenPost]
  have hsign : evenListLength (pre.drop k) = evenListLength (post.drop k) := by
    simp only [restored_evenListLength_eq_decide_even, hlen]
  simp only [evenFirstExitPolicy, hsign]
  cases hs : evenListLength (post.drop k) with
  | false => simp
  | true =>
      simp only [Bool.not_true, Bool.false_or]
      unfold restoredStartRetain
      by_cases hfour : 4 ≤ (pre.drop k).length
      · have hfourPost : 4 ≤ (post.drop k).length := by simpa only [hlen] using hfour
        have hrFour : 4 ≤ r := by
          simp only [List.length_drop, hlenPre] at hfour
          omega
        have hPickHere := hPick hrFour
        have hQHere := hQ hrFour
        have hOldAncestor : old (rosserAncestor 4 pre) = old (rosserAncestor 4 post) := by
          simpa only [rosserAncestor, hlenPre, hlenPost] using hOld (r - 4) (Nat.sub_le r 4)
        have hflag : restoreFlag old pick (rosserAncestor 4 pre) =
            restoreFlag old pick (rosserAncestor 4 post) := by
          simp only [restoreFlag, hOldAncestor, hPickHere]
        rw [if_pos hfour, if_pos hfourPost]
        have haPre := restored_ancestor_drop pre k hfour
        have haPost := restored_ancestor_drop post k hfourPost
        unfold restoreContinuation
        rw [haPre, haPost]
        by_cases hf : restoreFlag old pick (rosserAncestor 4 pre) = true
        · have hfPost : restoreFlag old pick (rosserAncestor 4 post) = true := by
            rw [← hflag]; exact hf
          rw [if_pos hf, if_pos hfPost]
          simp only [frozenParityRosserPolicy, ancestorFrozenPolicy,
            haPre, haPost, ← hQHere, ordinaryParityRosserPolicy, if_true,
            evenFirstExitPolicy, Bool.not_true, Bool.false_or]
          obtain ⟨c, hc, hlevel⟩ := hLevels hrFour hf
          rw [hlevel]
          have hfull := restored_full_lower_stable_of_log_walls hN c tau delta htau hwidth
            (pre.drop k) (post.drop k) (restored_forall₂_drop hclose k)
            (by simp only [List.length_drop, hlenPre]; omega)
            (fun p hp => hposPre p (List.mem_of_mem_drop hp))
            (fun p hp => hposPost p (List.mem_of_mem_drop hp))
            (hsortPre.sublist (List.drop_sublist k pre))
            (hsortPost.sublist (List.drop_sublist k post))
            (hwalls c hc k hk).1
            (by
              intro j hj
              have hj' : k + j < pre.length := by
                simp only [List.length_drop] at hj
                omega
              simpa only [List.drop_drop, Nat.add_comm] using (hwalls c hc (k + j) hj').2)
          exact congrArg (fun p : Prop => decide p) (propext hfull)
        · have hfPost : ¬ restoreFlag old pick (rosserAncestor 4 post) = true := by
            rw [← hflag]; exact hf
          rw [if_neg hf, if_neg hfPost]
          simpa only [evenFirstExitPolicy, Bool.not_true, Bool.false_or] using hOld k hkr
      · have hfourPost : ¬ 4 ≤ (post.drop k).length := by simpa only [hlen] using hfour
        rw [if_neg hfour, if_neg hfourPost]
        exact hOld k hkr

/-- The raw support is identified with the valid selection along its
unique actual canonical history, for the literal restored policy. -/
theorem restored_raw_support_iff_canonical_validSelection
    (old pick : List ℕ → Bool) (Q : List ℕ → ℝ)
    (N cap : ℕ) (w z : ℝ) (d : ℕ) :
    d ∈ rawSupport (restoredStartRetain old pick Q) N cap w z ↔
      d ∈ «universe» N cap w z ∧
        FirstExitValidSelection (evenFirstExitPolicy (restoredStartRetain old pick Q))
          [] true d.primeFactorsList.reverse := by
  constructor
  · intro hd
    have hU := rawSupport_subset_universe (restoredStartRetain old pick Q) N cap w z hd
    obtain ⟨chosen, hsub, hvalid, hprod⟩ :=
      (mem_firstExitRetainedModuli_iff_validSelection
        (evenFirstExitPolicy (restoredStartRetain old pick Q))
        (roughPrimeUniverse N cap w z) d).mp hd
    have hc := actual_chosen_eq_canonical N cap w z chosen hsub hprod
    exact ⟨hU, hc ▸ hvalid⟩
  · rintro ⟨hU, hvalid⟩
    obtain ⟨hsub, hprod⟩ := canonical_subword_of_universe N cap w z hU
    exact (mem_firstExitRetainedModuli_iff_validSelection
      (evenFirstExitPolicy (restoredStartRetain old pick Q))
      (roughPrimeUniverse N cap w z) d).mpr ⟨_, hsub, hvalid, hprod⟩

/-- The finite-wall stability conclusion consumed by a mixed-fibre
argument. Both divisors belong to the same complete actual carrier.
Primality, strict history order, and canonical support are derived here. -/
theorem restored_raw_support_stable_of_finite_walls
    {N cap r d e : ℕ} (hN : 1 < (N : ℝ))
    (old pick : List ℕ → Bool) (Q : List ℕ → ℝ) (caps : Finset ℝ) (w z tau delta : ℝ)
    (htau : 0 ≤ tau) (hwidth : ((r : ℝ) + 3) * tau ≤ delta)
    (hd : d ∈ «universe» N cap w z) (he : e ∈ «universe» N cap w z)
    (hlenD : d.primeFactorsList.length = r) (hlenE : e.primeFactorsList.length = r)
    (hxy : ∀ i, |primeHistoryLogCoordinates (N : ℝ) r d.primeFactorsList i -
      primeHistoryLogCoordinates (N : ℝ) r e.primeFactorsList i| ≤ tau)
    (hOld : ∀ k, k ≤ r →
      old (d.primeFactorsList.drop k) = old (e.primeFactorsList.drop k))
    (hPick : 4 ≤ r → pick (rosserAncestor 4 d.primeFactorsList) =
      pick (rosserAncestor 4 e.primeFactorsList))
    (hQ : 4 ≤ r → Q (rosserAncestor 4 d.primeFactorsList) = Q (rosserAncestor 4 e.primeFactorsList))
    (hLevels : 4 ≤ r → restoreFlag old pick (rosserAncestor 4 d.primeFactorsList) = true →
      ∃ c ∈ caps, Q (rosserAncestor 4 d.primeFactorsList) = (N : ℝ) ^ c)
    (haway : primeHistoryLogCoordinates (N : ℝ) r d.primeFactorsList ∉
      primeAffineWallStrip (restoredRosserForms r caps) (restoredRosserHeights r caps) delta) :
    (d ∈ rawSupport (restoredStartRetain old pick Q) N cap w z ↔
      e ∈ rawSupport (restoredStartRetain old pick Q) N cap w z) := by
  obtain ⟨hsubD, _⟩ := canonical_subword_of_universe N cap w z hd
  obtain ⟨hsubE, _⟩ := canonical_subword_of_universe N cap w z he
  have hpD : ∀ p ∈ d.primeFactorsList, 0 < p := by
    intro p hp
    exact (mem_roughPrimeUniverse_prime (hsubD.subset (List.mem_reverse.mpr hp))).pos
  have hpE : ∀ p ∈ e.primeFactorsList, 0 < p := by
    intro p hp
    exact (mem_roughPrimeUniverse_prime (hsubE.subset (List.mem_reverse.mpr hp))).pos
  have hsD : d.primeFactorsList.Pairwise (· < ·) := by
    simpa only [List.pairwise_reverse] using
      (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsubD
  have hsE : e.primeFactorsList.Pairwise (· < ·) := by
    simpa only [List.pairwise_reverse] using
      (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsubE
  rw [restored_raw_support_iff_canonical_validSelection,
    restored_raw_support_iff_canonical_validSelection]
  simp only [hd, he, true_and]
  exact restored_valid_history_stable_of_finite_walls hN old pick Q caps
    d.primeFactorsList e.primeFactorsList hlenD hlenE hpD hpE hsD hsE
    tau delta htau hwidth hxy hOld hPick hQ hLevels haway

end
end ImbalancedChen.P5OriginalStartsCommonBetaCount
