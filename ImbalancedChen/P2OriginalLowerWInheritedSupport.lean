import ImbalancedChen.P2OriginalLowerWCover
import ImbalancedChen.P2OriginalPostFifthRoughSquares

/-!
The original rank-three W row governs the retained words that finish at
its physical cap. The native trace tests rank four before changing the
cap, and rank five is an odd bypass. For longer words the existing
post-fifth square proof applies at the actual remaining frozen cap.
-/

namespace ImbalancedChen.P2OriginalLowerWInheritedSupport

noncomputable section

open P2PhysicalIncomingPrefixCells (CapPlan)
open P2LowerCapPlanIntegerRetention
open P2LowerIntegerRetainedSupport (run_accepted_incoming)
open P2EnhancedLowerPhysicalNode (SquareGates squareGates_append_iff)
open P2OriginalPostFifthRoughSquares (actual_postfive_suffix_squares run_cap_after_five)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2OriginalLowerWCover (whole_box_W_physical_head_squares)
open P2OriginalLowerSelectedCapConstructor (BranchTable Code)
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalSelectedIntegerPrefixSquares (squareGates_to_integer integerSquareGates_at)
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation

/-- The final retained cap is determined by the actual first two suffix
positions. No position after rank five may freeze a fresh cap. -/
theorem rankthree_final_cap_eq_cut {depth mesh : ℕ} (P : CapPlan depth mesh)
    (a b : ℝ) (H : Trace) (h3 : H.word.length = 3) (xs : List ℝ) :
    (run P a b H xs).cap = (run P a b H (xs.take 2)).cap := by
  by_cases hshort : xs.length ≤ 2
  · rw [List.take_of_length_le hshort]
  · have h5 : 5 ≤ (run P a b H (xs.take 2)).word.length := by
      rw [run_word, List.length_append, List.length_take, h3,
        min_eq_left (show 2 ≤ xs.length by omega)]
    calc
      _ = (run P a b H (xs.take 2 ++ xs.drop 2)).cap := by
        rw [List.take_append_drop]
      _ = (run P a b (run P a b H (xs.take 2)) (xs.drop 2)).cap := by
        rw [run_append]
      _ = _ := run_cap_after_five P a b _ h5 _

/-- A retained continuation at the same frozen rank-three cap supplies
each suffix square, including the untested odd rank five. -/
theorem rankthree_same_cap_suffix_squares {depth mesh : ℕ} (P : CapPlan depth mesh)
    (a b : ℝ) (H : Trace) (h3 : H.word.length = 3) (xs : List ℝ)
    (hsort : xs.Pairwise (· ≥ ·)) (hnonneg : ∀ x ∈ xs, 0 ≤ x)
    (haccepted : (run P a b H xs).accepted = true)
    (hfinal : (run P a b H xs).cap = H.cap) : SquareGates H.cap H.word.sum xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
      let H4 := step P a b H x
      have haccept4 : H4.accepted = true := run_accepted_incoming P a b H4 xs haccepted
      have hadm := ((step_accepted_iff P a b H x).mp haccept4).2
      have hcube : H.word.sum + 3 * x < H.cap := by
        simpa [admission, h3] using hadm
      have hx : 0 ≤ x := hnonneg x (by simp)
      refine ⟨by linarith, ?_⟩
      cases xs with
      | nil => trivial
      | cons y ys =>
          let H5 := step P a b H4 y
          have h5 : H5.word.length = 5 := by
            simp [H5, H4, step, h3]
          have hcap5 : H5.cap = H.cap := by
            rw [rankthree_final_cap_eq_cut P a b H h3 (x :: y :: ys)] at hfinal
            exact hfinal
          have hyx : y ≤ x := (List.pairwise_cons.mp hsort).1 y (by simp)
          have htail := actual_postfive_suffix_squares P a b H5 h5 ys
            ((List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2)
            (fun z hz => hnonneg z (by simp [hz])) haccepted
          have hsum5 : H5.word.sum = H.word.sum + x + y := by
            simp [H5, H4, step, List.sum_append, add_assoc]
          rw [hcap5, hsum5] at htail
          exact ⟨by linarith, htail⟩

/-- Full support of the original integer tuple when the actual retained
compact trace starts at the native W cap and finishes at that same cap.
The signed or rounded coefficient does not change the underlying tuple. -/
theorem retained_same_cap_W_dwell (S : CompactStart) {mesh N : ℕ}
    (table : BranchTable mesh) (rho : ℝ) (hN : 1 < (N : ℝ))
    (code : Code mesh) (e : ℚ) (he : 0 < e) (heSmall : (e : ℝ) ≤ 1 / 64)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh <
      (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (p : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (t : Fin 5 → ℝ)
    (ht : inBox (boxOfCode S code) t)
    (ht0 : t 0 = coordinate N (p 0)) (ht1 : t 1 = coordinate N (p 1))
    (ht2 : t 2 = coordinate N (p 2))
    (tail : List ℕ) (htailPrime : ∀ n ∈ tail, n.Prime) (htailSort : tail.Pairwise (· ≥ ·)) :
    let P := compactPlan S table rho
    let a := (S.epsilon : ℝ)
    let b := (startCutoff S.start : ℝ)
    let seed := baselineCap rho
    let head := [p 0, p 1, p 2]
    (integerTrace P a b seed N head.reverse).cap = (physical S code e : ℝ) →
    (integerTrace P a b seed N (head ++ tail).reverse).cap = (physical S code e : ℝ) →
    retainEven P a b seed N (head ++ tail).reverse = true →
    actualDwellSupport ((N : ℝ) ^ (physical S code e : ℝ)) (head ++ tail) := by
  dsimp only
  intro hheadCap hwholeCap hret
  let P := compactPlan S table rho
  let a := (S.epsilon : ℝ)
  let b := (startCutoff S.start : ℝ)
  let seed := baselineCap rho
  let head := [p 0, p 1, p 2]
  let H := integerTrace P a b seed N head.reverse
  have hHcap : H.cap = (physical S code e : ℝ) := hheadCap
  have hheadWord : H.word = head.map (coordinate N) := by
    simp [H, physicalWord]
  have h3 : H.word.length = 3 := by
    simp [hheadWord, head]
  have htrace : integerTrace P a b seed N (head ++ tail).reverse =
      run P a b H (tail.map (coordinate N)) := by
    simp only [H, integerTrace, physicalWord, List.reverse_reverse, List.map_append, run_append]
  have hsort : (tail.map (coordinate N)).Pairwise (· ≥ ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hi' : i < tail.length := by simpa only [List.length_map] using hi
    have hj' : j < tail.length := by simpa only [List.length_map] using hj
    have hord := (List.pairwise_iff_getElem.mp htailSort) i j hi' hj' hij
    have hpos : (0 : ℝ) < (tail[j] : ℝ) := by
      exact_mod_cast (htailPrime tail[j] (List.getElem_mem hj')).pos
    have hordR : (tail[j] : ℝ) ≤ (tail[i] : ℝ) := by exact_mod_cast hord
    simpa only [List.getElem_map, coordinate] using
      div_le_div_of_nonneg_right (Real.log_le_log hpos hordR) (Real.log_pos hN).le
  have hnonneg : ∀ x ∈ tail.map (coordinate N), 0 ≤ x := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (htailPrime n hn).one_lt.le))
      (Real.log_pos hN).le
  have hfinal : (run P a b H (tail.map (coordinate N))).cap = H.cap := by
    rw [← htrace, hwholeCap, hheadCap]
  have haccept : (run P a b H (tail.map (coordinate N))).accepted = true := by
    rw [← htrace]
    exact hret
  have hsuffix := rankthree_same_cap_suffix_squares P a b H h3 _ hsort hnonneg haccept hfinal
  have hh := whole_box_W_physical_head_squares S code e he heSmall hmesh hW t ht
  rw [ht0, ht1, ht2] at hh
  have hhead : SquareGates (physical S code e : ℝ) 0 (head.map (coordinate N)) := by
    obtain ⟨h0, h1, h2⟩ := hh
    simp only [head, List.map_cons, List.map_nil, SquareGates, zero_add, and_true]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hgates : SquareGates (physical S code e : ℝ) 0 ((head ++ tail).map (coordinate N)) := by
    rw [List.map_append, squareGates_append_iff]
    exact ⟨hhead, by simpa only [hHcap, hheadWord, zero_add] using hsuffix⟩
  have hpositive : ∀ n ∈ head ++ tail, 0 < n := by
    have hfirst : ∀ n ∈ head, 0 < n := by simp [head, (hp 0).pos, (hp 1).pos, (hp 2).pos]
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact hfirst n hn
    · exact (htailPrime n hn).pos
  have hInteger := squareGates_to_integer hN (head ++ tail) hpositive
    (B := 1) (T := 0) (by simp) hgates
  intro i hi
  simpa only [Nat.one_mul, actualNatList_cast_prod] using
    integerSquareGates_at (head ++ tail) hInteger i hi

end

end ImbalancedChen.P2OriginalLowerWInheritedSupport
