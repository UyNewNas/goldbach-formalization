import ImbalancedChen.P2OriginalLowerWComparison
import ImbalancedChen.AffinePrimeWallReserve

/-!
The finite comparisons to genuinely different original cap rows produce
proper affine walls on the three actual prime coordinates. If the whole
box comparison loses a strictly positive W lead, the same point lies in
one of these walls, whose weighted prime mass can be made arbitrarily
small with the mesh fixed before N.
-/

namespace ImbalancedChen.P2OriginalLowerWComparisonWalls

noncomputable section

open Filter
open scoped Classical BigOperators Topology
open P2OriginalLowerAffineTieSelector (AffineBranch)
open P2OriginalLowerWholeBoxBranchSelect (SourceForm gapLower)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff boxOfCode)
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerWNativeBinding (nativeThirdCode)
open P2OriginalLowerWOwnerCandidate (nativeThirdPoint nativeThirdPoint_in_box)
open P2OriginalLowerWComparison (native_gap_lower_bound source_form_third_W_iff_third_slope)
open P2LowerCapPlanIntegerRetention (coordinate)

private abbrev wForm : SourceForm := SourceForm.wSlot 2

private def prefixSlot (i : Fin 3) : Fin 5 := i.castLE (by decide)

/-- The exact competitor wall on the three physical prefix slots. -/
def WCompareWall (c : SourceForm) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 3, ((wForm.affine.slope (prefixSlot i) : ℝ) -
    (c.affine.slope (prefixSlot i) : ℝ)) • ContinuousLinearMap.proj i

/-- The two padded positions supply only a fixed native comparison
constant. -/
def WCompareHeight (S : CompactStart) (c : SourceForm) : ℝ :=
  (c.affine.constant : ℝ) - (wForm.affine.constant : ℝ) +
    ((c.affine.slope 3 : ℝ) + (c.affine.slope 4 : ℝ)) * (startCutoff S.start : ℝ)

private theorem WCompareWall_ne_zero (c : SourceForm) (hc : c ≠ wForm) : WCompareWall c ≠ 0 := by
  intro hz
  let basis : Fin 3 → ℝ := fun i => if i = 2 then 1 else 0
  have hvalue : WCompareWall c basis = 0 := by rw [hz]; rfl
  have hcalc : WCompareWall c basis = -(3 / 8 : ℝ) - c.affine.slope 2 := by
    simp [WCompareWall, basis, Fin.sum_univ_succ, prefixSlot, SourceForm.affine, smul_eq_mul]
  rw [hcalc] at hvalue
  have hre : (c.affine.slope 2 : ℝ) = -(3 / 8 : ℝ) := by linarith
  have hcst : (c.affine.slope 2 : ℝ) = ((-(3 / 8 : ℚ)) : ℝ) := by
    push_cast
    exact hre
  have hq : c.affine.slope 2 = -(3 / 8 : ℚ) := by exact_mod_cast hcst
  exact hc ((source_form_third_W_iff_third_slope c).mp hq)

private theorem WCompareWall_eval (S : CompactStart) (N : ℕ) (p : Fin 3 → ℕ) (c : SourceForm) :
    WCompareWall c (fun i => coordinate N (p i)) - WCompareHeight S c =
      wForm.affine.eval (nativeThirdPoint S N p) - c.affine.eval (nativeThirdPoint S N p) := by
  simp [WCompareWall, WCompareHeight, AffineBranch.eval, nativeThirdPoint,
    Fin.sum_univ_succ, prefixSlot, SourceForm.affine, smul_eq_mul]
  ring

private theorem source_slope_abs_le (c : SourceForm) (i : Fin 5) :
    |(c.affine.slope i : ℝ)| ≤ (3 / 2 : ℝ) := by
  cases c with
  | tentLeft mask => by_cases h : i ∈ mask <;> norm_num [SourceForm.affine, h]
  | tentRight mask => by_cases h : i ∈ mask <;> norm_num [SourceForm.affine, h]
  | wSlot j => by_cases h : i = j <;> norm_num [SourceForm.affine, h]

private theorem W_competitor_slope_displacement (c : SourceForm) :
    (∑ i : Fin 5, |(wForm.affine.slope i : ℝ) - (c.affine.slope i : ℝ)|) ≤ (75 / 8 : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin 5, (15 / 8 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hw : |(wForm.affine.slope i : ℝ)| ≤ (3 / 8 : ℝ) := by
        by_cases h : i = 2 <;> norm_num [wForm, SourceForm.affine, h]
      obtain ⟨hwa, hwb⟩ := abs_le.mp hw
      obtain ⟨hca, hcb⟩ := abs_le.mp (source_slope_abs_le c i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by norm_num

/-- For the finite genuine competitor family, a lost positive W lead
costs arbitrarily small reciprocal-prime mass on the original compact
domain. Identical W rows are already covered by the source tie rule. -/
theorem exists_native_W_comparison_omission_reserve (S : CompactStart) {r : ℕ}
    (competitor : Fin r → SourceForm) (hproper : ∀ j, competitor j ≠ SourceForm.wSlot 2)
    (eta : ℝ) (heta : 0 < eta) :
    let L := fun j => WCompareWall (competitor j)
    let c := fun j => WCompareHeight S (competitor j)
    ∃ delta : ℝ, 0 < delta ∧ ∃ mesh0 N0 : ℕ, 2 ≤ N0 ∧
      (∀ N : ℕ, N0 ≤ N → actualPrimeAffineWallStripMass N
        (fun _ : Fin 3 => (S.epsilon : ℝ)) (fun _ => (startCutoff S.start : ℝ)) L c delta < eta) ∧
      (∀ (mesh N : ℕ), mesh0 ≤ mesh → ∀ p : Fin 3 → ℕ,
        (∀ i, coordinate N (p i) ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ)) →
        let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
        let t := nativeThirdPoint S N p
        (∃ j : Fin r, (competitor j).affine.eval t < wForm.affine.eval t ∧
          gapLower wForm.affine (competitor j).affine (boxOfCode S code) ≤ 0) →
        (fun i : Fin 3 => coordinate N (p i)) ∈ primeAffineWallStrip L c delta) := by
  let L := fun j => WCompareWall (competitor j)
  let c := fun j => WCompareHeight S (competitor j)
  have heps : (0 : ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon : ℝ) < (startCutoff S.start : ℝ) := by exact_mod_cast S.epsilon_lt_start
  obtain ⟨delta, hd, N0, hN0, hmass⟩ := exists_actualPrimeAffineWallStrip_mass_lt heps hab
    L c (fun j => WCompareWall_ne_zero _ (hproper j)) eta heta
  obtain ⟨mesh0, hmesh⟩ := Filter.eventually_atTop.mp
    ((tendsto_logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ)).eventually
      (gt_mem_nhds (show 0 < delta / 10 by positivity)))
  exact ⟨delta, hd, mesh0, N0, hN0, hmass, by
    intro mesh N hm p hp
    dsimp only
    rintro ⟨j, hwin, hfail⟩
    let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
    let t := nativeThirdPoint S N p
    let chi := logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh
    have hchi : chi < delta / 10 := hmesh mesh hm
    have hchi0 : 0 ≤ chi := (logPrimeMeshStep_pos hab mesh).le
    have ht : inBox (boxOfCode S code) t := nativeThirdPoint_in_box S mesh N p hp
    have hlow := native_gap_lower_bound S code wForm.affine (competitor j).affine t ht
    have hnot : (gapLower wForm.affine (competitor j).affine (boxOfCode S code) : ℝ) ≤ 0 := by
      exact_mod_cast hfail
    have hdisp := mul_le_mul_of_nonneg_left (W_competitor_slope_displacement (competitor j)) hchi0
    have hbound : wForm.affine.eval t - (competitor j).affine.eval t ≤ delta := by
      change wForm.affine.eval t - (competitor j).affine.eval t - chi *
        (∑ i : Fin 5, |(wForm.affine.slope i : ℝ) - ((competitor j).affine.slope i : ℝ)|) ≤ _ at hlow
      linarith
    refine ⟨j, ?_⟩
    change |WCompareWall (competitor j) (fun i => coordinate N (p i)) -
      WCompareHeight S (competitor j)| ≤ delta
    rw [WCompareWall_eval]
    exact (abs_of_pos (sub_pos.mpr hwin)).trans_le hbound⟩

end

end ImbalancedChen.P2OriginalLowerWComparisonWalls
