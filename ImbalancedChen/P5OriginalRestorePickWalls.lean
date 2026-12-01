import ImbalancedChen.P5OriginalRestoreLevelCeiling
import ImbalancedChen.AffinePrimeWallReserve

/-! F075: local constancy of the literal source-bank selection.
The walls use the existing m800 box and clipping forms, exact qA0/qA1
bounds, and the full sourceBank. Descendants use the actual fourth
ancestor and its unchanged winningCode level.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators
open P5OriginalStartsCommonBetaCount

/-- The fourth ancestor in the processing-order coordinate tuple. -/
def sourcePickProject {r : ℕ} (hr : 4 ≤ r) :
    (Fin r → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (i.castLE hr))

@[simp] theorem sourcePickProject_apply {r : ℕ} (hr : 4 ≤ r)
    (x : Fin r → ℝ) (i : Fin 4) :
    sourcePickProject hr x i = x (i.castLE hr) := rfl

theorem sourcePickProject_surjective {r : ℕ} (hr : 4 ≤ r) :
    Function.Surjective (sourcePickProject hr) := by
  intro t
  let x : Fin r → ℝ := fun i => if h : i.val < 4 then t ⟨i.val, h⟩ else 0
  refine ⟨x, ?_⟩
  funext i
  simp [x, i.isLt]

/-- Each actual row has the eight coordinate faces and the two literal
slanted clipping faces already defined by `m800Forms`. -/
abbrev SourcePickWallIndex := ↥sourceBank × Fin 10

def sourcePickWallEnum := Fintype.equivFin SourcePickWallIndex

def sourcePickForms {r : ℕ} (hr : 4 ≤ r) :
    Fin (Fintype.card SourcePickWallIndex) → (Fin r → ℝ) →L[ℝ] ℝ :=
  fun j => (m800Forms ((sourcePickWallEnum.symm j).2)).comp (sourcePickProject hr)

def sourcePickHeights : Fin (Fintype.card SourcePickWallIndex) → ℝ :=
  fun j =>
    let box := (sourcePickWallEnum.symm j).1.val
    m800Bounds box (qA0 box : ℝ) (qA1 box : ℝ) ((sourcePickWallEnum.symm j).2)

/-- Lifting to the full tuple does not turn any real face into a
degenerate wall: the first-four-coordinate projection is surjective. -/
theorem sourcePickForms_ne_zero {r : ℕ} (hr : 4 ≤ r)
    (j : Fin (Fintype.card SourcePickWallIndex)) : sourcePickForms hr j ≠ 0 := by
  intro h
  apply m800Forms_ne_zero ((sourcePickWallEnum.symm j).2)
  ext t
  obtain ⟨x, hx⟩ := sourcePickProject_surjective hr t
  have hh := congrArg (fun F : (Fin r → ℝ) →L[ℝ] ℝ => F x) h
  simpa only [sourcePickForms, ContinuousLinearMap.comp_apply, hx, zero_apply] using hh

/-- The source slanted form is `t₀+t₁+t₂+3*t₃`, hence has the exact
coordinatewise displacement bound `6*tau`. -/
theorem sourceOwnCube_close (x y : Fin 4 → ℝ) (tau : ℝ)
    (hxy : ∀ i, |x i - y i| ≤ tau) :
    |primeTupleOwnCubeForm (k := 3) x - primeTupleOwnCubeForm (k := 3) y| ≤
      6 * tau := by
  have h0 := abs_le.mp (hxy 0)
  have h1 := abs_le.mp (hxy 1)
  have h2 := abs_le.mp (hxy 2)
  have h3 := abs_le.mp (hxy 3)
  change |((∑ i : Fin 4, x i) + 2 * x 3) -
    ((∑ i : Fin 4, y i) + 2 * y 3)| ≤ 6 * tau
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  apply abs_le.mpr
  constructor <;> linarith

/-- One uniform displacement bound for every literal m800 gate. -/
theorem m800Forms_close (x y : Fin 4 → ℝ) (tau : ℝ) (htau : 0 ≤ tau)
    (hxy : ∀ i, |x i - y i| ≤ tau) :
    ∀ j : Fin 10, |m800Forms j x - m800Forms j y| ≤ 6 * tau := by
  have hcoord (i : Fin 4) : |x i - y i| ≤ 6 * tau :=
    (hxy i).trans (by linarith)
  have hcube := sourceOwnCube_close x y tau hxy
  change ∀ j : Fin (4 + (4 + 2)), |m800Forms j x - m800Forms j y| ≤ 6 * tau
  unfold m800Forms primeIcoBoxGateForms
  rw [Fin.forall_fin_add (m := 4) (n := 4 + 2)]
  simp only [Fin.append_left, Fin.append_right,
    Fin.forall_fin_add (m := 4) (n := 2), neg_apply, ContinuousLinearMap.proj_apply]
  refine ⟨?_, hcoord, ?_⟩
  · intro i
    simpa only [neg_sub_neg, abs_sub_comm] using hcoord i
  · intro j
    fin_cases j
    · change |-(primeOwnCubeLinearForm 3 x) - -(primeOwnCubeLinearForm 3 y)| ≤ 6 * tau
      rw [neg_sub_neg, abs_sub_comm]
      simpa only [primeOwnCubeLinearForm_apply] using hcube
    · simpa [m800ClipForms] using hcube

private theorem sourceGate_lt_stable (x y c delta : ℝ)
    (hxy : |x - y| ≤ delta) (haway : delta < |x - c|) :
    (x < c ↔ y < c) := by
  have h := abs_le.mp hxy
  by_cases hx : x < c
  · rw [abs_of_neg (sub_neg.mpr hx)] at haway
    have hy : y < c := by linarith
    exact iff_of_true hx hy
  · have hx' : c ≤ x := le_of_not_gt hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx')] at haway
    have hy : c < y := by linarith
    exact iff_of_false hx (not_lt_of_ge hy.le)

/-- Strict box and slanted-gate ownership is stable on both sides of
every face, including points outside the selected region. -/
theorem m800Region_stable_of_close
    (box : RestoreBox) (a0 a1 tau delta : ℝ) (x y : Fin 4 → ℝ)
    (htau : 0 ≤ tau) (hxy : ∀ i, |x i - y i| ≤ tau)
    (hwidth : 6 * tau ≤ delta)
    (haway : ∀ j : Fin 10, delta < |m800Forms j x - m800Bounds box a0 a1 j|) :
    (x ∈ m800Region box a0 a1 ↔ y ∈ m800Region box a0 a1) := by
  have hg (j : Fin 10) := sourceGate_lt_stable
    (m800Forms j x) (m800Forms j y) (m800Bounds box a0 a1 j) delta
    ((m800Forms_close x y tau htau hxy j).trans hwidth) (haway j)
  change (∀ j, m800Forms j x < m800Bounds box a0 a1 j) ↔
    (∀ j, m800Forms j y < m800Bounds box a0 a1 j)
  exact ⟨fun hx j => (hg j).mp (hx j), fun hy j => (hg j).mpr (hy j)⟩

/-- Avoiding the finite enumerated family gives the exact ten gate
separations for every row of the literal source bank. -/
theorem sourcePick_away_of_not_wall {r : ℕ} (hr : 4 ≤ r)
    (x : Fin r → ℝ) (delta : ℝ)
    (haway : x ∉ primeAffineWallStrip (sourcePickForms hr) sourcePickHeights delta) :
    ∀ box ∈ sourceBank, ∀ j : Fin 10,
      delta < |m800Forms j (sourcePickProject hr x) -
        m800Bounds box (qA0 box : ℝ) (qA1 box : ℝ) j| := by
  intro box hb j
  by_contra hn
  apply haway
  refine ⟨sourcePickWallEnum (⟨box, hb⟩, j), ?_⟩
  simpa only [sourcePickForms, sourcePickHeights, Equiv.symm_apply_apply,
    ContinuousLinearMap.comp_apply] using le_of_not_gt hn

/-- The same source row is selected after a coordinatewise perturbation
of a full rank-r tuple whenever its fourth ancestor avoids the walls. -/
theorem sourceBank_regions_stable {r : ℕ} (hr : 4 ≤ r)
    (x y : Fin r → ℝ) (tau delta : ℝ)
    (htau : 0 ≤ tau) (hxy : ∀ i, |x i - y i| ≤ tau)
    (hwidth : 6 * tau ≤ delta)
    (haway : x ∉ primeAffineWallStrip (sourcePickForms hr) sourcePickHeights delta) :
    ∀ box ∈ sourceBank,
      (sourcePickProject hr x ∈ m800Region box (qA0 box : ℝ) (qA1 box : ℝ) ↔
       sourcePickProject hr y ∈ m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) := by
  intro box hb
  exact m800Region_stable_of_close box (qA0 box : ℝ) (qA1 box : ℝ)
    tau delta (sourcePickProject hr x) (sourcePickProject hr y) htau
    (fun i => hxy (i.castLE hr)) hwidth
    (sourcePick_away_of_not_wall hr x delta haway box hb)

/-- The continuous projection agrees with the actual reverse-stored
rank-four ancestor, without any sorting or tuple substitution. -/
theorem sourcePickProject_history {r : ℕ} (hr : 4 ≤ r) (N : ℕ)
    (pre : List ℕ) (hlen : pre.length = r) :
    primeHistoryLogCoordinates (N : ℝ) 4 (rosserAncestor 4 pre) =
      sourcePickProject hr (primeHistoryLogCoordinates (N : ℝ) r pre) := by
  exact primeHistoryLogCoordinates_eq_historicalPrefixProject (N : ℝ) hr hlen

/-- Actual `slabPick` is stable simultaneously for every source row.
The hypotheses are on the full equal-rank histories; the selected point
is exactly their fourth ancestor. -/
theorem sourceBank_ancestor_picks_stable {r : ℕ} (hr : 4 ≤ r)
    (N : ℕ) (pre post : List ℕ) (hlenPre : pre.length = r) (hlenPost : post.length = r)
    (tau delta : ℝ) (htau : 0 ≤ tau)
    (hxy : ∀ i,
      |primeHistoryLogCoordinates (N : ℝ) r pre i -
        primeHistoryLogCoordinates (N : ℝ) r post i| ≤ tau)
    (hwidth : 6 * tau ≤ delta)
    (haway : primeHistoryLogCoordinates (N : ℝ) r pre ∉
      primeAffineWallStrip (sourcePickForms hr) sourcePickHeights delta) :
    ∀ box ∈ sourceBank,
      slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) (rosserAncestor 4 pre) =
      slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) (rosserAncestor 4 post) := by
  intro box hb
  have hreg := sourceBank_regions_stable hr
    (primeHistoryLogCoordinates (N : ℝ) r pre)
    (primeHistoryLogCoordinates (N : ℝ) r post)
    tau delta htau hxy hwidth haway box hb
  unfold slabPick
  rw [sourcePickProject_history hr N pre hlenPre,
    sourcePickProject_history hr N post hlenPost, hreg]

/-- Equal actual row decisions freeze both the family selection and the
literal `winningCode` power level used by the restored continuation. -/
theorem sourceBank_pick_level_eq_of_picks
    (N : ℕ) (pre post : List ℕ)
    (hp : ∀ box ∈ sourceBank,
      slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) pre =
      slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) post) :
    restoreFamilyPick sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))) pre =
    restoreFamilyPick sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))) post ∧
    restoreFamilyLevel sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)) pre =
    restoreFamilyLevel sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)) post := by
  constructor
  · have he :
        (∃ box ∈ sourceBank,
          slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) pre = true) ↔
        (∃ box ∈ sourceBank,
          slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) post = true) := by
      constructor
      · rintro ⟨box, hb, hs⟩
        exact ⟨box, hb, (hp box hb).symm.trans hs⟩
      · rintro ⟨box, hb, hs⟩
        exact ⟨box, hb, (hp box hb).trans hs⟩
    simp only [restoreFamilyPick, he]
  · unfold restoreFamilyLevel
    apply Finset.sum_congr rfl
    intro box hb
    dsimp only
    simp only [hp box hb]

/-- The finite exponent set consists exactly of the literal selected
mask caps of the actual source bank. -/
def sourceBankCaps : Finset ℝ :=
  sourceBank.image (fun box => (qCap box (winningCode box) : ℝ))

/-- An actual family pick supplies one actual selected box.  Its unique
region ownership identifies the family level with that box's own
`winningCode` power, including the original source buffer. -/
theorem sourceBank_level_range_of_familyPick
    (N : ℕ) (pre : List ℕ)
    (hp : restoreFamilyPick sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))) pre = true) :
    ∃ c ∈ sourceBankCaps,
      restoreFamilyLevel sourceBank
        (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
        (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)) pre =
          (N : ℝ) ^ c := by
  have hs : ∃ box ∈ sourceBank,
      slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) pre = true := by
    simpa only [restoreFamilyPick, decide_eq_true_eq] using hp
  obtain ⟨box, hb, hbox⟩ := hs
  refine ⟨(qCap box (winningCode box) : ℝ), ?_,
    sourceBank_restoreFamilyLevel_eq_of_pick N pre box hb hbox⟩
  exact Finset.mem_image.mpr ⟨box, hb, rfl⟩

/-- The level-range premise of the restored path stability theorem is
discharged for the actual source policy at any selected history, and
hence also at its literal fourth ancestor. -/
theorem sourceBank_level_range_of_restoreFlag
    (N : ℕ) (old : List ℕ → Bool) (pre : List ℕ)
    (hf : restoreFlag old
      (restoreFamilyPick sourceBank
        (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))) pre = true) :
    ∃ c ∈ sourceBankCaps,
      restoreFamilyLevel sourceBank
        (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
        (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)) pre =
          (N : ℝ) ^ c := by
  apply sourceBank_level_range_of_familyPick N pre
  simp only [restoreFlag, Bool.and_eq_true] at hf
  exact hf.1

/-- The family pick and exact selected level at the fourth ancestor are
stable off the fixed source-bank affine walls. -/
theorem sourceBank_ancestor_pick_level_stable {r : ℕ} (hr : 4 ≤ r)
    (N : ℕ) (pre post : List ℕ) (hlenPre : pre.length = r) (hlenPost : post.length = r)
    (tau delta : ℝ) (htau : 0 ≤ tau)
    (hxy : ∀ i,
      |primeHistoryLogCoordinates (N : ℝ) r pre i -
        primeHistoryLogCoordinates (N : ℝ) r post i| ≤ tau)
    (hwidth : 6 * tau ≤ delta)
    (haway : primeHistoryLogCoordinates (N : ℝ) r pre ∉
      primeAffineWallStrip (sourcePickForms hr) sourcePickHeights delta) :
    restoreFamilyPick sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (rosserAncestor 4 pre) =
    restoreFamilyPick sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (rosserAncestor 4 post) ∧
    restoreFamilyLevel sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ))
      (rosserAncestor 4 pre) =
    restoreFamilyLevel sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ))
      (rosserAncestor 4 post) := by
  exact sourceBank_pick_level_eq_of_picks N (rosserAncestor 4 pre) (rosserAncestor 4 post)
    (sourceBank_ancestor_picks_stable hr N pre post hlenPre hlenPost
      tau delta htau hxy hwidth haway)

/-- The existing actual-prime reserve applies directly to the lifted
literal source-bank walls; the chosen width precedes the target scale. -/
theorem exists_sourceBank_pick_wall_mass_lt {r : ℕ} (hr : 4 ≤ r) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (eta : ℝ) (heta : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      actualPrimeAffineWallStripMass N (fun _ : Fin r => a) (fun _ => b)
        (sourcePickForms hr) sourcePickHeights delta < eta := by
  exact exists_actualPrimeAffineWallStrip_mass_lt ha hab
    (sourcePickForms hr) sourcePickHeights (sourcePickForms_ne_zero hr) eta heta

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
