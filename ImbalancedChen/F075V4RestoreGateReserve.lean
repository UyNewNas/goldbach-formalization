import ImbalancedChen.P5OriginalRestoreLevelCeiling
import ImbalancedChen.P5OriginalLockedF072F074

/-!
F075: uniform reserves on the literal restored source bank. The clipped
region itself is not shrunk. The reserve is on the old history, checked
square gates, restored cap and the two already-buffered slanted bounds.
No assertion of a positive distance to every open box face is made.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor
open P5OriginalStartsCommonBetaCount

private theorem f075_finset_positive_floor {ι : Type*} (J : Finset ι)
    (f : ι → ℝ) (hf : ∀ j ∈ J, 0 < f j) :
    ∃ d : ℝ, 0 < d ∧ ∀ j ∈ J, d ≤ f j := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert j J hj ih =>
    obtain ⟨d, hd, hJ⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min d (f j), lt_min hd (hf j (Finset.mem_insert_self _ _)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hJ i hi)

/-- The exact source bank has a reserve on each of its two finite
square-gate families; the actual winning mask is unchanged. -/
theorem exists_f075_restore_square_margin :
    ∃ d : ℝ, 0 < d ∧
      ∀ box ∈ sourceBank,
        (∀ j : Fin 4,
          (∑ i ∈ Finset.univ.filter (fun i => i < j), m800Hi box i) +
            2 * m800Hi box j + d ≤ restoreCap box) ∧
        (∀ j : Fin 4, j ∉ qMask (winningCode box) →
          (∑ i ∈ qMask (winningCode box), m800Hi box i) +
            (∑ i ∈ Finset.univ.filter
              (fun i => i < j ∧ i ∉ qMask (winningCode box)), m800Hi box i) +
              2 * m800Hi box j + d ≤ restoreCap box) := by
  classical
  let J := sourceBank.product (Finset.univ : Finset (Fin 4))
  let K := J.filter (fun p => p.2 ∉ qMask (winningCode p.1))
  let f := fun p : RestoreBox × Fin 4 => restoreCap p.1 -
    ((∑ i ∈ Finset.univ.filter (fun i => i < p.2), m800Hi p.1 i) +
      2 * m800Hi p.1 p.2)
  let g := fun p : RestoreBox × Fin 4 => restoreCap p.1 -
    ((∑ i ∈ qMask (winningCode p.1), m800Hi p.1 i) +
      (∑ i ∈ Finset.univ.filter
        (fun i => i < p.2 ∧ i ∉ qMask (winningCode p.1)), m800Hi p.1 i) +
      2 * m800Hi p.1 p.2)
  have hf : ∀ p ∈ J, 0 < f p := by
    intro p hp
    obtain ⟨_, _, _, _, _, hfull, _, _, _⟩ :=
      sourceBank_row p.1 (Finset.mem_product.mp hp).1
    exact sub_pos.mpr (hfull p.2)
  have hg : ∀ p ∈ K, 0 < g p := by
    intro p hp
    obtain ⟨hJ, hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, _, _, _, _, hsel, _, _⟩ :=
      sourceBank_row p.1 (Finset.mem_product.mp hJ).1
    exact sub_pos.mpr (hsel p.2 hn)
  obtain ⟨df, hdf, hf'⟩ := f075_finset_positive_floor J f hf
  obtain ⟨dg, hdg, hg'⟩ := f075_finset_positive_floor K g hg
  refine ⟨min df dg, lt_min hdf hdg, ?_⟩
  intro box hb
  constructor
  · intro j
    have h := (min_le_left df dg).trans
      (hf' (box,j) (Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩))
    dsimp [f] at h
    linarith only [h]
  · intro j hj
    have h := (min_le_right df dg).trans
      (hg' (box,j) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩, hj⟩))
    dsimp [g] at h
    linarith only [h]

/-- Same-history restored reserve. The slanted endpoint margins are
measured against the actual envelope and winning cap, NOT against the
open clipping endpoints themselves. -/
def F075RestoreGateReserve (rho d : ℝ) : Prop :=
  ∀ box ∈ sourceBank,
    m800Hi box 0 + 3*m800Hi box 1 + d ≤ baselineCap rho ∧
    (∀ j : Fin 4,
      (∑ i ∈ Finset.univ.filter (fun i => i < j), m800Hi box i) +
        2*m800Hi box j + d ≤ restoreCap box) ∧
    (∀ j : Fin 4, j ∉ qMask (winningCode box) →
      (∑ i ∈ qMask (winningCode box), m800Hi box i) +
      (∑ i ∈ Finset.univ.filter
        (fun i => i < j ∧ i ∉ qMask (winningCode box)), m800Hi box i) +
        2*m800Hi box j + d ≤ restoreCap box) ∧
    m800U3 box + d ≤ (qA0 box : ℝ) ∧
    (qA1 box : ℝ) + d ≤ restoreCap box ∧
    restoreCap box + d ≤ topCap

theorem f075_restoreGateReserve_mono {rho a b : ℝ} (hab : a ≤ b)
    (h : F075RestoreGateReserve rho b) :
    F075RestoreGateReserve rho a := by
  intro box hb
  obtain ⟨hh,hf,hs,hlo,hhi,hcap⟩ := h box hb
  exact ⟨by linarith only [hh,hab], fun j => by linarith only [hf j,hab],
    fun j hj => by linarith only [hs j hj,hab],
    by linarith only [hlo,hab], by linarith only [hhi,hab],
    by linarith only [hcap,hab]⟩

/-- A reserve at the chosen rho, without choosing a second restoration
policy. The strict history is supplied by taking rho below the already
established common source-bank history ceiling. -/
theorem exists_f075_restore_gate_reserve (rho rhoH : ℝ)
    (hrho : rho < rhoH)
    (hhist : ∀ box ∈ sourceBank,
      m800Hi box 0 + 3*m800Hi box 1 ≤ baselineCap rhoH) :
    ∃ d : ℝ, 0 < d ∧ F075RestoreGateReserve rho d := by
  obtain ⟨ds, hds, hs⟩ := exists_f075_restore_square_margin
  let d := min (rhoH-rho) (min ds ((13977600 : ℝ)⁻¹))
  have hd : 0 < d := lt_min (sub_pos.mpr hrho) (lt_min hds (by positivity))
  have dh : d ≤ rhoH-rho := min_le_left _ _
  have df : d ≤ ds := (min_le_right _ _).trans (min_le_left _ _)
  have db : d ≤ (13977600 : ℝ)⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, hd, ?_⟩
  intro box hb
  obtain ⟨hf,hsel⟩ := hs box hb
  obtain ⟨_,_,_,_,_,_,_,hlo,hhi⟩ := sourceBank_row box hb
  have hhist' := hhist box hb
  unfold baselineCap at hhist' ⊢
  have hcap := restoreCap_le_topCap_sub_buffer box
  change (qA1 box : ℝ) ≤ restoreCap box - (13977600 : ℝ)⁻¹ at hhi
  exact ⟨by linarith only [hhist',dh],
    fun j => by linarith only [hf j,df],
    fun j hj => by linarith only [hsel j hj,df],
    by linarith only [hlo,db], by linarith only [hhi,db],
    by linarith only [hcap,db]⟩

/-- The two slanted inequalities hold with the same reserve throughout
the original open slab, without changing its integration domain. -/
theorem f075_restore_slab_cube_reserve {rho d : ℝ}
    (h : F075RestoreGateReserve rho d) (box : RestoreBox)
    (hb : box ∈ sourceBank) (t : Fin 4 → ℝ)
    (ht : t ∈ m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) :
    m800U3 box + d < primeTupleOwnCubeForm (k:=3) t ∧
      primeTupleOwnCubeForm (k:=3) t + d < restoreCap box := by
  obtain ⟨_,_,_,hlo,hhi,_⟩ := h box hb
  obtain ⟨_,ha,hb'⟩ := (mem_m800Region box _ _ t).mp ht
  exact ⟨hlo.trans_lt ha, by linarith only [hhi,hb']⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_restore_square_margin
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_restore_gate_reserve
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_restore_slab_cube_reserve
