import ImbalancedChen.Part5OriginalU34H430IntegralOrder
import Mathlib.Tactic

/-! Certified open-atom interpretation of the original 200-cell H upper
table. Endpoints are deliberately excluded: at knots the lookup uses the
minimum of adjacent cells. The following exact cell lemma is suitable for
interval-integral proofs modulo measure-zero endpoints. -/

namespace ImbalancedChen.Part5UpperTables

open Set Part5OriginalUpsilon5CausalDictionary

private theorem floorGrid_mono {i j : ℕ} (h : i ≤ j) :
    floorGrid i ≤ floorGrid j := by
  unfold floorGrid
  have hh : (i : ℝ) ≤ j := by exact_mod_cast h
  linarith only [hh]

theorem upperFloor_eq_floorValue_on_open_cell (nums : Fin 200 → ℤ)
    (i : Fin 200) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 5)
    (hc : s ∈ Ioo (floorGrid i.val) (floorGrid (i.val + 1))) :
    upperFloor nums s = floorValue nums i := by
  classical
  unfold upperFloor
  rw [Finset.sum_eq_single (Sum.inl i)]
  · have hmem : s ∈ upperAtomSet (Sum.inl i) := ⟨hs, hc⟩
    simp only [indicator_of_mem hmem, floorAtomValue]
  · intro b _ hne
    have hnot : s ∉ upperAtomSet b := by
      cases b with
      | inl j =>
        have hji : j ≠ i := by
          intro he
          apply hne
          simp [he]
        have hidx : j.val + 1 ≤ i.val ∨ i.val + 1 ≤ j.val := by
          have hidxneq : j.val ≠ i.val := by
            intro h
            exact hji (Fin.ext h)
          omega
        intro hm
        have hcell : s ∈ Ioo (floorGrid j.val) (floorGrid (j.val + 1)) := hm.2
        rcases hidx with hbefore | hafter
        · have hgrid := floorGrid_mono hbefore
          exact (show False by linarith only [hc.1, hcell.2, hgrid])
        · have hgrid := floorGrid_mono hafter
          exact (show False by linarith only [hcell.1, hc.2, hgrid])
      | inr j =>
        have hidx : j.val ≤ i.val ∨ i.val + 1 ≤ j.val := by omega
        intro hm
        have heq : s = floorGrid j.val := by simpa using hm.2
        rcases hidx with hbefore | hafter
        · have hgrid := floorGrid_mono hbefore
          exact (show False by linarith only [hc.1, hgrid, heq])
        · have hgrid := floorGrid_mono hafter
          exact (show False by linarith only [hc.2, hgrid, heq])
    exact indicator_of_notMem hnot _
  · intro hi
    exact (hi (Finset.mem_univ (Sum.inl i))).elim

end ImbalancedChen.Part5UpperTables

