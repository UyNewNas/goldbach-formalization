import ImbalancedChen.P3BActualCompactSelectedWordMedium

/-! The computed whole-box W partition on the actual retained compact word. -/
namespace ImbalancedChen.P5Z.ActualCompactWWordMedium

noncomputable section
open Classical Filter
open Part3.ActualAttachedRoughFrontier Part3.ActualWFineWordAdapter
open Part3.ActualWFineKeyInitialization
open Part3.ActualWThreeCapacityRun Part3.ActualWResidualCompletion
open Part3.ActualWCloseFullRepair Part3.ActualWCloseSameKeyMonomials
open Part3.ActualWSameKeyMonomials Part3.ActualWSmallThirdAttachment
open ActualCompactWordCoefficient VariableEnvelope
open U1011OriginalFifteenMediumNumericGates (NumericGates innerQuery)
open private cell_word_iff from ImbalancedChen.P3BActualCompactWordCoefficient
open private eventually_inner_query_bounds medium_box_with_small
  from ImbalancedChen.P3BActualCompactLeadingWordMedium
open private fine_key_one wp_one_le from ImbalancedChen.P3BActualCompactSelectedWordMedium

/-- The actual W winner's fixed bins give all four strict local size
tests. Both capacity runs keep the original fine labels and the same
cutoff for the sign-sensitive small factor. -/
theorem eventually_actual_compact_W_word_medium
    {e h mesh epsilon z κ C : ℝ} {m : ℕ}
    (he₀ : 0 < e) (he : e ≤ 1 / 384) (hm : actualExtendedThirdDyadicStep m ≤ e / 32)
    (hmesh₀ : 0 ≤ mesh) (hmesh : mesh ≤ e / 64)
    (hε₀ : 0 ≤ epsilon) (hε : epsilon ≤ e / 128)
    (hz : 0 < z) (hzmax : z ≤ e / 128) (hC : 0 < C)
    (hk₀ : 0 ≤ κ) (hk : κ ≤ (z / 2000) / 200) :
    ∀ᶠ N : ℕ in atTop, ∀ {x U : ℝ} {cap : ℕ},
    1 < x → x ≤ C * N → (N : ℝ) ≤ x ^ (1 + κ) →
    x ^ (2 * z) ≤ U → U ≤ x ^ (1 / 3 + z / 2) →
    ∀ {j : ActualExtendedThirdDyadicLabel m},
    j ∈ actualExtendedThirdCompactCells e h m →
    actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e →
    actualExtendedThirdLeastWinningIndex e m j = 4 →
    ∀ t ∈ actualExtendedThirdPhysicalCell m j,
    ∀ (p labels : Fin 3 → ℕ) (tail rest : List ℕ),
    let input := labels 0 :: labels 1 :: labels 2 :: rest
    mesh * ((input.length : ℝ) + 1) ≤ e / 2 →
    p 0 :: p 1 :: p 2 :: tail ∈ cellWords m N
      (roughPrimeUniverse N cap ((N : ℝ)^epsilon^2) ((N : ℝ)^thirdPrefixRho)) j →
    wordFitsCell e m N j (p 0 :: p 1 :: p 2 :: tail) →
    p 0 :: p 1 :: p 2 :: tail ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) input →
    let key := fun l => (actualPrimeFineLabelIntegerUpper N mesh l : ℝ)
    let out := row4Slots N e mesh m j t (innerQuery x U z) labels rest
    let B₁ := wp key out.left
    let B₂ := wp key out.middle
    let B₃ := (N : ℝ)^epsilon * wp key out.right
    (flatten out).Perm input ∧
      1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧ NumericGates N x U B₁ B₂ B₃ (z / 2000) ∧
      ∀ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) input,
        ∀ a : ℕ,
          let w := (N : ℝ)^epsilon^2
          let L := (N : ℝ)^epsilon
          signAttachedCoefficient ((-1 : ℝ)^ps.length)
            (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) ≠ 0 →
        ∃ ls ms rs,
          ls ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.left ∧
          ms ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.middle ∧
          rs ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.right ∧
          ls.prod * ms.prod * (a * rs.prod) = a * ps.prod ∧
          (ls.prod : ℝ) ≤ B₁ ∧ (ms.prod : ℝ) ≤ B₂ ∧ (a * rs.prod : ℝ) ≤ B₃ := by
  have hzsmall : z ≤ 1 / 128 := by linarith
  filter_upwards [eventually_inner_query_bounds hz hzsmall hC] with N hN
  intro x U cap hx hxN hNx hlo hhi j hj hfull hw t ht p labels tail rest input
    hwidth hword hfit hbox key out B₁ B₂ B₃
  let ps := p 0 :: p 1 :: p 2 :: tail
  let A := innerQuery x U z
  let w := (N : ℝ)^epsilon^2
  let zrough := (N : ℝ)^thirdPrefixRho
  obtain ⟨hA, hAhi⟩ := hN.2 hx hxN hlo hhi
  have hU : 0 < U := (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le hlo
  obtain ⟨hmem, hlen, howned⟩ := Finset.mem_filter.mp hword
  have hsub := List.mem_sublists.mp (List.mem_toFinset.mp hmem)
  have hvalid := (cell_word_iff hN.1 he₀ he (hm.trans (by linarith : e / 32 ≤ e / 2)) hj hword).mpr hfit
  obtain ⟨state, hstate, hstatePrefix⟩ := valid_selection_frontier_witness
    (actualExtendedThirdCompactUpperPolicy e h m N) (fun _ => 1) hsub [] true 1 hvalid
  simp only [List.length_nil, zero_add] at hstate
  simp only [List.append_nil] at hstatePrefix
  have hshape : state.selectedPrefix.reverse = ps := by rw [hstatePrefix, List.reverse_reverse]
  have hsOwned : primeHistoryLogCoordinates (N : ℝ) 3 (rosserAncestor 3 state.selectedPrefix) ∈
      actualExtendedThirdOwnedCell m j := by
    rw [hstatePrefix]
    exact howned
  have hsbox : state.selectedPrefix.reverse ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) input := by
    rwa [hshape]
  have hwidth' : mesh * ((ps.length : ℝ) + 1) ≤ e / 2 := by
    rw [actualPrimeSlotBox_length _ _ _ hbox]
    exact hwidth
  have hdata : (flatten out).Perm input ∧ wp key out.left ≤ A ∧
      Monomials (N : ℝ) (e / 64) A (wp key out.left) (wp key out.middle) (wp key out.right) := by
    by_cases hclose : wInner (t 0) (t 1) (t 2) - v (t 0) ≤ e / 4
    · have hpartition := actual_W_close_complete_atom e h mesh m N cap ps.length hlen w zrough
        (fun _ => 1) state hstate hN.1 he₀ he hmesh₀ hmesh hwidth' hm hj hsOwned hfull ht hw
        hclose p tail hshape (labels 0) (labels 1 :: labels 2 :: rest) hsbox A hA hAhi
      have hmonos := actual_W_close_same_key_monomials e h mesh m N cap ps.length hlen w zrough
        (fun _ => 1) state hstate hN.1 he₀ he hmesh₀ hmesh hwidth' hm hj hsOwned hfull ht hw
        hclose p tail hshape (labels 0) (labels 1 :: labels 2 :: rest) hsbox A hA hAhi
      simpa only [out, row4Slots, if_pos hclose] using
        And.intro hpartition.2.1 (And.intro hmonos.2.1 hmonos.2.2.1)
    · have hgap := lt_of_not_ge hclose
      have hpartition := actual_W_gap_frozen_atom e h mesh m N cap ps.length hlen w zrough
        (fun _ => 1) state hstate hN.1 he₀ he hmesh₀ hmesh hwidth' hm hj hsOwned hfull ht hw
        hgap p labels tail rest hshape hsbox A hA hAhi
      have hmonos := actual_W_gap_same_key_monomials e h mesh m N cap ps.length hlen w zrough
        (fun _ => 1) state hstate hN.1 he₀ he hmesh₀ hmesh hwidth' hm hj hsOwned hfull ht hw
        hgap p labels tail rest hshape hsbox A hA hAhi
      simpa only [out, row4Slots, if_neg hclose] using
        And.intro hpartition.1 (And.intro hmonos.2.1 hmonos.2.2.1)
  obtain ⟨hperm, haA, hmono⟩ := hdata
  have hkey : ∀ l, 1 ≤ key l := fine_key_one hN.1 hmesh₀
  exact ⟨hperm, medium_box_with_small hN.1 he hε₀ hε hx hU hz hzmax hk₀ hk hNx input out hperm
    hA haA (wp_one_le key hkey _) (wp_one_le key hkey _) (wp_one_le key hkey _) hmono⟩
open ActualCompactLeadingWordMedium ActualCompactSelectedWordMedium
open Part3.ActualWGapInitialization
open private compact_word_support from ImbalancedChen.P3BActualCompactLeadingWordMedium

/-- Every occupied box of the aligned compact high-rank word has the
three fixed endpoint groups for the strict local Medium size tests.
The least-winner split is discharged from the real physical cell;
the atom's physical modulus and signed attachment are preserved. -/
theorem eventually_actual_compact_word_medium
    {e h mesh epsilon z κ C : ℝ} {m : ℕ}
    (he₀ : 0 < e) (he : e ≤ 1 / 384) (hm : actualExtendedThirdDyadicStep m ≤ e / 32)
    (hmesh₀ : 0 ≤ mesh) (hmesh : mesh ≤ e / 64)
    (hε₀ : 0 ≤ epsilon) (hε : epsilon ≤ e / 128)
    (hz : 0 < z) (hzmax : z ≤ e / 128) (hC : 0 < C)
    (hk₀ : 0 ≤ κ) (hk : κ ≤ (z / 2000) / 200) :
    ∀ᶠ N : ℕ in atTop, ∀ {x U : ℝ} {cap : ℕ},
    1 < x → x ≤ C * N → (N : ℝ) ≤ x ^ (1 + κ) →
    x ^ (2 * z) ≤ U → U ≤ x ^ (1 / 3 + z / 2) →
    ∀ {j : ActualExtendedThirdDyadicLabel m},
    j ∈ actualExtendedThirdCompactCells e h m →
    ∀ (p labels : Fin 3 → ℕ) (tail rest : List ℕ),
    let input := labels 0 :: labels 1 :: labels 2 :: rest
    mesh * ((input.length : ℝ) + 1) ≤ e / 2 →
    p 0 :: p 1 :: p 2 :: tail ∈ cellWords m N
      (roughPrimeUniverse N cap ((N : ℝ)^epsilon^2) ((N : ℝ)^thirdPrefixRho)) j →
    wordFitsCell e m N j (p 0 :: p 1 :: p 2 :: tail) →
    p 0 :: p 1 :: p 2 :: tail ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) input →
    ∃ out : Bins ℕ,
    let key := fun l => (actualPrimeFineLabelIntegerUpper N mesh l : ℝ)
    let B₁ := wp key out.left
    let B₂ := wp key out.middle
    let B₃ := (N : ℝ)^epsilon * wp key out.right
    (flatten out).Perm input ∧
      1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧ NumericGates N x U B₁ B₂ B₃ (z / 2000) ∧
      ∀ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) input,
        ∀ a : ℕ,
          let w := (N : ℝ)^epsilon^2
          let L := (N : ℝ)^epsilon
          signAttachedCoefficient ((-1 : ℝ)^ps.length)
            (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) ≠ 0 →
        ∃ ls ms rs,
          ls ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.left ∧
          ms ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.middle ∧
          rs ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.right ∧
          ls.prod * ms.prod * (a * rs.prod) = a * ps.prod ∧
          (ls.prod : ℝ) ≤ B₁ ∧ (ms.prod : ℝ) ≤ B₂ ∧ (a * rs.prod : ℝ) ≤ B₃ := by
  have hlead := eventually_actual_compact_leading_word_medium he₀ he hm hmesh₀ hmesh
    hε₀ hε hz hzmax hC hk₀ hk
  have hsel := eventually_actual_compact_selected_word_medium he₀ he hm hmesh₀ hmesh
    hε₀ hε hz hzmax hC hk₀ hk
  have hW := eventually_actual_compact_W_word_medium (h := h) he₀ he hm hmesh₀ hmesh
    hε₀ hε hz hzmax hC hk₀ hk
  filter_upwards [hlead, hsel, hW] with N hlead hsel hW
  intro x U cap hx hxN hNx hUlo hUhi j hj p labels tail rest input hwidth hword hfit hbox
  have hone := hlead (cap := cap) hx hxN hNx hUlo hUhi (j := j)
  by_cases hf : actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e
  · obtain ⟨_, hpt, _⟩ := compact_word_support p tail hword hfit
    have hne : (actualExtendedThirdPhysicalCell m j).Nonempty := ⟨_, hpt⟩
    let t := Classical.choose hne
    have ht : t ∈ actualExtendedThirdPhysicalCell m j := Classical.choose_spec hne
    have hmulti := hsel (cap := cap) hx hxN hNx hUlo hUhi (j := j) hf
    have hmu : actualExtendedThirdDyadicHi m j 0 ≤ mu := by linarith
    rcases actual_full_winner_six_cases (e := e) hne hmu with h0 | h2 | h3 | h4 | h6 | h7
    · exact ⟨_, hone (Or.inr h0) p tail (labels 0) (labels 1 :: labels 2 :: rest) hwidth hword hfit hbox⟩
    · exact ⟨_, hmulti .xy h2 t ht p labels tail rest hwidth hword hfit hbox⟩
    · exact ⟨_, hmulti .xyz h3 t ht p labels tail rest hwidth hword hfit hbox⟩
    · exact ⟨_, hW hx hxN hNx hUlo hUhi hj hf h4 t ht p labels tail rest hwidth hword hfit hbox⟩
    · exact ⟨_, hmulti .xz h6 t ht p labels tail rest hwidth hword hfit hbox⟩
    · exact ⟨_, hmulti .yz h7 t ht p labels tail rest hwidth hword hfit hbox⟩
  · exact ⟨_, hone (Or.inl hf) p tail (labels 0) (labels 1 :: labels 2 :: rest) hwidth hword hfit hbox⟩

end
end ImbalancedChen.P5Z.ActualCompactWWordMedium
