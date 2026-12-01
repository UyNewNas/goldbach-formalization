import ImbalancedChen.P3BCausalRemainingFrontier
import ImbalancedChen.Part3ActualPrefixWinnerComplement
import ImbalancedChen.Part3ActualWGapInitialization

/-! F042 actual compact-cell licences. The transition cell has the
literal baseline infimum, not the full-envelope infimum. Every retained
cell now chooses a fixed selected prefix, selected pair, or genuine W
action, with the complete coarse-cell margin. Reuse the existing six
winner dispatch and whole-cell W/pair estimates. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open Classical Finset Set
open scoped BigOperators
open VariableEnvelope
open Part3.ActualPrefixWinnerComplement Part3.ActualWGapInitialization

/-- This is the missing transition parameter for the literal policy.
In the strip the whole cell has x close to mu, so the baseline
infimum is strictly above one half even after subtracting e. -/
theorem transition_parameter_licence {e : ℝ} {m : ℕ}
    {j : ActualExtendedThirdDyadicLabel m} (he0 : 0 < e) (he : e ≤ 1/384)
    (hmesh : actualExtendedThirdDyadicStep m ≤ e/32)
    (hj : j ∈ actualExtendedThirdRetainedCells e m)
    (htrans : ¬ actualExtendedThirdDyadicHi m j 0 ≤ mu-4*e) :
    let theta := actualExtendedThirdPhysicalGamma e m j-e
    1/2 ≤ theta ∧ theta < 5/8 ∧
      actualExtendedThirdPhysicalLevel e m j+e ≤ theta ∧
      ∀ t ∈ actualExtendedThirdPhysicalCell m j, theta+e ≤ v (t 0) := by
  obtain ⟨hne,hstop⟩ := mem_actualExtendedThirdRetainedCells.mp hj
  have hgamma : actualExtendedThirdPhysicalGamma e m j =
      actualExtendedThirdCellInf m j (actualExtendedThirdRobustBaseBranch 0) := by
    rw [actualExtendedThirdPhysicalGamma,if_neg htrans]
  have hlo : (9/16:ℝ) ≤ actualExtendedThirdPhysicalGamma e m j := by
    rw [hgamma]
    apply le_csInf (hne.image _)
    rintro _ ⟨t,ht,rfl⟩
    have hxlo := (ht.1 0 (mem_univ _)).1
    have hxhi := (ht.1 0 (mem_univ _)).2
    have hwidth := actualExtendedThirdDyadicHi_eq_lo_add_step m j 0
    have hx : mu-4*e-actualExtendedThirdDyadicStep m < t 0 := by
      linarith [lt_of_not_ge htrans]
    have hxr : t 0 ≤ thirdPrefixRho := by linarith
    change (9/16:ℝ) ≤ v (t 0)
    rw [v_eq_min]
    apply le_min
    · unfold A
      norm_num [mu] at hx
      linarith
    · unfold C
      norm_num [thirdPrefixRho] at hxr
      linarith
  obtain ⟨t,ht⟩ := hne
  have hhi : actualExtendedThirdPhysicalGamma e m j ≤ cap := by
    rw [hgamma]
    have hh := actualExtendedThirdCellInf_le
      (continuous_actualExtendedThirdRobustBaseBranch 0) ht
    exact hh.trans (v_le_cap (t 0))
  have hl : actualExtendedThirdPhysicalLevel e m j ≤ actualExtendedThirdPhysicalGamma e m j-2*e := min_le_right _ _
  dsimp only
  refine ⟨by linarith,by unfold cap at hhi; linarith,by linarith,?_⟩
  intro s hs
  rw [hgamma]
  have hh := actualExtendedThirdCellInf_le
    (continuous_actualExtendedThirdRobustBaseBranch 0) hs
  change _ ≤ v (s 0) at hh
  linarith

/-- Fixed parameter for every point of the actual closed coarse cell.
The disjunction is decided at the coarse representative, never by an
individual arithmetic modulus or its discrepancy. Rows 1 and 5 are
eliminated by the existing least-winner result. -/
theorem compact_cell_action_licence {e : ℝ} {m : ℕ}
    {j : ActualExtendedThirdDyadicLabel m} (he0 : 0<e) (he : e ≤ 1/384)
    (hmesh : actualExtendedThirdDyadicStep m ≤ e/32)
    (hj : j ∈ actualExtendedThirdRetainedCells e m)
    (t : Fin 3→ℝ) (ht : t ∈ actualExtendedThirdPhysicalCell m j) :
    ∃ theta : ℝ, 1/2 ≤ theta ∧ theta<5/8 ∧
      actualExtendedThirdPhysicalLevel e m j+e ≤ theta ∧
      ((∃ r : Fin 3, ∀ s ∈ actualExtendedThirdPhysicalCell m j,
          theta+e/4 ≤ v (prefixSum r s)) ∨
       (∃ yz : Bool, ∀ s ∈ actualExtendedThirdPhysicalCell m j,
          (if yz then 2*s 0+s 1+s 2 else s 0+2*s 1+s 2)+e/4 ≤ theta ∧
          theta+e/4 ≤ v (if yz then s 1+s 2 else s 0+s 2)) ∨
       (∀ s ∈ actualExtendedThirdPhysicalCell m j,
          v (s 0)+e/16 ≤ theta ∧ theta+e/16 ≤ wInner (s 0) (s 1) (s 2))) := by
  by_cases hfull : actualExtendedThirdDyadicHi m j 0 ≤ mu-4*e
  · have hmu : actualExtendedThirdDyadicHi m j 0 ≤ mu := by linarith
    have hr := actualExtendedThirdBaseParameter_range he0 he ⟨t,ht⟩ hfull
    have hl := actualExtendedThirdBaseParameter_above_level hfull
    have hprefix (r : Fin 3)
        (hw : actualExtendedThirdLeastWinningIndex e m j =
          Fin.castLE (by decide : 6 ≤ 8) (prefixRow r)) :
        ∀ s ∈ actualExtendedThirdPhysicalCell m j,
          actualExtendedThirdBaseParameter e m j+e/4 ≤ v (prefixSum r s) := by
      intro s hs
      have hp := actualExtendedThirdSelectedBase_pointwise (prefixRow r) hw hs
      have hp' : actualExtendedThirdBaseParameter e m j+e ≤ v (prefixSum r s) := by
        fin_cases r <;> simpa [prefixRow,prefixSum,actualExtendedThirdRobustBaseBranch] using hp
      linarith
    rcases actual_full_winner_six_cases (e:=e) ⟨t,ht⟩ hmu with h0|h2|h3|h4|h6|h7
    · exact ⟨_,hr.1,hr.2,hl,Or.inl ⟨0,hprefix 0 (by simpa [prefixRow] using h0)⟩⟩
    · exact ⟨_,hr.1,hr.2,hl,Or.inl ⟨1,hprefix 1 (by simpa [prefixRow] using h2)⟩⟩
    · exact ⟨_,hr.1,hr.2,hl,Or.inl ⟨2,hprefix 2 (by simpa [prefixRow] using h3)⟩⟩
    · rcases actualExtendedThirdSelectedRescue_wholeCell he0 he hmesh hfull ht false h4
        with ⟨_,hlo,hhi,hlev,hv⟩|⟨_,hlo,hhi,hlev,hw⟩
      · refine ⟨_,hlo,hhi,hlev,Or.inl ⟨0,?_⟩⟩
        intro s hs
        change _ ≤ v (s 0)
        linarith [hv s hs]
      · exact ⟨_,hlo,hhi,hlev,Or.inr (Or.inr hw)⟩
    · obtain ⟨hlo,hhi,hlev,hpair⟩ :=
        actualExtendedThirdSelectedPair_wholeCell he0 he hmesh hfull ht false h6
      exact ⟨_,hlo,hhi,hlev,Or.inr (Or.inl ⟨false,hpair⟩)⟩
    · obtain ⟨hlo,hhi,hlev,hpair⟩ :=
        actualExtendedThirdSelectedPair_wholeCell he0 he hmesh hfull ht true h7
      exact ⟨_,hlo,hhi,hlev,Or.inr (Or.inl ⟨true,hpair⟩)⟩
  · obtain ⟨hlo,hhi,hlev,hv⟩ := transition_parameter_licence he0 he hmesh hj hfull
    refine ⟨_,hlo,hhi,hlev,Or.inl ⟨0,?_⟩⟩
    intro s hs
    change _ ≤ v (s 0)
    linarith [hv s hs]

end
end ImbalancedChen.P3BCausalTailBV
