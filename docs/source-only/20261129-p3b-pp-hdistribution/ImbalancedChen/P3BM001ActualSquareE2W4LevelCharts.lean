import ImbalancedChen.P3BM001ActualSquareE2W4PacketMass

/-! The actual beta image occupies the original two level charts.
The shared endpoint belongs to the upper chart, and both scales meet
the level-mean hypothesis of the classical packet return. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset

theorem f041SignedDyadicBetaCarrier_actual_level_charts
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (H : ℝ) (p : F041W4Block) (Y : ℝ) (negative : Bool) (hS : 0 < S) :
    let Zlo : ℝ := (S:ℝ)^2
    let Zhi : ℝ := 2*Zlo
    let lo := f041SignedDyadicBetaCarrier a k S i y H p Y Zlo negative
    let hi := f041SignedDyadicBetaCarrier a k S i y H p Y Zhi negative
    1 ≤ Zlo ∧ 1 ≤ Zhi ∧ Disjoint lo hi ∧
      lo ∪ hi = (f041BetaImage a k S i y H p).filter (fun q =>
        q.1 ≠ 0 ∧ (if negative then q.1 < 0 else 0 < q.1) ∧
        Y ≤ (q.1.natAbs:ℝ) ∧ (q.1.natAbs:ℝ) < 2*Y ∧
        Nat.Coprime a.residue.natAbs q.2) := by
  intro Zlo Zhi lo hi
  have hSone : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hZlo : 1 ≤ Zlo := by
    dsimp only [Zlo]
    exact one_le_pow₀ hSone
  have hZhi : 1 ≤ Zhi := by
    change (1:ℝ) ≤ 2*Zlo
    linarith
  have hlevel {q : F041BetaKey} (hq : q ∈ f041BetaImage a k S i y H p) :
      Zlo ≤ (q.2:ℝ) ∧ (q.2:ℝ) < 2*Zhi := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    have hl := mem_product.mp hv
    have hr := mem_product.mp hl.2
    have hs₁ := mem_Ico.mp (mem_inter.mp (mem_product.mp hr.1).1).2
    have hs₂ := mem_Ico.mp (mem_inter.mp (mem_product.mp hl.1).1).2
    have h₁lo : (S:ℝ) ≤ v.2.1.1 := by exact_mod_cast hs₁.1
    have h₂lo : (S:ℝ) ≤ v.1.1 := by exact_mod_cast hs₂.1
    have h₁hi : (v.2.1.1:ℝ) < 2*(S:ℝ) := by exact_mod_cast hs₁.2
    have h₂hi : (v.1.1:ℝ) < 2*(S:ℝ) := by exact_mod_cast hs₂.2
    have h₂pos : 0 < (v.1.1:ℝ) := by linarith
    rw [f041BetaKey, Nat.cast_mul]
    constructor
    · change (S:ℝ)^2 ≤ _
      rw [pow_two]
      exact mul_le_mul h₁lo h₂lo (by positivity) (by linarith)
    · calc
        (v.2.1.1:ℝ)*(v.1.1:ℝ) < (2*(S:ℝ))*(v.1.1:ℝ) :=
          mul_lt_mul_of_pos_right h₁hi h₂pos
        _ < (2*(S:ℝ))*(2*(S:ℝ)) :=
          mul_lt_mul_of_pos_left h₂hi (by positivity)
        _ = 2*Zhi := by dsimp only [Zhi, Zlo]; ring
  refine ⟨hZlo, hZhi, disjoint_left.mpr ?_, ?_⟩
  · intro q hqlo hqhi
    obtain ⟨_, _, _, _, _, _, hlo, _⟩ := mem_filter.mp hqlo
    obtain ⟨_, _, _, _, _, hhi, _, _⟩ := mem_filter.mp hqhi
    exact (not_lt_of_ge hhi) (show (q.2:ℝ) < Zhi from hlo)
  · ext q
    change (q ∈ f041SignedDyadicBetaCarrier a k S i y H p Y Zlo negative ∪
      f041SignedDyadicBetaCarrier a k S i y H p Y Zhi negative) ↔ _
    simp only [mem_union, f041SignedDyadicBetaCarrier, mem_filter]
    constructor
    · rintro (⟨hq, hq0, hsign, hylo, hyhi, _, _, hcop⟩ |
        ⟨hq, hq0, hsign, hylo, hyhi, _, _, hcop⟩)
      · exact ⟨hq, hq0, hsign, hylo, hyhi, hcop⟩
      · exact ⟨hq, hq0, hsign, hylo, hyhi, hcop⟩
    · rintro ⟨hq, hq0, hsign, hylo, hyhi, hcop⟩
      obtain ⟨hzlo, hzhi⟩ := hlevel hq
      by_cases hz : (q.2:ℝ) < Zhi
      · exact Or.inl ⟨hq, hq0, hsign, hylo, hyhi, hzlo, hz, hcop⟩
      · exact Or.inr ⟨hq, hq0, hsign, hylo, hyhi, le_of_not_gt hz, hzhi, hcop⟩

end
end ImbalancedChen.Part3.M001
