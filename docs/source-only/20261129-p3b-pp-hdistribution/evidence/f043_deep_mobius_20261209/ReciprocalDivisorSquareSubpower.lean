import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTauPointwise

/-!
F043 adapter for the actual ordinary divisor count.
Reuses the pinned goldbach-lean dependency at commit
09b97db5764ade1246bfb77206baa1b124760958:
  fouvryTau_two
  fouvryTau_sq_le
  fouvryTau_le_const_rpow
No PaperLib import, no toolchain upgrade, no new analytic assumption.
-/


namespace ImbalancedChen.Part3
noncomputable section
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The square of the ordinary divisor count has a fixed-order subpower
bound. The order-four Fouvry divisor function majorizes the square exactly. -/
theorem reciprocal_divisor_card_sq_le_const_rpow
    {ε : ℝ} (hε : 0 < ε) (L : ℕ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      (L.divisors.card : ℝ)^2 ≤ C * (L : ℝ)^ε := by
  obtain ⟨C, hC, hTau⟩ :=
    fouvryTau_le_const_rpow (k := 4) (by norm_num) hε
  refine ⟨C, hC, ?_⟩
  have hsq : fouvryTau 2 L ^ 2 ≤ fouvryTau 4 L := by
    simpa using fouvryTau_sq_le 2 L
  have hdiv : (L.divisors.card : ℝ)^2 ≤ (fouvryTau 4 L : ℝ) := by
    rw [← fouvryTau_two]
    exact_mod_cast hsq
  exact hdiv.trans (hTau L hL)

end
end ImbalancedChen.Part3

#print axioms ImbalancedChen.Part3.reciprocal_divisor_card_sq_le_const_rpow
