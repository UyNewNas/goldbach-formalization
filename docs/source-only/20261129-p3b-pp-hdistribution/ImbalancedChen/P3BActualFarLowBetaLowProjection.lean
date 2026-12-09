import ImbalancedChen.P3BActualFarLowBetaSmallConductor

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily P3BSubhalfHighGlobal
open private conductor_log_power_le from ImbalancedChen.P3BActualTaggedConductorBudget

/-- Exact complementary projections at the same physical modulus. -/
theorem lowDiscrepancy_eq_small_add_band (L R N : ℕ) (d : MediumAtom) (q : ℕ)
    (hLR : L ≤ R) :
    lowDiscrepancy R N d q = lowDiscrepancy L N d q +
      (highDiscrepancy L N d q - highDiscrepancy R N d q) := by
  rw [highDiscrepancy_sub_eq_band L R N d q hLR]
  unfold lowDiscrepancy
  change _ = (∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter (fun χ => χ.conductor ≤ L), χ (N : ZMod q) * bdhAmplitude d.alphaCarrier d.alpha 1 q χ * bdhAmplitude d.betaCarrier d.beta 1 q χ) / (q.totient : ℂ) + (∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter (fun χ => L < χ.conductor ∧ χ.conductor ≤ R), χ (N : ZMod q) * bdhAmplitude d.alphaCarrier d.alpha 1 q χ * bdhAmplitude d.betaCarrier d.beta 1 q χ) / (q.totient : ℂ)
  rw [←add_div]
  congr 1
  simp only [sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro χ _
  by_cases hL : χ.conductor ≤ L
  · have hR : χ.conductor ≤ R := hL.trans hLR
    simp [hL,hR,not_lt.mpr hL]
  · by_cases hR : χ.conductor ≤ R
    · simp [hL,hR,lt_of_not_ge hL]
    · simp [hL,hR]

/-- The complete low-conductor projection of the original beta-truncated
atom, uniformly in the original threshold. Physical moduli retain the
N^(3/5) endpoint. This is the full product, not the moving far slice. -/
theorem eventually_owner_lowBeta_lowProjection_logAccuracy
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ owner ∈ s.ownerBank, ∀ Tbeta : ℝ,
        (∑ q ∈ Icc 1 ⌊(N:ℝ)^(3/5:ℝ)⌋₊,
          ‖lowDiscrepancy ⌊Real.sqrt (N:ℝ)/Real.log (N:ℝ)^((P+2)+2097158)⌋₊
            N (lowBetaAtom (s.ownerAtom owner) Tbeta) q‖) ≤
          C*(N:ℝ)/Real.log (N:ℝ)^(P+2) := by
  let B := (P+2)+2097159
  let E := (P+2)+2097158
  obtain ⟨CS,hCS,hSmall⟩ := eventually_owner_lowBeta_smallConductor P B K hK
    (b:=b) hwidth hζ hκ hgap
  obtain ⟨CB,hCB,hBand⟩ := eventually_owner_lowBeta_logHalfBand (P+2) K hK
    (b:=b) hwidth hζ hζmax hκ hgap
  refine ⟨CS+CB,add_pos hCS hCB,?_⟩
  filter_upwards [hSmall,hBand,eventually_ge_atTop (2:ℕ),eventually_one_le_nat_log,
    conductor_log_power_le (B+E) (show 0 < (1/2:ℝ) by norm_num)]
    with N hSmallN hBandN hN hl1 hPow
  intro s hs owner ho Tbeta
  let l := Real.log (N:ℝ)
  let Q := ⌊(N:ℝ)^(3/5:ℝ)⌋₊
  let L := ⌊l^B⌋₊
  let R := ⌊Real.sqrt (N:ℝ)/l^E⌋₊
  let d := lowBetaAtom (s.ownerAtom owner) Tbeta
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQN : Q ≤ N := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(3/5:ℝ))).trans
      (Real.rpow_le_self_of_one_le hN1 (by norm_num : (3/5:ℝ) ≤ 1))
  have hLR : L ≤ R := by
    apply Nat.floor_mono
    apply (le_div_iff₀ (pow_pos hl E)).mpr
    rw [←pow_add,Real.sqrt_eq_rpow]
    exact hPow
  have hSmall' : (∑ q ∈ Icc 1 Q, ‖lowDiscrepancy L N d q‖) ≤
      CS*(N:ℝ)/l^(P+2) :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQN)
      (fun _ _ _ => norm_nonneg _)).trans (hSmallN s hs owner ho Tbeta)
  have hBand' : (∑ q ∈ Icc 1 Q,
      ‖highDiscrepancy L N d q-highDiscrepancy R N d q‖) ≤ CB*(N:ℝ)/l^(P+2) :=
    hBandN s hs owner ho Tbeta
  change (∑ q ∈ Icc 1 Q, ‖lowDiscrepancy R N d q‖) ≤ _
  calc
    _ ≤ ∑ q ∈ Icc 1 Q,
      (‖lowDiscrepancy L N d q‖+‖highDiscrepancy L N d q-highDiscrepancy R N d q‖) := by
        apply sum_le_sum
        intro q _
        rw [lowDiscrepancy_eq_small_add_band L R N d q hLR]
        exact norm_add_le _ _
    _ ≤ CS*(N:ℝ)/l^(P+2)+CB*(N:ℝ)/l^(P+2) := by
      rw [sum_add_distrib]
      exact add_le_add hSmall' hBand'
    _ = _ := by rw [add_mul,add_div]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
