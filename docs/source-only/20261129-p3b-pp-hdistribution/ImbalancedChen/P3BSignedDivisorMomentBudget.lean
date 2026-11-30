import ImbalancedChen.P3BShiftedAbsoluteMoment

/-! A divisor-moment bound for the signed complete-product error.
The count, primitive mean, and complete-product diagonal have separate payments. -/

namespace ImbalancedChen.P3BSignedDivisorMomentBudget

noncomputable section
open Classical Finset
open scoped BigOperators
open Part3 Part3.SignedModulusPayment
open P3BShiftedAbsoluteMoment
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem finiteProductSignedError_le_divisor_moments
    (B Q : Finset ℕ) (N Y k : ℕ) (rho c : ℕ → ℂ) {A R : ℝ}
    (hN : 1 ≤ N) (hNY : N ≤ Y) (hk : 1 ≤ k) (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hB : B ⊆ Icc 1 Y) (hQ : Q ⊆ Ioc 0 (Nat.floor R))
    (hRho : ∀ q ∈ Q, ‖rho q‖ ≤ 1)
    (hC : ∀ m ∈ B, ‖c m‖ ≤ A * (fouvryTau k m : ℝ)) :
    let L := 1 + Real.log (Y : ℝ)
    ‖finiteProductSignedError B Q N rho c‖ ≤
      A * (((Y : ℝ) * L ^ (k ^ 2 - 1) + 2 * ((Y : ℝ) * L ^ 3)) / 2) +
      A * ((Y : ℝ) * L ^ (k - 1)) * (1 + Real.log R) ^ 2 +
      A * (fouvryTau k N : ℝ) * R := by
  dsimp only
  let L := 1 + Real.log (Y : ℝ)
  let tau (m : ℕ) : ℝ := fouvryTau k m
  let distTau (m : ℕ) : ℝ := (Nat.dist m N).divisors.card
  have hY : 1 ≤ Y := hN.trans hNY
  have hIcc : Icc 1 Y = Ioc 0 Y := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  have hMoment (s : ℕ) (T : Finset ℕ) (hT : T ⊆ B) :
      (∑ m ∈ T, tau m ^ s) ≤ (Y : ℝ) * L ^ (k ^ s - 1) := by
    calc
      _ ≤ ∑ m ∈ Icc 1 Y, tau m ^ s :=
        sum_le_sum_of_subset_of_nonneg (hT.trans hB) (fun _ _ _ => by dsimp only [tau]; positivity)
      _ ≤ _ := by
        rw [hIcc]
        simpa only [L, tau, Nat.floor_natCast] using
          sum_fouvryTau_pow_le_real hk s (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY)
  have hShift : (∑ m ∈ B.erase N, distTau m ^ 2) ≤ 2 * ((Y : ℝ) * L ^ 3) := by
    have hDist (m : ℕ) (hm : m ∈ B) : Nat.dist m N ≤ Y := by
      have hmY := (mem_Icc.mp (hB hm)).2
      change m - N + (N - m) ≤ Y
      omega
    have hh := sum_dist_divisor_pow_le B N Y 2 hY hDist
    norm_num at hh
    exact hh
  have hOff : (∑ m ∈ B.erase N, ‖c m‖ * distTau m) ≤
      A * (((Y : ℝ) * L ^ (k ^ 2 - 1) + 2 * ((Y : ℝ) * L ^ 3)) / 2) := by
    calc
      _ ≤ ∑ m ∈ B.erase N, A * ((tau m ^ 2 + distTau m ^ 2) / 2) := by
        apply sum_le_sum
        intro m hm
        calc
          _ ≤ (A * tau m) * distTau m :=
            mul_le_mul_of_nonneg_right (hC m (mem_erase.mp hm).2) (Nat.cast_nonneg _)
          _ = A * (tau m * distTau m) := mul_assoc _ _ _
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hA
            nlinarith [sq_nonneg (tau m - distTau m)]
      _ = A * (((∑ m ∈ B.erase N, tau m ^ 2) + ∑ m ∈ B.erase N, distTau m ^ 2) / 2) := by
        rw [← mul_sum, ← sum_div, sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (add_le_add (hMoment 2 _ (erase_subset _ _)) hShift) (by norm_num)) hA
  have hRho' : ∀ q ∈ Q, ‖rho q‖ ≤ (1 : ℝ) * (q.divisors.card : ℝ) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hRho
  obtain ⟨hMod, hAvg⟩ := ProperPowerLogSaving.modulus_masses_le_divisor_moments
    0 Q rho (by norm_num : (0 : ℝ) ≤ 1) hR hQ hRho'
  norm_num at hMod hAvg
  have hMass : (∑ m ∈ B, ‖c m‖) ≤ A * ((Y : ℝ) * L ^ (k - 1)) := by
    calc
      _ ≤ ∑ m ∈ B, A * tau m := sum_le_sum hC
      _ = A * ∑ m ∈ B, tau m := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hMoment 1 B Subset.rfl) hA
  have hMean : (∑ m ∈ B, ‖c m‖ * coprimeMeanMass Q rho m) ≤
      A * ((Y : ℝ) * L ^ (k - 1)) * (1 + Real.log R) ^ 2 := by
    calc
      _ ≤ ∑ m ∈ B, ‖c m‖ * (1 + Real.log R) ^ 2 := sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_left ((coprimeMeanMass_le Q rho m).trans hAvg) (norm_nonneg _)
      _ = (∑ m ∈ B, ‖c m‖) * (1 + Real.log R) ^ 2 := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hMass (sq_nonneg _)
  have hDiag : (if N ∈ B then ‖c N‖ * modulusMass Q rho else 0) ≤ A * tau N * R := by
    split_ifs with hNB
    · exact mul_le_mul (hC N hNB) hMod (modulusMass_nonneg Q rho) (by dsimp only [tau]; positivity)
    · dsimp only [tau]
      positivity
  have hRows := signedError_norm_le_exact B Q N 0 rho c (by norm_num : (0 : ℝ) ≤ 1) hRho'
  simp only [zero_add, pow_one, one_mul] at hRows
  change ‖finiteProductSignedError B Q N rho c‖ ≤ _ at hRows
  exact hRows.trans (add_le_add (add_le_add hOff hMean) hDiag)

end
end ImbalancedChen.P3BSignedDivisorMomentBudget
