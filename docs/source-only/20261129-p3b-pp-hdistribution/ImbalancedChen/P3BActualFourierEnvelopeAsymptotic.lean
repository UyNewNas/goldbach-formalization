import ImbalancedChen.P3BActualFourierArithmeticEnvelope

/-! Uniform all-frequency cost on linearly bounded complete products with
sublinear moduli. The diagonal uses a pointwise divisor subpower bound. -/

namespace ImbalancedChen.P3BActualFourierEnvelopeAsymptotic

noncomputable section
open Classical Filter Finset Part3
open scoped BigOperators Topology
open P5Z.HBRightClosedDyadicRoles
open P3BActualSmoothFourierInsertion P3BActualFourierArithmeticEnvelope
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem bounded_orders_divisor_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 12 → ∀ N : ℕ, 0 < N →
      (fouvryTau k N : ℝ) ≤ T * (N : ℝ)^δ := by
  have hEach (i : Fin 12) : ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau (i.val + 1) n : ℝ) ≤ E * (n : ℝ)^δ :=
    PolynomialResidueDivisorBound.fouvryTau_le_const_rpow (by omega) hδ
  choose E hE hTau using hEach
  let T := 1 + ∑ i : Fin 12, E i
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => (hE i).le)
  refine ⟨T, hT, fun k hk hk12 n hn => ?_⟩
  let i : Fin 12 := ⟨k - 1, by omega⟩
  have hIndex : i.val + 1 = k := by dsimp only [i]; omega
  have hEi : E i ≤ T := by
    have hsum : E i ≤ ∑ j : Fin 12, E j :=
      single_le_sum (fun j _ => (hE j).le) (mem_univ i)
    dsimp only [T]
    linarith
  rw [← hIndex]
  exact (hTau i n hn).trans (mul_le_mul_of_nonneg_right hEi (by positivity))

theorem eventually_signedModeError_le_linear_log_power
    {C θ : ℝ} (hC : 0 < C) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (K Y : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
        (B Q : Finset ℕ) (rho : ℕ → ℂ) (xi : EuclideanSpace ℝ (Fin 2)),
        N ≤ Y → (Y : ℝ) ≤ C * N → B ⊆ Icc 1 Y →
        Q ⊆ Ioc 0 (Nat.floor ((N : ℝ)^θ)) → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
        ‖finiteProductSignedError B Q N rho (modeBlockMass K N j order pair xi)‖ ≤
          M * (N : ℝ) * (1 + Real.log (N : ℝ))^145 := by
  let δ := (1 - θ) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨T, hT, hTau⟩ := bounded_orders_divisor_subpower hδ
  refine ⟨9 * ((5 / 2 : ℝ) * C + T) * (2 : ℝ)^143, by positivity, ?_⟩
  have hLarge : ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)
  filter_upwards [hLarge, eventually_ge_atTop (1 : ℕ)] with N hCN hN
  intro K Y j order pair B Q rho xi hNY hCY hB hQ hRho
  let L := 1 + Real.log (Y : ℝ)
  let L₀ := 1 + Real.log (N : ℝ)
  let R := (N : ℝ)^θ
  let k := 2 * ((order 0).val + 1) + 2 * ((order 1).val + 1)
  have hk : 1 ≤ k := by dsimp only [k]; omega
  have hk12 : k ≤ 12 := by dsimp only [k]; omega
  have hkSq : k ^ 2 - 1 ≤ 143 := by
    have hp : k ^ 2 ≤ 12 ^ 2 := pow_le_pow_left' hk12 2
    omega
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hY' : (N : ℝ) ≤ Y := by exact_mod_cast hNY
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le hN'
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_natCast_nonneg Y]
  have hL₀ : 1 ≤ L₀ := by dsimp only [L₀]; linarith [Real.log_natCast_nonneg N]
  have hR : 1 ≤ R := Real.one_le_rpow hN' hθ
  have hRN : R ≤ (N : ℝ) := by
    dsimp only [R]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN' hθ1.le
  have hRL : 1 + Real.log R ≤ L := by
    dsimp only [L]
    apply add_le_add_right
    exact Real.log_le_log (zero_lt_one.trans_le hR) (hRN.trans hY')
  have hRLog0 : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
  have hLLe : L ≤ 2 * L₀ := by
    have hYsq : (Y : ℝ) ≤ (N : ℝ)^2 := by
      calc
        _ ≤ C * N := hCY
        _ ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right hCN hNp.le
        _ = _ := by ring
    have hlog := Real.log_le_log (hNp.trans_le hY') hYsq
    rw [Real.log_pow] at hlog
    dsimp only [L, L₀]
    norm_num at hlog
    linarith
  have hYNonneg : 0 ≤ (Y : ℝ) := Nat.cast_nonneg _
  have hOff : ((Y : ℝ) * L ^ (k ^ 2 - 1) + 2 * ((Y : ℝ) * L ^ 3)) / 2 ≤
      (3 / 2 : ℝ) * ((Y : ℝ) * L^143) := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hkSq) hYNonneg
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by norm_num : 3 ≤ 143)) hYNonneg
    linarith
  have hMean : ((Y : ℝ) * L ^ (k - 1)) * (1 + Real.log R)^2 ≤ (Y : ℝ) * L^143 := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hYNonneg
    calc
      _ ≤ L^(k - 1) * L^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRLog0 hRL 2) (by positivity)
      _ = L^(k - 1 + 2) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hL (by omega)
  have hDiag : (fouvryTau k N : ℝ) * R ≤ T * (N : ℝ) := by
    have hExponent : δ + θ ≤ 1 := by dsimp only [δ]; linarith
    have hPower : (N : ℝ)^(δ + θ) ≤ (N : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN' hExponent
    calc
      _ ≤ (T * (N : ℝ)^δ) * R := mul_le_mul_of_nonneg_right (hTau k hk hk12 N (by omega))
        (zero_le_one.trans hR)
      _ = T * (N : ℝ)^(δ + θ) := by dsimp only [R]; rw [mul_assoc, Real.rpow_add hNp]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPower hT.le
  have hYPow : (Y : ℝ) * L^143 ≤ (C * N) * L^143 :=
    mul_le_mul_of_nonneg_right hCY (by positivity)
  have hTPow : T * (N : ℝ) ≤ (T * N) * L^143 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have hPow : L^143 ≤ (2 * L₀)^143 :=
    pow_le_pow_left₀ (zero_le_one.trans hL) hLLe _
  have hA : 0 ≤ 9 * L₀^2 := by positivity
  calc
    _ ≤ (9 * L₀^2) * (((Y : ℝ) * L ^ (k ^ 2 - 1) + 2 * ((Y : ℝ) * L ^ 3)) / 2) +
        (9 * L₀^2) * ((Y : ℝ) * L ^ (k - 1)) * (1 + Real.log R)^2 +
        (9 * L₀^2) * (fouvryTau k N : ℝ) * R :=
      signedModeError_le_divisor_moments K N Y j order pair B Q rho xi hN hNY hR hB hQ hRho
    _ ≤ (9 * L₀^2) * ((3 / 2 : ℝ) * ((Y : ℝ) * L^143) + (Y : ℝ) * L^143 + T * (N : ℝ)) := by
      rw [mul_assoc (9 * L₀^2) ((Y : ℝ) * L^(k - 1)),
        mul_assoc (9 * L₀^2) (fouvryTau k N : ℝ), mul_add, mul_add]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hOff hA)
        (mul_le_mul_of_nonneg_left hMean hA)) (mul_le_mul_of_nonneg_left hDiag hA)
    _ ≤ (9 * L₀^2) * ((((5 / 2 : ℝ) * C + T) * N) * L^143) := by
      apply mul_le_mul_of_nonneg_left _ hA
      calc
        _ ≤ (3 / 2 : ℝ) * ((C * N) * L^143) + (C * N) * L^143 + (T * N) * L^143 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hYPow (by norm_num)) hYPow) hTPow
        _ = _ := by ring
    _ ≤ (9 * L₀^2) * ((((5 / 2 : ℝ) * C + T) * N) * (2 * L₀)^143) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (by positivity)) hA
    _ = _ := by rw [mul_pow]; ring

end
end ImbalancedChen.P3BActualFourierEnvelopeAsymptotic
