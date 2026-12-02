import ImbalancedChen.P3BM001ActualSquareE2W4PoissonDecomposition
import ImbalancedChen.P3BM001ActualSquareE2W4Diagonal

/-! F041, rapid decay of the discarded modes on occupied W4 blocks.
The cutoff and the coefficient are those of the exact W4 Poisson split.
The ordinate lengths stay explicit in the squared error budget. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041W4Image_geometry from ImbalancedChen.P3BM001ActualSquareE2W4Smooth
open private f041W4Image_scale_cap from ImbalancedChen.P3BM001ActualSquareE2W4Subpower
open private f041SmoothCarrier_card_le from ImbalancedChen.P3BM001ActualSquareE2W4Diagonal
open private signedDyadicBetaCarrier_card_le from ImbalancedChen.P3BM001ActualSquareE2W4PoissonZero

private theorem f041OccupiedPoissonTail_norm_le {η L : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {B : ℕ} {σ κ c₀ : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B σ κ c₀ a) (_hσ : 0 < σ)
      (d R S : ℕ) (i : Fin 3) (p : F041W4Block),
      (actualRoughSupport (f041Z a) a.Q3 ∩ Ico R (2 * R)).Nonempty →
      (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2 * S)).Nonempty →
      p ∈ f041W4OccupiedBlocks a d R S i → ∀ q : F041BetaKey,
      ‖f041BetaKernelPoissonTail a p q (a.scale ^ η)‖ ≤ M * a.scale ^ (-L) := by
  let n := ⌈(L + 6) / η⌉₊
  have hn : L + 6 ≤ η * (n : ℝ) := by
    have hn' : (L + 6) / η ≤ (n : ℝ) := Nat.le_ceil _
    linarith only [(div_le_iff₀ hη).mp hn']
  obtain ⟨K, hK, hTail⟩ := f041BetaKernelPoissonTail_norm_le n
  let M := K * 12800 * (5 / 2 : ℝ) ^ n
  refine ⟨M, by positivity, ?_⟩
  intro B σ κ c₀ a ha hσ d R S i p hR hS hp q
  let x := a.scale
  have hx : 1 ≤ x := by
    change 1 ≤ a.U * a.V
    exact one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let C : ℝ := 2 ^ p.2.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCap : C ≤ 32 * x ^ (3 : ℕ) := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
    obtain ⟨hRcap, hScap⟩ := f041OccupiedRoughBlock_cap a R S hR hS
    have hc := (f041W4Image_scale_cap ha hσ d R S i hRcap hScap w hw).2
    have hRpos : 0 < R := by
      obtain ⟨r, hr⟩ := hR
      have h := (mem_Ico.mp (mem_inter.mp hr).2).2
      omega
    have hSpos : 0 < S := by
      obtain ⟨s, hs⟩ := hS
      have h := (mem_Ico.mp (mem_inter.mp hs).2).2
      omega
    have hw0 := (f041W4Image_geometry a d R S i ha.1 hRpos hSpos w hw).2.1.ne'
    have hlo : 2 ^ w.2.1.log2 ≤ w.2.1 := (Nat.le_log2 hw0).mp le_rfl
    change (2 : ℝ) ^ w.2.1.log2 ≤ _
    exact (show (2 : ℝ) ^ w.2.1.log2 ≤ w.2.1 by exact_mod_cast hlo).trans hc
  have hBank : (∑ c ∈ smoothMajorantCarrier C, (c : ℝ)) ≤ 12800 * x ^ (6 : ℕ) := by
    calc
      _ ≤ ∑ _c ∈ smoothMajorantCarrier C, (5 * C / 2) := by
        apply sum_le_sum
        intro c hc
        exact (show (c : ℝ) ≤ (⌊5 * C / 2⌋₊ : ℝ) by
          exact_mod_cast (mem_Icc.mp hc).2).trans (Nat.floor_le (by positivity))
      _ = ((smoothMajorantCarrier C).card : ℝ) * (5 * C / 2) := by simp
      _ ≤ (5 * C) * (5 * C / 2) :=
        mul_le_mul_of_nonneg_right (f041SmoothCarrier_card_le p.2.1) (by positivity)
      _ = (25 / 2 : ℝ) * C ^ (2 : ℕ) := by ring
      _ ≤ (25 / 2 : ℝ) * (32 * x ^ (3 : ℕ)) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hCap 2) (by norm_num)
      _ = _ := by ring
  let A := 1 + (2 / 5 : ℝ) * x ^ η
  have hA : 0 < A := by dsimp [A]; positivity
  have hDenom : (2 / 5 : ℝ) ^ n * x ^ (L + 6) ≤ A ^ n := by
    calc
      _ ≤ (2 / 5 : ℝ) ^ n * x ^ (η * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hn) (by positivity)
      _ = ((2 / 5 : ℝ) * x ^ η) ^ n := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ η) n, ← Real.rpow_mul hx0.le]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by dsimp [A]; linarith) n
  have hCancel : x ^ (-L) * x ^ (L + 6) = x ^ (6 : ℕ) := by
    rw [← Real.rpow_add hx0, show -L + (L + 6) = (6 : ℝ) by ring]
    exact Real.rpow_natCast x 6
  calc
    _ ≤ K * (∑ c ∈ smoothMajorantCarrier C, (c : ℝ)) / A ^ n :=
      hTail a p q (x ^ η) (by positivity)
    _ ≤ K * (12800 * x ^ (6 : ℕ)) / A ^ n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBank hK.le) (by positivity)
    _ ≤ M * x ^ (-L) := by
      apply (div_le_iff₀ (pow_pos hA n)).mpr
      calc
        _ = (M * x ^ (-L)) * ((2 / 5 : ℝ) ^ n * x ^ (L + 6)) := by
          dsimp only [M]
          rw [show K * 12800 * (5 / 2 : ℝ)^n * x ^ (-L) *
            ((2 / 5 : ℝ)^n * x ^ (L + 6)) =
            K * 12800 * (((5 / 2 : ℝ)^n * (2 / 5 : ℝ)^n) *
              (x ^ (-L) * x ^ (L + 6))) by ring, ← mul_pow, hCancel]
          norm_num
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hDenom (by positivity)

/-- For every fixed cutoff allowance and every requested decay power, the
discarded modes of each occupied physical W4 block contribute a rapidly
decaying squared error against the original signed beta square mass. -/
theorem f041ActualBeta_poissonTail_sq_le_occupied {η L : ℝ} (hη : 0 < η) (_hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {σ κ c₀ : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B σ κ c₀ a) (_hσ : 0 < σ)
      (d k R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
      (p : F041W4Block) (Y Z : ℝ) (negative : Bool),
      (actualRoughSupport (f041Z a) a.Q3 ∩ Ico R (2 * R)).Nonempty →
      (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2 * S)).Nonempty →
      p ∈ f041W4OccupiedBlocks a d R S i → 0 ≤ Y → 1 ≤ Z →
      let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negative
      let β := f041ActualBeta a k S i y p₁ t H p
      ‖∑ q ∈ T, β q * f041BetaKernelPoissonTail a p q (a.scale ^ η)‖ ^ 2 ≤
        K * a.scale ^ (-L) * Y * Z * ∑ q ∈ T, ‖β q‖ ^ 2 := by
  obtain ⟨M, hM, hTail⟩ := f041OccupiedPoissonTail_norm_le (L := L / 2) hη
  refine ⟨4 * M^2, by positivity, ?_⟩
  intro B σ κ c₀ a ha hσ d k R S i y p₁ t H p Y Z negative hR hS hp hY hZ T β
  let W := M * a.scale ^ (-(L / 2))
  have hx : 0 < a.scale :=
    mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWsq : W ^ (2 : ℕ) = M ^ (2 : ℕ) * a.scale ^ (-L) := by
    dsimp only [W]
    rw [mul_pow, ← Real.rpow_natCast (a.scale ^ (-(L / 2))) 2, ← Real.rpow_mul hx.le]
    congr 2
    norm_num
  have hBound : ‖∑ q ∈ T, β q * f041BetaKernelPoissonTail a p q (a.scale ^ η)‖ ≤
      (∑ q ∈ T, ‖β q‖) * W := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro q _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hTail a ha hσ d R S i p hR hS hp q) (norm_nonneg _)
  have hCS : (∑ q ∈ T, ‖β q‖) ^ 2 ≤ (T.card : ℝ) * ∑ q ∈ T, ‖β q‖ ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun q => ‖β q‖)
  have hCard : (T.card : ℝ) ≤ 4 * Y * Z :=
    signedDyadicBetaCarrier_card_le a k S i y H p Y Z negative hY hZ
  calc
    _ ≤ ((∑ q ∈ T, ‖β q‖) * W)^2 := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    _ ≤ ((T.card : ℝ) * ∑ q ∈ T, ‖β q‖ ^ 2) * W ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hCS (sq_nonneg _)
    _ ≤ ((4 * Y * Z) * ∑ q ∈ T, ‖β q‖ ^ 2) * W ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCard (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [hWsq]; ring

end
end ImbalancedChen.Part3.M001
