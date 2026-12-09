import ImbalancedChen.P3BActualFarLowBetaModeCentering
import ImbalancedChen.P3BActualCenteredDivisorSW

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators

/-- The actual far restriction is removed before applying auxiliary SW.
The price is the absolute near (including exact) product mass, not a new
SW assertion on a moving n-dependent interval. -/
theorem lowBetaFarCentered_weighted_norm_le
    (N q e W : ℕ) (d : MediumAtom) (T E : ℝ)
    (he : 0 < e) (heq : e ∣ q) (hN : N.Coprime q)
    (hE : 0 ≤ E)
    (hSW : ∀ a : ℕ, a.Coprime e →
      ‖d.auxSWError q e a‖ ≤ E * (q.divisors.card : ℝ)) :
    ‖(e.totient : ℂ) * lowBetaFarCentered N q e W d T‖ ≤
      (e.totient : ℝ) * (E * (q.divisors.card : ℝ)) *
        (∑ m ∈ d.betaCarrier, ‖lowBeta d T m‖) +
      ((e.totient : ℝ) + 1) *
        (∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
          ‖d.alpha n‖ * ‖lowBeta d T m‖) := by
  let A (n m : ℕ) : ℂ :=
    if n.Coprime q then d.alpha n * centeredDivisorKernel N (n*m) e else 0
  let F (m : ℕ) : ℂ := ∑ n ∈ d.alphaCarrier with W < Nat.dist (n*m) N, A n m
  let G (m : ℕ) : ℂ := ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W, A n m
  have hphi : (e.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr he).ne'
  have hEq : (e.totient : ℂ) * lowBetaFarCentered N q e W d T =
      ∑ m ∈ d.betaCarrier, if m.Coprime q then F m * lowBeta d T m else 0 := by
    unfold lowBetaFarCentered lowBetaFarCongruence lowBetaFarUnitMass
    rw [mul_sub,mul_div_cancel₀ _ hphi]
    simp only [mul_sum, ← sum_sub_distrib, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    by_cases hm : m.Coprime q
    · rw [if_pos hm]
      unfold F
      rw [sum_mul, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hfar : W < Nat.dist (n*m) N
      · simp only [if_pos hfar]
        by_cases hn : n.Coprime q
        · have hnm := hn.mul_left hm
          have hnm' : (n*m).Coprime q := Nat.coprime_mul_iff_left.mpr ⟨hn,hm⟩
          rw [if_pos hnm']
          unfold A centeredDivisorKernel
          rw [if_pos hn]
          by_cases hmod : Nat.ModEq e (n*m) N
          · rw [if_pos hmod,if_pos ⟨hnm',hmod⟩]
            ring
          · rw [if_neg hmod,if_neg (fun hh => hmod hh.2)]
            ring
        · have hnm : ¬ (n*m).Coprime q := fun h =>
            hn (Nat.coprime_mul_iff_left.mp h).1
          simp [A,hn,hnm]
      · simp [hfar]
    · rw [if_neg hm]
      apply sum_eq_zero
      intro n _
      have hnm : ¬ (n*m).Coprime q := fun h =>
        hm (Nat.coprime_mul_iff_left.mp h).2
      simp [hnm]
  have hSplit (m : ℕ) : F m + G m = ∑ n ∈ d.alphaCarrier, A n m := by
    unfold F G
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h : W < Nat.dist (n*m) N
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  have hK (x : ℕ) : ‖centeredDivisorKernel N x e‖ ≤ (e.totient : ℝ)+1 := by
    unfold centeredDivisorKernel
    refine (norm_sub_le _ _).trans ?_
    split_ifs <;> simp
  have hNear (m : ℕ) : ‖G m‖ ≤ ((e.totient : ℝ)+1) *
      ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W, ‖d.alpha n‖ := by
    unfold G
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro n _
    unfold A
    split_ifs
    · rw [norm_mul,mul_comm ((e.totient : ℝ)+1)]
      exact mul_le_mul_of_nonneg_left (hK (n*m)) (norm_nonneg _)
    · rw [norm_zero]; positivity
  have hFar (m : ℕ) (hm : m.Coprime q) : ‖F m‖ ≤
      (e.totient : ℝ)*(E*(q.divisors.card : ℝ)) +
        ((e.totient : ℝ)+1) *
          ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W, ‖d.alpha n‖ := by
    have hh : F m = (∑ n ∈ d.alphaCarrier, A n m) - G m := by
      rw [← hSplit m,add_sub_cancel_right]
    rw [hh]
    exact (norm_sub_le _ _).trans (add_le_add
      (centeredDivisor_alpha_norm_le d N q e m he heq hN hm E hSW) (hNear m))
  rw [hEq]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro m _
  rw [←sum_mul]
  by_cases hm : m.Coprime q
  · rw [if_pos hm,norm_mul]
    calc
      _ ≤ ((e.totient : ℝ)*(E*(q.divisors.card : ℝ)) +
          ((e.totient : ℝ)+1) *
            ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W, ‖d.alpha n‖) *
              ‖lowBeta d T m‖ := mul_le_mul_of_nonneg_right (hFar m hm) (norm_nonneg _)
      _ = _ := by ring
  · rw [if_neg hm,norm_zero]
    positivity


/-- The actual small-e slice of the centered high-conductor far-low sum.
The cutoff R on f and the physical q unit mask are unchanged. -/
def lowBetaFarSmallDivisor (R S N q W : ℕ) (d : MediumAtom) (T : ℝ) : ℂ :=
  if N.Coprime q then
    (∑ f ∈ q.divisors with R < f,
      ∑ e ∈ f.divisors with e ≤ S, (ArithmeticFunction.moebius (f/e) : ℂ) *
        (e.totient : ℂ) * lowBetaFarCentered N q e W d T) / (q.totient : ℂ)
  else 0

/-- Sum the local SW and near-loss bounds over exactly the retained small
centered divisors. This finite estimate is the input to the original
owner active-pool accounting; it is not yet an eventual mode bound. -/
theorem lowBetaFarSmallDivisor_norm_le
    (R S N q W : ℕ) (d : MediumAtom) (T E : ℝ) (hq : 0 < q)
    (hE : 0 ≤ E)
    (hSW : ∀ e : ℕ, 0 < e → e ∣ q → e ≤ S → ∀ a : ℕ, a.Coprime e →
      ‖d.auxSWError q e a‖ ≤ E * (q.divisors.card : ℝ)) :
    ‖lowBetaFarSmallDivisor R S N q W d T‖ ≤
      (q.divisors.card : ℝ)^2 *
        ((S:ℝ) * (E * (q.divisors.card : ℝ)) *
          (∑ m ∈ d.betaCarrier, ‖lowBeta d T m‖) +
        ((S:ℝ)+1) *
          (∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
            ‖d.alpha n‖ * ‖lowBeta d T m‖)) / (q.totient:ℝ) := by
  let B : ℝ := ∑ m ∈ d.betaCarrier, ‖lowBeta d T m‖
  let A : ℝ := ∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
    ‖d.alpha n‖ * ‖lowBeta d T m‖
  let C : ℝ := (S:ℝ)*(E*(q.divisors.card:ℝ))*B + ((S:ℝ)+1)*A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change _ ≤ (q.divisors.card:ℝ)^2*C/(q.totient:ℝ)
  unfold lowBetaFarSmallDivisor
  by_cases hN : N.Coprime q
  · rw [if_pos hN,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hfbound (f : ℕ) (hf : f ∈ q.divisors.filter (fun f => R < f)) :
        ‖∑ e ∈ f.divisors with e ≤ S, (ArithmeticFunction.moebius (f/e) : ℂ) *
          (e.totient : ℂ) * lowBetaFarCentered N q e W d T‖ ≤
            (q.divisors.card:ℝ)*C := by
      have hfq := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
      calc
        _ ≤ ∑ e ∈ f.divisors with e ≤ S, ‖(ArithmeticFunction.moebius (f/e) : ℂ) *
            (e.totient : ℂ) * lowBetaFarCentered N q e W d T‖ := norm_sum_le _ _
        _ ≤ ∑ e ∈ f.divisors with e ≤ S, C := by
          apply sum_le_sum
          intro e he
          obtain ⟨hed,heS⟩ := mem_filter.mp he
          have hepos := Nat.pos_of_mem_divisors hed
          have heq := (Nat.dvd_of_mem_divisors hed).trans hfq
          have hmu : ‖(ArithmeticFunction.moebius (f/e) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := f/e)
          have heφ : (e.totient:ℝ) ≤ S := by exact_mod_cast (Nat.totient_le e).trans heS
          rw [mul_assoc,norm_mul]
          calc
            _ ≤ 1*‖(e.totient:ℂ)*lowBetaFarCentered N q e W d T‖ :=
              mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
            _ ≤ C := by
              rw [one_mul]
              refine (lowBetaFarCentered_weighted_norm_le N q e W d T E
                hepos heq hN hE (hSW e hepos heq heS)).trans ?_
              change (e.totient:ℝ)*(E*(q.divisors.card:ℝ))*B +
                ((e.totient:ℝ)+1)*A ≤ C
              exact add_le_add
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right heφ (by positivity)) hB)
                (mul_le_mul_of_nonneg_right (add_le_add heφ (le_refl (1:ℝ))) hA)
        _ = ((f.divisors.filter (fun e => e ≤ S)).card:ℝ)*C := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          exact_mod_cast (card_filter_le _ _).trans
            (card_le_card (Nat.divisors_subset_of_dvd hq.ne' hfq))) hC
    calc
      _ ≤ ∑ f ∈ q.divisors with R < f,
        ‖∑ e ∈ f.divisors with e ≤ S, (ArithmeticFunction.moebius (f/e) : ℂ) *
          (e.totient : ℂ) * lowBetaFarCentered N q e W d T‖ := norm_sum_le _ _
      _ ≤ ∑ f ∈ q.divisors with R < f, (q.divisors.card:ℝ)*C :=
        sum_le_sum hfbound
      _ = ((q.divisors.filter (fun f => R < f)).card:ℝ)*((q.divisors.card:ℝ)*C) := by simp
      _ ≤ (q.divisors.card:ℝ)*((q.divisors.card:ℝ)*C) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le q.divisors (fun f => R < f))
          (by positivity)
      _ = _ := by ring
  · rw [if_neg hN,norm_zero]
    positivity

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
