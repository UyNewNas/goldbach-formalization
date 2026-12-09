import ImbalancedChen.P3BActualFarLowBetaSmallPool

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open private nearWidth_lt from ImbalancedChen.P3BActualHighNearMode

/-- Absolute mass, not the norm of a signed product sum. The original
product coefficient lemma can be used after taking absolute values of
both original rows. -/
theorem lowBeta_near_abs_mass_le (N W : ℕ) (d : MediumAtom) (T : ℝ)
    (hW : W < N)
    (ha : ∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1)
    (hb : ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ)^11) :
    (∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
      ‖d.alpha n‖*‖lowBeta d T m‖) ≤
      ∑ x ∈ Icc (N-W) (N+W), (x.divisors.card:ℝ)^12 := by
  let a : MediumAtom := { d with
    alpha := fun n => (‖d.alpha n‖:ℂ)
    beta := fun m => (‖lowBeta d T m‖:ℂ) }
  have ha' : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1 := by
    intro n hn
    change ‖(‖d.alpha n‖:ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact ha n hn
  have hb' : ∀ m ∈ a.betaCarrier, ‖a.beta m‖ ≤ (m.divisors.card:ℝ)^11 := by
    intro m hm
    change ‖(‖lowBeta d T m‖:ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    unfold lowBeta
    split_ifs
    · simp
    · exact hb m hm
  let C (x : ℕ) : ℝ := ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with n*m=x,
    ‖d.alpha n‖*‖lowBeta d T m‖
  have hC (x : ℕ) (hx : 0 < x) : C x ≤ (x.divisors.card:ℝ)^12 := by
    have hh : (C x : ℂ) = actualProductCoefficient a x := by
      unfold C actualProductCoefficient
      simp only [Complex.ofReal_sum,Complex.ofReal_mul]
      rfl
    have hp : 0 ≤ C x := by dsimp [C]; positivity
    have h := actualProductCoefficient_norm_le a x hx ha' hb'
    rw [←hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at h
    exact h
  have hdist (n m : ℕ) : Nat.dist (n*m) N ≤ W ↔ n*m ∈ Icc (N-W) (N+W) := by
    simp only [mem_Icc,Nat.dist]
    omega
  calc
    _ = ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with Nat.dist (n*m) N ≤ W,
      ‖d.alpha n‖*‖lowBeta d T m‖ := by
        simp only [sum_filter]
        exact sum_comm
    _ = ∑ x ∈ Icc (N-W) (N+W), C x := by
      unfold C
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      symm
      rw [Finset.sum_ite_eq]
      by_cases h : Nat.dist (n*m) N ≤ W
      · rw [if_pos h, if_pos ((hdist n m).mp h)]
      · rw [if_neg h, if_neg (fun hm => h ((hdist n m).mpr hm))]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      exact hC x (by have := (mem_Icc.mp hx).1; omega)

/-- The actual near mass, including the exact product, has a fixed power
saving, uniformly in the original atom and beta threshold. -/
theorem lowBeta_near_abs_mass_power :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (d : MediumAtom) (T : ℝ),
      (∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1) →
      (∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card:ℝ)^11) →
      (∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ nearWidth N,
        ‖d.alpha n‖*‖lowBeta d T m‖) ≤ C*(N:ℝ)^(91/100:ℝ) := by
  obtain ⟨C,hC,hdiv⟩ := divisor_pow_subpower 12 (show 0 < (1/100:ℝ) by norm_num)
  refine ⟨6*C,by positivity,?_⟩
  intro N hN d T ha hb
  let W := nearWidth N
  have hw := nearWidth_lt N hN
  have hNr : 0 < (N:ℝ) := by positivity
  have hwr : (W:ℝ) ≤ (N:ℝ)^(9/10:ℝ) := Nat.floor_le (by positivity)
  have hp : 1 ≤ (N:ℝ)^(9/10:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hc : (Icc (N-W) (N+W)).card ≤ 2*W+1 := by rw [Nat.card_Icc]; omega
  have hc' : ((Icc (N-W) (N+W)).card:ℝ) ≤ 3*(N:ℝ)^(9/10:ℝ) := by
    have hh : ((Icc (N-W) (N+W)).card:ℝ) ≤ 2*(W:ℝ)+1 := by exact_mod_cast hc
    linarith
  have hterm (x : ℕ) (hx : x ∈ Icc (N-W) (N+W)) :
      (x.divisors.card:ℝ)^12 ≤ 2*C*(N:ℝ)^(1/100:ℝ) := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hx
    have hxpos : 0 < x := by omega
    have hxN : x ≤ 2*N := by omega
    have hxp : (x:ℝ)^(1/100:ℝ) ≤ 2*(N:ℝ)^(1/100:ℝ) := by
      calc
        _ ≤ (2*(N:ℝ))^(1/100:ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxN) (by norm_num)
        _ = (2:ℝ)^(1/100:ℝ)*(N:ℝ)^(1/100:ℝ) := by rw [Real.mul_rpow (by norm_num) hNr.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
    exact (hdiv x hxpos).trans ((mul_le_mul_of_nonneg_left hxp hC.le).trans_eq (by ring))
  calc
    _ ≤ ∑ x ∈ Icc (N-W) (N+W), (x.divisors.card:ℝ)^12 :=
      lowBeta_near_abs_mass_le N W d T hw ha hb
    _ ≤ ∑ _x ∈ Icc (N-W) (N+W), 2*C*(N:ℝ)^(1/100:ℝ) := sum_le_sum hterm
    _ = ((Icc (N-W) (N+W)).card:ℝ)*(2*C*(N:ℝ)^(1/100:ℝ)) := by simp
    _ ≤ (3*(N:ℝ)^(9/10:ℝ))*(2*C*(N:ℝ)^(1/100:ℝ)) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by
      rw [show (91/100:ℝ)=9/10+1/100 by ring,Real.rpow_add hNr]
      ring

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
