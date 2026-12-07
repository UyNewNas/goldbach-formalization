import ImbalancedChen.P3BActualTaggedLowConductor

/-! The two literal L2 inputs for the original below-half convolution
estimate. The complementary coefficient keeps its fixed divisor order;
the medium lengths are taken from the existing actual-family licence. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Part3
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem carrier_subset_positive (Y : ℝ) (hY : 1 ≤ Y) :
    Icc ⌈Y⌉₊ ⌊2*Y⌋₊ ⊆ Ioc 0 ⌊2*Y⌋₊ := by
  intro n hn
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
  have hceil : 1 ≤ ⌈Y⌉₊ := by
    have h := Nat.le_ceil Y
    by_contra hnot
    have hz : ⌈Y⌉₊ = 0 := by omega
    rw [hz,Nat.cast_zero] at h
    linarith
  exact mem_Ioc.mpr ⟨hceil.trans hlo,hhi⟩

/-- The original one-bounded alpha has its actual interval L2 mass. -/
theorem alphaEnergy_le (d : MediumAtom) (hU : 1 ≤ d.U)
    (ha : ∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1) :
    (∑ n ∈ d.alphaCarrier, ‖d.alpha n‖^2) ≤ 2*d.U := by
  have hS : d.alphaCarrier ⊆ Ioc 0 ⌊2*d.U⌋₊ :=
    (Finset.filter_subset _ _).trans (carrier_subset_positive d.U hU)
  calc
    _ ≤ ∑ _n ∈ d.alphaCarrier, (1:ℝ) := by
      apply sum_le_sum
      intro n hn
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2
    _ ≤ ∑ _n ∈ Ioc 0 ⌊2*d.U⌋₊, (1:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => zero_le_one)
    _ = (⌊2*d.U⌋₊:ℝ) := by simp
    _ ≤ 2*d.U := Nat.floor_le (by positivity)

/-- The squared complementary mass uses exactly the original tau^11
bound. Its fixed divisor order is chosen before logarithmic accuracy. -/
theorem betaEnergy_le (d : MediumAtom) (hV : 1 ≤ d.V)
    (hb : ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card:ℝ)^11) :
    (∑ m ∈ d.betaCarrier, ‖d.beta m‖^2) ≤
      (2*d.V)*(1+Real.log (2*d.V))^4194303 := by
  have hS : d.betaCarrier ⊆ Ioc 0 ⌊2*d.V⌋₊ :=
    carrier_subset_positive d.V hV
  calc
    _ ≤ ∑ m ∈ d.betaCarrier, (m.divisors.card:ℝ)^22 := by
      apply sum_le_sum
      intro m hm
      calc
        _ ≤ ((m.divisors.card:ℝ)^11)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hb m hm) 2
        _ = _ := by rw [← pow_mul]
    _ ≤ ∑ m ∈ Ioc 0 ⌊2*d.V⌋₊, (m.divisors.card:ℝ)^22 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ ∑ m ∈ Ioc 0 ⌊2*d.V⌋₊, (fouvryTau 4194304 m:ℝ) := by
      apply sum_le_sum
      intro m hm
      have h := fouvryTau_pow_le 2 22 (mem_Ioc.mp hm).1.ne'
      rw [fouvryTau_two] at h
      exact_mod_cast h
    _ ≤ _ := sum_fouvryTau_le_real (by norm_num : 1 ≤ 4194304)
      (x := 2*d.V) (by linarith)

/-- The existing complete-scale medium bounds give positive-power
lengths for both factors at the same target N. No extra length hypothesis
is imposed on the actual family. -/
theorem medium_lengths_lower (d : MediumAtom) {N κ ζ : ℝ}
    (hN : 0 < N) (hU : 1 ≤ d.U) (hV : 1 ≤ d.V)
    (hκ : 0 < κ) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hmove : N ≤ d.scale^(1+κ))
    (hUlow : d.scale^(2*ζ) ≤ d.U)
    (hUhigh : d.U ≤ d.scale^(1/3+ζ/2)) :
    N^(2*ζ/(1+κ)) ≤ d.U ∧ N^(2*ζ/(1+κ)) ≤ d.V := by
  have hx : 1 ≤ d.scale := by
    change 1 ≤ d.U*d.V
    exact one_le_mul_of_one_le_of_one_le hU hV
  have hx0 : 0 < d.scale := zero_lt_one.trans_le hx
  have hU0 : 0 < d.U := zero_lt_one.trans_le hU
  have hκ1 : 0 < 1+κ := by positivity
  have hVlow : d.scale^(2*ζ) ≤ d.V := by
    apply le_of_mul_le_mul_left ?_ hU0
    calc
      d.U*d.scale^(2*ζ) ≤ d.scale^(1/3+ζ/2)*d.scale^(2*ζ) :=
        mul_le_mul_of_nonneg_right hUhigh (by positivity)
      _ = d.scale^(1/3+ζ/2+2*ζ) := (Real.rpow_add hx0 _ _).symm
      _ ≤ d.scale^(1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hζmax])
      _ = d.U*d.V := by rw [Real.rpow_one]; rfl
  have hpow := Real.rpow_le_rpow hN.le hmove
    (show 0 ≤ 2*ζ/(1+κ) by positivity)
  have hexp : (1+κ)*(2*ζ/(1+κ)) = 2*ζ := by field_simp [hκ1.ne']
  rw [← Real.rpow_mul hx0.le,hexp] at hpow
  exact ⟨hpow.trans hUlow,hpow.trans hVlow⟩

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
