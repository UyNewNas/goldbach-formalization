import ImbalancedChen.P3BActualCenteredConductorKernel

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3
open scoped BigOperators

/-- Fixed complementary variable: the centered divisor term is exactly
the existing auxiliary SW discrepancy at the physical deletion level. -/
theorem centeredDivisor_alpha_eq_auxSW (d : MediumAtom) (N q e m : ℕ)
    (he : 0 < e) (heq : e ∣ q) (hN : N.Coprime q) (hm : m.Coprime q) :
    ∃ a : ℕ, a.Coprime e ∧
      (∑ n ∈ d.alphaCarrier, if n.Coprime q then
        d.alpha n * centeredDivisorKernel N (n*m) e else 0) =
          (e.totient : ℂ) * d.auxSWError q e a := by
  let : NeZero e := ⟨he.ne'⟩
  let u := ZMod.unitOfCoprime m (hm.of_dvd_right heq)
  let v : ZMod e := (N:ZMod e) * ↑u⁻¹
  let a := v.val
  have ha : (a:ZMod e) = v := ZMod.natCast_zmod_val v
  have hu : (u:ZMod e) = m := ZMod.coe_unitOfCoprime m (hm.of_dvd_right heq)
  have hv : IsUnit v := ((ZMod.isUnit_iff_coprime N e).mpr (hN.of_dvd_right heq)).mul u⁻¹.isUnit
  have ha' : a.Coprime e := (ZMod.isUnit_iff_coprime a e).mp (ha ▸ hv)
  have hmod (n : ℕ) : Nat.ModEq e (n*m) N ↔ Nat.ModEq e n a := by
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ha, ←hu]
    constructor
    · intro h
      change (n:ZMod e) = (N:ZMod e)*↑u⁻¹
      calc
        _ = (n:ZMod e)*↑u*↑u⁻¹ := by rw [mul_assoc,Units.mul_inv,mul_one]
        _ = _ := by rw [h]
    · intro h
      rw [h]
      change ((N:ZMod e)*↑u⁻¹)*↑u = _
      rw [mul_assoc,Units.inv_mul,mul_one]
  refine ⟨a,ha',?_⟩
  unfold MediumAtom.auxSWError centeredDivisorKernel
  have hphi : (e.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr he).ne'
  rw [mul_sub,mul_div_cancel₀ _ hphi, mul_sum, ←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Coprime q
  · have hne : n.Coprime (q*e) := hn.mul_right (hn.of_dvd_right heq)
    by_cases h : Nat.ModEq e n a
    · rw [if_pos hn,if_pos ((hmod n).mpr h),if_pos ⟨h,hn⟩,if_pos hne]
      ring
    · rw [if_pos hn,if_neg (fun hh => h ((hmod n).mp hh)),if_neg (fun hh => h hh.1),if_pos hne]
      ring
  · rw [if_neg hn,if_neg (fun h => hn h.2),
      if_neg (fun h => hn (Nat.coprime_mul_iff_right.mp h).1)]
    ring

theorem centeredDivisor_alpha_norm_le (d : MediumAtom) (N q e m : ℕ)
    (he : 0 < e) (heq : e ∣ q) (hN : N.Coprime q) (hm : m.Coprime q)
    (E : ℝ) (hSW : ∀ a : ℕ, a.Coprime e →
      ‖d.auxSWError q e a‖ ≤ E * (q.divisors.card : ℝ)) :
    ‖∑ n ∈ d.alphaCarrier, if n.Coprime q then
        d.alpha n * centeredDivisorKernel N (n*m) e else 0‖ ≤
      (e.totient:ℝ) * (E*(q.divisors.card:ℝ)) := by
  obtain ⟨a,ha,h⟩ := centeredDivisor_alpha_eq_auxSW d N q e m he heq hN hm
  rw [h,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hSW a ha) (Nat.cast_nonneg _)

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
