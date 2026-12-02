import ImbalancedChen.Part3ActualCharacterSpatialContinuity
import ImbalancedChen.Part3ComplexOrderKTiltedFullLine

/-! The original nonprincipal reflection on the actual signed amplitude and
completed family. The divisor-pair identity is used at the same character. -/
namespace ImbalancedChen.Part3.ActualCharacterScatteringReflection20261110

noncomputable section
open Complex UpperHalfPlane
open scoped BigOperators ComplexConjugate UpperHalfPlane
open ActualCharacterCompletedFourier20261110 ActualCharacterCriticalFamily20261110
open ComplexOrderKBridgeSourceOnly ComplexOrderKPositiveLaplace20261025a

private theorem amplitude_nat_pairs {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) :
    amplitude χ (N : ℤ) s =
      ∑ ab ∈ N.divisorsAntidiagonal,
        χ (ab.1 : ZMod q) * star (χ (ab.2 : ZMod q)) *
          (ab.1 : ℂ) ^ (1 / 2 - s) * (ab.2 : ℂ) ^ (s - 1 / 2) := by
  rw [amplitude, weightedDivisor, Nat.sum_divisorsAntidiagonal (fun a b : ℕ =>
    χ (a : ZMod q) * star (χ (b : ZMod q)) * (a : ℂ) ^ (1 / 2 - s) * (b : ℂ) ^ (s - 1 / 2))]
  simp only [Int.natAbs_natCast,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),
    Complex.ofReal_natCast,← Int.natCast_ediv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hc).ne'
  have hd := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hc)
  have hN : (N : ℂ)^(s-1/2) =
      (c : ℂ)^(s-1/2)*((N/c : ℕ) : ℂ)^(s-1/2) := by
    conv_lhs => rw [← hd]
    rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  have he : (c : ℂ)^(1/2-s) = (c : ℂ)^(s-1/2)*(c : ℂ)^(1-2*s) := by
    rw [← Complex.cpow_add _ _ hc0]
    congr 1
    ring
  rw [hN,he]
  ring

private theorem amplitude_neg_nat {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) :
    amplitude χ (-(N : ℤ)) s = χ (-1 : ZMod q) * amplitude χ (N : ℤ) s := by
  have hsign : star (χ (-1 : ZMod q)) = χ (-1) := by
    rcases χ.even_or_odd with h | h
    · change χ (-1) = 1 at h
      simp [h]
    · change χ (-1) = -1 at h
      simp [h]
  unfold amplitude weightedDivisor
  simp only [Int.cast_neg,abs_neg,Int.natAbs_neg,Int.natAbs_natCast]
  rw [mul_left_comm (χ (-1 : ZMod q))]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hcZ : (c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hc).ne'
  have hfac : (N : ℤ) = (c : ℤ)*((N/c : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hc)).symm
  have hd : (-(N : ℤ))/(c : ℤ) = -((N/c : ℕ) : ℤ) := by
    conv_lhs => rw [hfac,← mul_neg,Int.mul_ediv_cancel_left _ hcZ]
  rw [hd,← Int.natCast_ediv]
  simp only [Int.cast_neg,Int.cast_natCast]
  rw [← neg_one_mul ((N/c : ℕ) : ZMod q),map_mul, star_mul',hsign]
  ring

private theorem natural_reflection {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (s : ℂ) :
    amplitude χ⁻¹ (n : ℤ) (1 - s) = amplitude χ (n : ℤ) s := by
  classical
  rw [amplitude_nat_pairs, amplitude_nat_pairs]
  conv_lhs => rw [← Nat.map_swap_divisorsAntidiagonal,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro ab _
  simp only [Function.Embedding.coeFn_mk,Equiv.prodComm_apply,
    Prod.snd_swap,Prod.fst_swap,MulChar.star_apply',inv_inv]
  rw [show (1/2 : ℂ)-(1-s) = s-1/2 by ring,show (1-s)-1/2 = 1/2-s by ring]
  ring

private theorem parity_inverse {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ⁻¹ (-1 : ZMod q) = χ (-1) := by
  rw [← MulChar.star_apply']
  rcases χ.even_or_odd with h | h
  · change χ (-1) = 1 at h
    simp [h]
  · change χ (-1) = -1 at h
    simp [h]

theorem signed_amplitude_reflection {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ) :
    amplitude χ⁻¹ n (1-s) = amplitude χ n s := by
  cases n with
  | ofNat n => exact natural_reflection χ n s
  | negSucc n =>
    change amplitude χ⁻¹ (-((n+1 : ℕ) : ℤ)) (1-s) = amplitude χ (-((n+1 : ℕ) : ℤ)) s
    simp only [amplitude_neg_nat,parity_inverse,natural_reflection]

/-- Reflection of the entire genuinely reconstructed nonprincipal
completed family, with the actual signed divisor coefficients and K
kernel. The native completed function at conductor one carries its
own two constant terms. -/
theorem completed_character_reflection {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (z : ℍ) :
    completedFamily χ⁻¹ (1-s) z = completedFamily χ s z := by
  unfold completedFamily
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [continuedCoefficient,hn]
  · simp only [continuedCoefficient,if_neg hn,signed_amplitude_reflection,
      show 1-s-1/2 = -(s-1/2) by ring,complexOrderK_even]

end
end ImbalancedChen.Part3.ActualCharacterScatteringReflection20261110
