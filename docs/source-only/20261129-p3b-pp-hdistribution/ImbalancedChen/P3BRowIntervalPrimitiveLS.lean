import ImbalancedChen.P3BRowPrefixPrimitiveLS

/-! Sharp row intervals have the same genuine two-variable estimate,
with a factor two for the two exact inclusive prefixes. -/
namespace ImbalancedChen.P3BRowPrefixPrimitiveLS
noncomputable section
open Classical Finset AnalyticNumberTheory.LargeSieve
open scoped BigOperators

def intervalRow (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na : ℕ)
    (Y Z : ℤ → ℕ) {d : ℕ} (χ : PrimitiveCharacter d) : ℂ :=
  ∑ m ∈ Icc (Ma+1) (Ma+Na), a m * χ.1 (m:ZMod d) *
    ∑ n ∈ Ioc (Y m) (Z m), b (Mb+n) * χ.1 ((Mb+n:ℤ):ZMod d)

def intervalMean (a b : ℤ → ℂ) (Ma Mb : ℤ) (Na : ℕ)
    (Y Z : ℤ → ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, ((d:ℝ)/d.totient) *
    ∑ χ : PrimitiveCharacter d, ‖intervalRow a b Ma Mb Na Y Z χ‖

theorem intervalRow_eq_sub (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na : ℕ)
    (Y Z : ℤ→ℕ) (hYZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Y m ≤ Z m)
    {d : ℕ} (χ : PrimitiveCharacter d) :
    intervalRow a b Ma Mb Na Y Z χ =
      row a b Ma Mb Na Z χ - row a b Ma Mb Na Y χ := by
  unfold intervalRow row
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  rw [←mul_sub]
  congr 1
  apply eq_sub_of_add_eq
  rw [add_comm]
  exact sum_Ioc_consecutive _ (Nat.zero_le _) (hYZ m hm)

theorem intervalMean_le (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na Nb Q : ℕ)
    (Y Z : ℤ→ℕ) (hYZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Y m ≤ Z m)
    (hZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Z m ≤ Nb)
    (hQ : 0<Q) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q) :
    intervalMean a b Ma Mb Na Y Z S ≤ 2*((Nat.log2 Nb+1:ℕ):ℝ) *
      (Real.sqrt (largeSieveBound Na (1/(Q:ℝ)^2)*energy a Ma Na) *
       Real.sqrt (largeSieveBound Nb (1/(Q:ℝ)^2)*energy b Mb Nb)) := by
  have hY m hm := (hYZ m hm).trans (hZ m hm)
  calc
    _ ≤ rowMean a b Ma Mb Na Z S + rowMean a b Ma Mb Na Y S := by
      unfold intervalMean rowMean
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro d hd
      rw [←mul_add,←sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro χ _
      rw [intervalRow_eq_sub a b Ma Mb Na Y Z hYZ χ]
      exact norm_sub_le _ _
    _ ≤ _ := by
      have hz := rowMean_le a b Ma Mb Na Nb Q Z hZ hQ S hS
      have hy := rowMean_le a b Ma Mb Na Nb Q Y hY hQ S hS
      linarith only [hz,hy]

/-- Coefficients bounded pointwise by one have energy at most the
physical length, including any deleted primes or coprimality masks. -/
theorem energy_le_length (a : ℤ→ℂ) (M : ℤ) (L : ℕ)
    (ha : ∀ n ∈ Icc (M+1) (M+L), ‖a n‖ ≤ 1) :
    energy a M L ≤ L := by
  unfold energy
  calc
    _ ≤ ∑ n ∈ Icc (M+1) (M+L), (1:ℝ) := by
      apply sum_le_sum
      intro n hn
      exact (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2).trans_eq (by norm_num)
    _ = _ := by simp [Int.card_Icc]

/-- Conductor-shell scale on a genuine rectangle. The factor 1/D
comes from the physical 1/phi(d) weight, not a normalized q/phi(q)
substitution. -/
theorem intervalMean_invTotient_shell_le
    (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na Nb D : ℕ) (hD : 0<D)
    (Y Z : ℤ→ℕ) (hYZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Y m ≤ Z m)
    (hZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Z m ≤ Nb)
    (ha : ∀ n ∈ Icc (Ma+1) (Ma+Na), ‖a n‖ ≤ 1)
    (hb : ∀ n ∈ Icc (Mb+1) (Mb+Nb), ‖b n‖ ≤ 1)
    (S : Finset ℕ) (hS : S ⊆ Icc D (2*D)) :
    (∑ d ∈ S, (d.totient:ℝ)⁻¹ *
      ∑ χ : PrimitiveCharacter d, ‖intervalRow a b Ma Mb Na Y Z χ‖) ≤ (2*((Nat.log2 Nb+1:ℕ):ℝ)/(D:ℝ)) *
      (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*(Na:ℝ)) *
       Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*(Nb:ℝ))) := by
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hS' : S ⊆ Icc 1 (2*D) :=
    fun q hq => mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp (hS hq)).1,(mem_Icc.mp (hS hq)).2⟩
  calc
    _ ≤ (D:ℝ)⁻¹*intervalMean a b Ma Mb Na Y Z S := by
      unfold intervalMean
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      have hDd : (D:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (hS hd)).1
      have hφ : 0<(d.totient:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (hD.trans_le (mem_Icc.mp (hS hd)).1)
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _=>norm_nonneg _)
      have hi := one_le_div hDr |>.mpr hDd
      calc
        _ = 1*(d.totient:ℝ)⁻¹ := by ring
        _ ≤ ((d:ℝ)/(D:ℝ))*(d.totient:ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr hφ.le)
        _ = _ := by ring
    _ ≤ (D:ℝ)⁻¹*(2*((Nat.log2 Nb+1:ℕ):ℝ) *
      (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*energy a Ma Na) *
       Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*energy b Mb Nb))) :=
      mul_le_mul_of_nonneg_left (intervalMean_le a b Ma Mb Na Nb (2*D) Y Z hYZ hZ
        (by omega) S hS') (inv_nonneg.mpr hDr.le)
    _ ≤ (D:ℝ)⁻¹*(2*((Nat.log2 Nb+1:ℕ):ℝ) *
      (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*(Na:ℝ)) *
       Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*(Nb:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hDr.le)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left (energy_le_length a Ma Na ha) (by unfold largeSieveBound; positivity)
      · apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left (energy_le_length b Mb Nb hb) (by unfold largeSieveBound; positivity)
    _ = _ := by ring

end
end ImbalancedChen.P3BRowPrefixPrimitiveLS
