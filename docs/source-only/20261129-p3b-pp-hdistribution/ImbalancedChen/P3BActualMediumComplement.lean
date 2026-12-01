import ImbalancedChen.P3BActualComplementaryCoefficientNorm
import ImbalancedChen.P3BActualMediumKernel
import ImbalancedChen.P5ActualHBDyadicProductWindow

/-! Native medium complement coefficients retain both group frequencies
and have a unique right-closed owner. -/

namespace ImbalancedChen.P3BActualMediumComplement

noncomputable section
open Classical Finset Part3
open scoped BigOperators ArithmeticFunction
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicProductWindow
open P3BActualMellinConvolution P3BActualComplementaryCoefficientNorm

def ownedCoefficient (C : Block) (beta : ArithmeticFunction ℂ) (m : ℕ) : ℂ :=
  if Owns C m then beta m else 0

def attachMediumOwner (d : MediumAtom) (N : ℕ) (C : Block)
    (eta₀ eta₁ : ℝ) (f g : ArithmeticFunction ℂ) : MediumAtom :=
  { d with
    V := lower C
    residue := N
    beta := ownedCoefficient C (mellinTwist eta₀ f * mellinTwist eta₁ g) }

theorem owns_mem_attachMediumOwner_betaCarrier (d : MediumAtom) (N : ℕ) (C : Block)
    (eta₀ eta₁ : ℝ) (f g : ArithmeticFunction ℂ) {m : ℕ} (hm : Owns C m) :
    m ∈ (attachMediumOwner d N C eta₀ eta₁ f g).betaCarrier := by
  have hmul : 2 * (lower C : ℝ) = ((2 * lower C : ℕ) : ℝ) := by simp
  simpa only [attachMediumOwner, MediumAtom.betaCarrier, hmul, Nat.ceil_natCast,
    Nat.floor_natCast, mem_Icc] using owns_bounds hm

theorem attachMediumOwner_beta_eq_mixed_sum (d : MediumAtom) (N : ℕ) (C : Block)
    (eta₀ eta₁ : ℝ) (f g : ArithmeticFunction ℂ) (m : ℕ) :
    (attachMediumOwner d N C eta₀ eta₁ f g).beta m =
      if Owns C m then
        ∑ p ∈ m.divisorsAntidiagonal, (f p.1 * g p.2) *
          ((p.1 : ℂ)^(Complex.I * (eta₀ : ℂ)) * (p.2 : ℂ)^(Complex.I * (eta₁ : ℂ)))
      else 0 := by
  simp only [attachMediumOwner, ownedCoefficient, mixed_mellin_convolution_apply]

theorem attachMediumOwner_beta_norm_le (d : MediumAtom) (N : ℕ) (C : Block)
    (eta₀ eta₁ : ℝ) (fs gs : List (ArithmeticFunction ℂ))
    (hF : ∀ f ∈ fs, ∀ n : ℕ, ‖f n‖ ≤ 1) (hG : ∀ g ∈ gs, ∀ n : ℕ, ‖g n‖ ≤ 1)
    {B m : ℕ} (hB : fs.length + gs.length ≤ B) :
    ‖(attachMediumOwner d N C eta₀ eta₁ fs.prod gs.prod).beta m‖ ≤ (m.divisors.card : ℝ)^B := by
  by_cases hm : m = 0
  · subst m
    have hZero : (mellinTwist eta₀ fs.prod * mellinTwist eta₁ gs.prod) 0 = 0 := by simp
    simp only [attachMediumOwner, ownedCoefficient, hZero, ite_self, norm_zero]
    positivity
  have hOne : (1 : ℝ) ≤ m.divisors.card := by
    have hmem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hm⟩
    exact_mod_cast (show 1 ≤ m.divisors.card from card_pos.mpr ⟨1, hmem⟩)
  change ‖if Owns C m then (mellinTwist eta₀ fs.prod * mellinTwist eta₁ gs.prod) m else 0‖ ≤ _
  split_ifs
  · exact (norm_mixed_word_convolution_le_divisor_power eta₀ eta₁ fs gs hF hG m).trans
      (pow_le_pow_right₀ hOne hB)
  · rw [norm_zero]
    positivity

theorem sum_ownedCoefficient_eq (bank : Finset Block) (beta : ArithmeticFunction ℂ) (m : ℕ)
    (hBank : beta m ≠ 0 → owner m ∈ bank) :
    (∑ C ∈ bank, ownedCoefficient C beta m) = beta m := by
  by_cases hm : beta m = 0
  · simp [ownedCoefficient, hm]
  have hp : 0 < m := Nat.pos_of_ne_zero (fun hz => hm (by simp [hz]))
  rw [sum_eq_single (owner m)]
  · simp only [ownedCoefficient, if_pos (owner_owns hp)]
  · intro C _ hC
    exact if_neg (fun h => hC (owns_unique hp h))
  · exact fun h => (h (hBank hm)).elim

end
end ImbalancedChen.P3BActualMediumComplement
