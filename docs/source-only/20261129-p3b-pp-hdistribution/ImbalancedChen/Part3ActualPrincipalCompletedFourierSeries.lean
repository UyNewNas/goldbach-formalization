import ImbalancedChen.Part3ActualCompletedPrincipalMeromorphic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The signed, absolutely convergent series of the already defined original
completed Fourier expression on the actual unit circle. -/
namespace ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a

noncomputable section
open Complex
open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence
open CompletedEisensteinReflection20261025a

/-- Literal signed values of the original completed constant and K modes. -/
def completedPrincipalCoefficient (s : ℂ) (y : ℝ) (n : ℤ) : ℂ :=
  if n = 0 then completedConstant y s else
    2 * (Real.sqrt y : ℂ) * fourierBesselTerm (n.natAbs - 1) s y 0

private theorem positive_phase (k : ℕ) (x : ℝ) :
    _root_.fourier (((k + 1 : ℕ) : ℤ)) (x : AddCircle (1 : ℝ)) = phase (k + 1) x := by
  rw [_root_.fourier_coe_apply]
  unfold phase
  push_cast
  simp only [div_one]
  congr 1
  ring

private theorem negative_phase (k : ℕ) (x : ℝ) :
    _root_.fourier (-((k + 1 : ℕ) : ℤ)) (x : AddCircle (1 : ℝ)) = phase (k + 1) (-x) := by
  rw [_root_.fourier_coe_apply]
  unfold phase
  push_cast
  simp only [div_one]
  congr 1
  ring

private theorem term_zero_mul_phase (k : ℕ) (s : ℂ) (y x : ℝ) :
    fourierBesselTerm k s y 0 * phase (k + 1) x = fourierBesselTerm k s y x := by
  simp [fourierBesselTerm, show phase (k+1) 0 = 1 by simp [phase]]

private theorem positive_value (s : ℂ) (y : ℝ) (k : ℕ) :
    completedPrincipalCoefficient s y ((k + 1 : ℕ) : ℤ) =
      2 * (Real.sqrt y : ℂ) * fourierBesselTerm k s y 0 := by
  have hk : ((k + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp only [completedPrincipalCoefficient, if_neg hk, Int.natAbs_natCast, Nat.add_sub_cancel]

private theorem negative_value (s : ℂ) (y : ℝ) (k : ℕ) :
    completedPrincipalCoefficient s y (-((k + 1 : ℕ) : ℤ)) =
      2 * (Real.sqrt y : ℂ) * fourierBesselTerm k s y 0 := by
  have hk : -((k + 1 : ℕ) : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero k)
  simp only [completedPrincipalCoefficient, if_neg hk, Int.natAbs_neg, Int.natAbs_natCast,
    Nat.add_sub_cancel]

/-- Absolute convergence before positive/negative grouping. -/
theorem completedPrincipalCoefficient_norm_summable (s : ℂ) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℤ => ‖completedPrincipalCoefficient s y n‖) := by
  have h := (fourierBessel_norm_summable s hy 0).mul_left ‖2 * (Real.sqrt y : ℂ)‖
  have hp : Summable (fun k : ℕ => ‖completedPrincipalCoefficient s y ((k + 1 : ℕ) : ℤ)‖) := by
    simpa only [positive_value, norm_mul] using h
  have hn : Summable (fun k : ℕ => ‖completedPrincipalCoefficient s y (-((k + 1 : ℕ) : ℤ))‖) := by
    simpa only [negative_value, norm_mul] using h
  have hp0 : Summable (fun k : ℕ => ‖completedPrincipalCoefficient s y (k : ℤ)‖) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one] using hp
  exact Summable.of_nat_of_neg_add_one hp0 (by
    simpa only [Nat.cast_add, Nat.cast_one] using hn)

/-- All integer frequencies regroup into the literal bilateral Bessel series
of the original completed expression. -/
theorem completedPrincipalFourierSeries_eq (s : ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (∑' n : ℤ, completedPrincipalCoefficient s y n *
      _root_.fourier n (x : AddCircle (1 : ℝ))) = completedEisensteinFourier s y x := by
  let f : ℤ → ℂ := fun n => completedPrincipalCoefficient s y n *
    _root_.fourier n (x : AddCircle (1 : ℝ))
  have hf : Summable f := by
    apply Summable.of_norm_bounded (completedPrincipalCoefficient_norm_summable s hy)
    intro n
    simp only [f, norm_mul, _root_.fourier_apply, Circle.norm_coe, mul_one, le_refl]
  have hp : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
    hf.comp_injective (by intro i j hij; exact Nat.succ_injective (Int.ofNat_injective hij))
  have hn : Summable (fun k : ℕ => f (-((k + 1 : ℕ) : ℤ))) :=
    hf.comp_injective (by
      intro i j hij
      exact Nat.succ_injective (Int.ofNat_injective (neg_injective hij)))
  have hp0 : Summable (fun k : ℕ => f (k : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one] using hp
  calc
    _ = (∑' k : ℕ, f (k : ℤ)) + ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tsum_of_nat_of_neg_add_one hp0
        (by simpa only [Nat.cast_add, Nat.cast_one] using hn)
    _ = f 0 + ((∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) +
        ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) := by
      rw [hp0.tsum_eq_zero_add]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_assoc]
    _ = f 0 + ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) := by
      rw [hp.tsum_add hn]
    _ = _ := by
      have hpair (k : ℕ) : f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ)) =
          (2 * (Real.sqrt y : ℂ)) * nonzeroFrequencyPair k s y x := by
        simp only [f, positive_value, negative_value, positive_phase, negative_phase, mul_assoc,
          term_zero_mul_phase, nonzeroFrequencyPair, mul_add]
      simp_rw [hpair]
      rw [tsum_mul_left]
      simp only [f, completedPrincipalCoefficient, if_true, _root_.fourier_zero, mul_one,
        completedEisensteinFourier]

end
end ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a
