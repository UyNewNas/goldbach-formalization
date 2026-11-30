import ImbalancedChen.P3BUpperShellAsymptotic
import ImbalancedChen.P3BUpperShellTighten
import ImbalancedChen.BoundaryArbitraryLog
import Mathlib.Tactic

/-!
# Uniform finite budget for the localized physical upper-product shell

The finite upper-shell geometry is placed inside the true zero-cutoff
semiprime source difference at `ceil (exp omegaMax * N)`, plus the single
closed endpoint `N`.  The source difference is paid by the sharp linear
target asymptotic, and the one endpoint is absorbed into an arbitrary
`N / log N` budget.

The result is uniform in the physical cutoff `T` and in every positive
smoothing width `width ≤ omegaMax`.
-/

namespace ImbalancedChen.P3BUpperShellBudget

noncomputable section
open Filter

/-- Uniform localized upper-shell budget with four explicit scalar errors.
No signed prime-pair estimate or density supplier is used here. -/
theorem eventually_localizedUpperShellCore_uniform_mass_upper
    {b omegaMax : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (homegaMax : 0 < omegaMax)
    (epsUpper epsLower epsScale epsOne : ℝ)
    (hUpper : 0 < epsUpper) (hLower : 0 < epsLower)
    (hScale : 0 < epsScale) (hOne : 0 < epsOne) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (T width : ℝ), 0 < width → width ≤ omegaMax →
        ((P3BUpperShell.localizedUpperShellCore b N T width).card : ℝ) ≤
          (((Real.log (1 / b) + epsUpper) *
              (Real.exp omegaMax + epsScale) -
            (Real.log (1 / b) - epsLower)) + epsOne) *
              ((N : ℝ) / Real.log (N : ℝ)) := by
  have hExpOne : 1 ≤ Real.exp omegaMax :=
    Real.one_le_exp_iff.mpr homegaMax.le
  have hSource :=
    P3BUpperShellAsymptotic.eventually_source_shell_ceil_mass_upper
      hb hb1 hExpOne epsUpper epsLower epsScale hUpper hLower hScale
  have hOneRaw :=
    eventually_powerLog_le_logAccuracy (1 : ℝ) 0 0 1
      (by norm_num) epsOne hOne
  have hOneBudget : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ epsOne * ((N : ℝ) / Real.log (N : ℝ)) := by
    filter_upwards [hOneRaw] with N hN
    calc
      (1 : ℝ) ≤ epsOne * (N : ℝ) / Real.log (N : ℝ) := by
        simpa [Real.rpow_zero] using hN
      _ = epsOne * ((N : ℝ) / Real.log (N : ℝ)) := by ring
  filter_upwards [hSource, hOneBudget, eventually_ge_atTop (2 : ℕ)] with
    N hSourceN hOneN hN
  intro T width hwidth hwidthMax
  have hExp : Real.exp width ≤ Real.exp omegaMax :=
    Real.exp_monotone hwidthMax
  have hTarget : Real.exp width * (N : ℝ) ≤
      (Nat.ceil (Real.exp omegaMax * (N : ℝ)) : ℝ) := by
    exact (mul_le_mul_of_nonneg_right hExp (Nat.cast_nonneg N)).trans
      (Nat.le_ceil (Real.exp omegaMax * (N : ℝ)))
  have hFinite :=
    P3BUpperShell.local_upper_shell_card_le_source_shell_at_N_add_one
      (b := b) (T := T) (width := width)
      (N := N) (Y := Nat.ceil (Real.exp omegaMax * (N : ℝ)))
      hN hwidth hTarget
  have hFiniteReal :
      ((P3BUpperShell.localizedUpperShellCore b N T width).card : ℝ) ≤
        ((realHalfProductSource b
            (Nat.ceil (Real.exp omegaMax * (N : ℝ))) 0 \
          realHalfProductSource b N 0).card : ℝ) + 1 := by
    exact_mod_cast hFinite
  calc
    ((P3BUpperShell.localizedUpperShellCore b N T width).card : ℝ) ≤
        ((realHalfProductSource b
            (Nat.ceil (Real.exp omegaMax * (N : ℝ))) 0 \
          realHalfProductSource b N 0).card : ℝ) + 1 := hFiniteReal
    _ ≤ (((Real.log (1 / b) + epsUpper) *
              (Real.exp omegaMax + epsScale) -
            (Real.log (1 / b) - epsLower)) *
              ((N : ℝ) / Real.log (N : ℝ))) +
          epsOne * ((N : ℝ) / Real.log (N : ℝ)) :=
      add_le_add hSourceN hOneN
    _ = (((Real.log (1 / b) + epsUpper) *
              (Real.exp omegaMax + epsScale) -
            (Real.log (1 / b) - epsLower)) + epsOne) *
              ((N : ℝ) / Real.log (N : ℝ)) := by ring

end
end ImbalancedChen.P3BUpperShellBudget

#print axioms ImbalancedChen.P3BUpperShellBudget.eventually_localizedUpperShellCore_uniform_mass_upper
