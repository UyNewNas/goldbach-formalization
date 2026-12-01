import ImbalancedChen.P3BUpperShellBudget

open Filter

#check ImbalancedChen.P3BUpperShellBudget.eventually_localizedUpperShellCore_uniform_mass_upper

example {b omegaMax : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (homegaMax : 0 < omegaMax)
    (epsUpper epsLower epsScale epsOne : ℝ)
    (hUpper : 0 < epsUpper) (hLower : 0 < epsLower)
    (hScale : 0 < epsScale) (hOne : 0 < epsOne) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (T width : ℝ), 0 < width → width ≤ omegaMax →
        ((ImbalancedChen.P3BUpperShell.localizedUpperShellCore
          b N T width).card : ℝ) ≤
          (((Real.log (1 / b) + epsUpper) *
              (Real.exp omegaMax + epsScale) -
            (Real.log (1 / b) - epsLower)) + epsOne) *
              ((N : ℝ) / Real.log (N : ℝ)) := by
  exact ImbalancedChen.P3BUpperShellBudget.eventually_localizedUpperShellCore_uniform_mass_upper
    hb hb1 homegaMax epsUpper epsLower epsScale epsOne
    hUpper hLower hScale hOne
