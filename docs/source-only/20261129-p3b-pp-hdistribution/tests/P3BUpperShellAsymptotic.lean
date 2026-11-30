import ImbalancedChen.P3BUpperShellAsymptotic

open Filter

#check ImbalancedChen.P3BUpperShellAsymptotic.realHalfProductSource_subset_of_target_le
#check ImbalancedChen.P3BUpperShellAsymptotic.eventually_source_shell_ceil_mass_upper

example {b c : ℝ} (hb : 0 < b) (hb1 : b < 1) (hc : 1 ≤ c)
    (epsUpper epsLower epsScale : ℝ)
    (hUpper : 0 < epsUpper) (hLower : 0 < epsLower)
    (hScale : 0 < epsScale) :
    ∀ᶠ N : ℕ in atTop,
      ((ImbalancedChen.realHalfProductSource b
          (Nat.ceil (c * (N : ℝ))) 0 \
        ImbalancedChen.realHalfProductSource b N 0).card : ℝ) ≤
        ((Real.log (1 / b) + epsUpper) * (c + epsScale) -
          (Real.log (1 / b) - epsLower)) *
            ((N : ℝ) / Real.log (N : ℝ)) := by
  exact ImbalancedChen.P3BUpperShellAsymptotic.eventually_source_shell_ceil_mass_upper
    hb hb1 hc epsUpper epsLower epsScale hUpper hLower hScale
