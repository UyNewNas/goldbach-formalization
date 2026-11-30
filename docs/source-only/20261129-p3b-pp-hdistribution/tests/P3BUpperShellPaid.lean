import ImbalancedChen.P3BUpperShellPaid

open Filter
open scoped BigOperators
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BLocalizedSmoothBoundary

#check ImbalancedChen.P3BUpperShellPaid.exists_uniform_localizedUpperShellCore_width_budget
#check ImbalancedChen.P3BUpperShellPaid.localizedPhysicalStrip_three_card_le_core_add_order_add_bad
#check ImbalancedChen.P3BUpperShellPaid.exists_uniform_full_upper_wall_width_budget
#check ImbalancedChen.P3BUpperShellPaid.exists_uniform_three_wall_budget

example {b kappa theta : ℝ}
    (hb : 0 < b) (hb1 : b < 1)
    (htheta : 0 < theta)
    (hbelow : theta < baseline b kappa) :
    ∀ delta : ℝ, 0 < delta →
      ∃ omegaMax : ℝ, 0 < omegaMax ∧
        ∀ omega : ℝ, 0 < omega → omega ≤ omegaMax →
          ∀ᶠ N : ℕ in atTop, Even N →
            (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
              ((localizedPhysicalStrip b N
                (ImbalancedChen.manuscriptHalfProductCutoff kappa N)
                omega i).card : ℝ)) ≤
              (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by
  exact ImbalancedChen.P3BUpperShellPaid.exists_uniform_three_wall_budget
    hb hb1 htheta hbelow
