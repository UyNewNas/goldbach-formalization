import ImbalancedChen.P3BUpperShellBudget
import ImbalancedChen.P3BOneWallReduction
import Mathlib.Tactic

/-!
# The localized upper-product wall is unconditionally paid

The upper-product core has coefficient

`(J + εu) * (exp ω + εs) - (J - εl) + ε1`,

where `J = log (1 / b)`.  Choosing all four errors equal to a single
small `ε` and `ωMax = log (1 + ε)` makes this at most
`(2 * J + 5) * ε`.  This gives an arbitrary `N / log N` budget for the
core.

The complete localized wall 3 is the union of that core with its order
and badness overlaps.  The already-proved wall-0 and wall-1 estimates
therefore pay the whole wall 3, and the previous one-wall reduction then
gives the complete localized 0/1/3 budget without any remaining upper
wall hypothesis.
-/

namespace ImbalancedChen.P3BUpperShellPaid

noncomputable section
open Filter
open scoped BigOperators
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BLocalizedSmoothBoundary
open ImbalancedChen.P3BOrderStripMass
open ImbalancedChen.P3BBadnessStripMass
open ImbalancedChen.P3BOneWallReduction

/-- Every sufficiently small positive fixed width gives an arbitrarily
small budget for the wall-3 core after removing the order and badness
overlaps.  The threshold is uniform in the physical cutoff `T`. -/
theorem exists_uniform_localizedUpperShellCore_width_budget
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∀ delta : ℝ, 0 < delta →
      ∃ omegaMax : ℝ, 0 < omegaMax ∧
        ∀ width : ℝ, 0 < width → width ≤ omegaMax →
          ∀ᶠ N : ℕ in atTop, ∀ T : ℝ,
            ((P3BUpperShell.localizedUpperShellCore
              b N T width).card : ℝ) ≤
                delta * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro delta hdelta
  let J : ℝ := Real.log (1 / b)
  have hJ : 0 < J := by
    dsimp [J]
    apply Real.log_pos
    exact (one_lt_div hb).mpr hb1
  let denominator : ℝ := 2 * J + 5
  have hden : 0 < denominator := by
    dsimp [denominator]
    linarith only [hJ]
  let eps : ℝ := min 1 (delta / denominator)
  have heps : 0 < eps := by
    dsimp [eps]
    exact lt_min zero_lt_one (div_pos hdelta hden)
  have hepsOne : eps ≤ 1 := by
    dsimp [eps]
    exact min_le_left _ _
  have hepsBudget : eps * denominator ≤ delta := by
    apply (le_div_iff₀ hden).mp
    dsimp [eps]
    exact min_le_right _ _
  let omegaMax : ℝ := Real.log (1 + eps)
  have hOnePlus : 1 < 1 + eps := by linarith only [heps]
  have hOmegaMax : 0 < omegaMax := by
    dsimp [omegaMax]
    exact Real.log_pos hOnePlus
  have hExp : Real.exp omegaMax = 1 + eps := by
    dsimp [omegaMax]
    exact Real.exp_log (by linarith only [heps])
  have hSquare : eps * eps ≤ eps := by
    nlinarith only [heps.le, hepsOne]
  have hCoefficient :
      (((J + eps) * (Real.exp omegaMax + eps) - (J - eps)) + eps) ≤
        delta := by
    rw [hExp]
    dsimp [denominator] at hepsBudget
    nlinarith only [hSquare, hepsBudget]
  have hRaw :=
    P3BUpperShellBudget.eventually_localizedUpperShellCore_uniform_mass_upper
      hb hb1 hOmegaMax eps eps eps eps heps heps heps heps
  refine ⟨omegaMax, hOmegaMax, ?_⟩
  intro width hwidth hwidthMax
  filter_upwards [hRaw, eventually_ge_atTop (2 : ℕ)] with N hRawN hN
  intro T
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 1 < N by omega)
  have hScaleNonneg : 0 ≤ (N : ℝ) / Real.log (N : ℝ) :=
    (div_pos (zero_lt_one.trans hN1) (Real.log_pos hN1)).le
  have hCore := hRawN T width hwidth hwidthMax
  have hCoeff' :
      (((Real.log (1 / b) + eps) *
          (Real.exp omegaMax + eps) -
        (Real.log (1 / b) - eps)) + eps) ≤ delta := by
    simpa only [J] using hCoefficient
  exact hCore.trans (mul_le_mul_of_nonneg_right hCoeff' hScaleNonneg)

private theorem card_le_sdiff_sdiff_add_card_add_card
    {α : Type*} [DecidableEq α] (s a d : Finset α) :
    s.card ≤ ((s \ a) \ d).card + a.card + d.card := by
  have hsubset : s ⊆ ((((s \ a) \ d) ∪ a) ∪ d) := by
    intro x hx
    by_cases hxd : x ∈ d
    · exact Finset.mem_union.mpr (Or.inr hxd)
    · apply Finset.mem_union.mpr
      left
      by_cases hxa : x ∈ a
      · exact Finset.mem_union.mpr (Or.inr hxa)
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hx, hxa⟩, hxd⟩))
  calc
    s.card ≤ ((((s \ a) \ d) ∪ a) ∪ d).card :=
      Finset.card_le_card hsubset
    _ ≤ (((s \ a) \ d) ∪ a).card + d.card :=
      Finset.card_union_le _ _
    _ ≤ ((((s \ a) \ d).card + a.card) + d.card) := by
      have h := Finset.card_union_le ((s \ a) \ d) a
      omega

/-- The full localized upper wall is covered by the core together with
its order-wall and badness-wall overlaps. -/
theorem localizedPhysicalStrip_three_card_le_core_add_order_add_bad
    (b : ℝ) (N : ℕ) (T width : ℝ) :
    (localizedPhysicalStrip b N T width (3 : Fin 4)).card ≤
      (P3BUpperShell.localizedUpperShellCore b N T width).card +
        (localizedPhysicalStrip b N T width (0 : Fin 4)).card +
        (localizedPhysicalStrip b N T width (1 : Fin 4)).card := by
  classical
  simpa only [P3BUpperShell.localizedUpperShellCore] using
    card_le_sdiff_sdiff_add_card_add_card
      (localizedPhysicalStrip b N T width (3 : Fin 4))
      (localizedPhysicalStrip b N T width (0 : Fin 4))
      (localizedPhysicalStrip b N T width (1 : Fin 4))

/-- The entire localized physical upper-product wall, including its
order and badness overlaps, has arbitrary `N / log N` accuracy for all
sufficiently small positive fixed widths. -/
theorem exists_uniform_full_upper_wall_width_budget
    {b kappa theta : ℝ}
    (hb : 0 < b) (hb1 : b < 1)
    (htheta : 0 < theta)
    (hbelow : theta < baseline b kappa) :
    ∀ delta : ℝ, 0 < delta →
      ∃ omegaMax : ℝ, 0 < omegaMax ∧
        ∀ omega : ℝ, 0 < omega → omega ≤ omegaMax →
          ∀ᶠ N : ℕ in atTop, Even N →
            ((localizedPhysicalStrip b N
              (manuscriptHalfProductCutoff kappa N)
              omega (3 : Fin 4)).card : ℝ) ≤
                delta * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro delta hdelta
  have hthird : 0 < delta / 3 := by linarith only [hdelta]
  obtain ⟨orderMax, hOrderMax, hOrder⟩ :=
    exists_uniform_order_strip_width_budget hb htheta hbelow
      (delta / 3) hthird
  obtain ⟨badMax, hBadMax, hBad⟩ :=
    exists_uniform_badness_strip_width_budget hb hb1 htheta hbelow
      (delta / 3) hthird
  obtain ⟨coreMax, hCoreMax, hCore⟩ :=
    exists_uniform_localizedUpperShellCore_width_budget hb hb1
      (delta / 3) hthird
  let omegaMax : ℝ := min orderMax (min badMax coreMax)
  have hOmegaMax : 0 < omegaMax := by
    dsimp [omegaMax]
    exact lt_min hOrderMax (lt_min hBadMax hCoreMax)
  refine ⟨omegaMax, hOmegaMax, ?_⟩
  intro omega homega homegaMax
  have homegaOrder : omega ≤ orderMax :=
    homegaMax.trans (min_le_left _ _)
  have homegaBad : omega ≤ badMax :=
    homegaMax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have homegaCore : omega ≤ coreMax :=
    homegaMax.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hOrderN := hOrder omega homega homegaOrder
  have hBadN := hBad omega homega homegaBad
  have hCoreN := hCore omega homega homegaCore
  filter_upwards [hOrderN, hBadN, hCoreN] with N h0 h1 hcore
  intro hEven
  let T : ℝ := manuscriptHalfProductCutoff kappa N
  have hCoreAtT := hcore T
  have hCardNat :=
    localizedPhysicalStrip_three_card_le_core_add_order_add_bad
      b N T omega
  have hCard :
      ((localizedPhysicalStrip b N T omega (3 : Fin 4)).card : ℝ) ≤
        ((P3BUpperShell.localizedUpperShellCore b N T omega).card : ℝ) +
          ((localizedPhysicalStrip b N T omega (0 : Fin 4)).card : ℝ) +
          ((localizedPhysicalStrip b N T omega (1 : Fin 4)).card : ℝ) := by
    exact_mod_cast hCardNat
  calc
    ((localizedPhysicalStrip b N T omega (3 : Fin 4)).card : ℝ) ≤
        ((P3BUpperShell.localizedUpperShellCore b N T omega).card : ℝ) +
          ((localizedPhysicalStrip b N T omega (0 : Fin 4)).card : ℝ) +
          ((localizedPhysicalStrip b N T omega (1 : Fin 4)).card : ℝ) := hCard
    _ ≤ (delta / 3) * ((N : ℝ) / Real.log (N : ℝ)) +
        (delta / 3) * ((N : ℝ) / Real.log (N : ℝ)) +
        (delta / 3) * ((N : ℝ) / Real.log (N : ℝ)) :=
      add_le_add (add_le_add hCoreAtT (h0 hEven)) (h1 hEven)
    _ = delta * ((N : ℝ) / Real.log (N : ℝ)) := by ring

/-- Unconditional localized 0/1/3 budget.  This is the previous
one-wall reduction with its final upper-wall hypothesis supplied by the
proved full-wall estimate above. -/
theorem exists_uniform_three_wall_budget
    {b kappa theta : ℝ}
    (hb : 0 < b) (hb1 : b < 1)
    (htheta : 0 < theta)
    (hbelow : theta < baseline b kappa) :
    ∀ delta : ℝ, 0 < delta →
      ∃ omegaMax : ℝ, 0 < omegaMax ∧
        ∀ omega : ℝ, 0 < omega → omega ≤ omegaMax →
          ∀ᶠ N : ℕ in atTop, Even N →
            (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
              ((localizedPhysicalStrip b N
                (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ)) ≤
              (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro delta hdelta
  have hdelta12 : 0 < delta / 12 := by linarith only [hdelta]
  obtain ⟨wallMax, hWallMax, hWall⟩ :=
    exists_uniform_three_wall_budget_of_upper_wall
      hb hb1 htheta hbelow delta hdelta
  obtain ⟨upperMax, hUpperMax, hUpper⟩ :=
    exists_uniform_full_upper_wall_width_budget
      hb hb1 htheta hbelow (delta / 12) hdelta12
  let omegaMax : ℝ := min wallMax upperMax
  have hOmegaMax : 0 < omegaMax := by
    dsimp [omegaMax]
    exact lt_min hWallMax hUpperMax
  refine ⟨omegaMax, hOmegaMax, ?_⟩
  intro omega homega homegaMax
  have homegaWall : omega ≤ wallMax :=
    homegaMax.trans (min_le_left _ _)
  have homegaUpper : omega ≤ upperMax :=
    homegaMax.trans (min_le_right _ _)
  have hUpperN := hUpper omega homega homegaUpper
  exact hWall omega homega homegaWall hUpperN

end
end ImbalancedChen.P3BUpperShellPaid

#print axioms ImbalancedChen.P3BUpperShellPaid.exists_uniform_localizedUpperShellCore_width_budget
#print axioms ImbalancedChen.P3BUpperShellPaid.localizedPhysicalStrip_three_card_le_core_add_order_add_bad
#print axioms ImbalancedChen.P3BUpperShellPaid.exists_uniform_full_upper_wall_width_budget
#print axioms ImbalancedChen.P3BUpperShellPaid.exists_uniform_three_wall_budget
