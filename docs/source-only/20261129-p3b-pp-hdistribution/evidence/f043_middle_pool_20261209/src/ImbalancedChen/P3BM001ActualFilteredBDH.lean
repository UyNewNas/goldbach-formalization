import ImbalancedChen.P3BM001FilteredBDH
import ImbalancedChen.P3BActualMediumFamily

/-! Instantiate filtered BDH on the original actual medium-row family,
including the conversion of the scale threshold into one target-N bound. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

open ImbalancedChen.P3BActualMediumFamily

/-- The original filtered-BDH estimate on actual first-medium HB rows.
The SW supplier is instantiated, and the local scale threshold is derived
from the actual row's moving-residue licence. Only the manuscript's
`Y <= U*x^(-sigma/3)` range remains as an application condition. -/
theorem actualMediumRows_filteredBDH
    (K : ℕ) (hK : 2 ≤ K)
    {beta kappa width kap zeta sigma : ℝ}
    (hwidth : 0 < width) (hkap : 0 < kap) (hzeta : 0 < zeta)
    (hgap : 1/(1+kap) < 1-kappa-width)
    (hsigma : 0 < sigma) (w A : ℝ) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ s : Row K beta kappa width zeta, N0 ≤ s.N →
      ∀ (r : ℕ) (Y : ℝ), 0 < r → 1 ≤ Y →
        Y ≤ s.atom.U * s.atom.scale^(-sigma/3) →
        (∑ ell ∈ Icc 1 (Nat.floor (8*Y)), (ell.divisors.card : ℝ)^w *
          centeredEnergy s.atom.alphaCarrier s.atom.alpha ell r) ≤
          C * (r.divisors.card : ℝ)^2 * s.atom.U^2 /
            (Real.log s.atom.scale)^A := by
  obtain ⟨N1, hfamily⟩ :=
    exists_actual_medium_family_nonmodulus_licences
      K hK (b := beta) hwidth hkap hzeta hgap
  let I := {s : Row K beta kappa width zeta // N1 ≤ s.N}
  have hSW : UniformAuxiliarySW (fun s : I => s.val.atom) 1 := hfamily.1
  have hU : ∀ s : I, 1 ≤ s.val.atom.U := fun s => (hfamily.2 s).1
  have hV : ∀ s : I, 1 ≤ s.val.atom.V := fun s => (hfamily.2 s).2.1
  have ha : ∀ s : I, ∀ n ∈ s.val.atom.alphaCarrier, ‖s.val.atom.alpha n‖ ≤ 1 := by
    intro s
    rcases hfamily.2 s with ⟨_, _, _, _, _, _, _, h, _, _⟩
    exact h
  obtain ⟨C, hC, x0, hx0, hBDH⟩ :=
    uniformAuxiliarySW_filteredBDH (fun s : I => s.val.atom) 1 hSW hU hV ha hsigma w A
  refine ⟨max N1 (Nat.ceil (x0^(1+kap))), C, hC, ?_⟩
  intro s hs r Y hr hY hmargin
  let i : I := ⟨s, (le_max_left _ _).trans hs⟩
  rcases hfamily.2 i with ⟨_, _, hscale, _, hres, _, _, _, _, _⟩
  have hresidue : (s.atom.residue.natAbs : ℝ) = (s.N : ℝ) := by
    rw [s.atom_residue, Int.natAbs_natCast]
  change (s.atom.residue.natAbs : ℝ) ≤ s.atom.scale^(1+kap) at hres
  rw [hresidue] at hres
  have hxpow : x0^(1+kap) ≤ (s.N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hs)
  have hxscale : x0 ≤ s.atom.scale := by
    by_contra h
    have hscale0 : 0 ≤ s.atom.scale :=
      (Real.exp_pos (Real.exp 1)).le.trans hscale.le
    have hp := Real.rpow_lt_rpow hscale0 (lt_of_not_ge h) (by linarith : 0 < 1+kap)
    exact (not_lt_of_ge (hxpow.trans hres)) hp
  simpa only [Nat.mul_one] using hBDH i hxscale r Y hr hY hmargin

end
end ImbalancedChen.Part3.M001

