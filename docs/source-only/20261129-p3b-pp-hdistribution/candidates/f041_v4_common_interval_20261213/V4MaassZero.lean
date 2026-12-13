import V4MaassDescend
import ImbalancedChen.Part3ActualImaginaryMaassFourierGlobal
import Mathlib.MeasureTheory.Measure.OpenPos
import Batteries.Tactic.OpenPrivate

/-! F041.M.zero: upgrade the classical almost-everywhere zero constant
term of a selected smooth cusp representative to every positive height,
on each actual normalized frame. The smoothness input is restricted to
these classical representatives; no continuity of arbitrary Lp vectors
is asserted. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set Filter MeasureTheory Complex
open scoped MatrixGroups UpperHalfPlane Topology
open Gamma0QuotientCellPushforward20261025a
open Gamma0GeneralCuspUnitPeriod20261025a
open NormalizedCuspCompactFourierFubini20261026b
open NormalizedCuspHighTailMeasure20261026b
open MaassWeightedCoordinateL220261024zz ActualMaassFourierODE20261026a
open ActualCompactBruhatKernel20261025a (horizontalPoint)
open private normalized_coefficient_eq_frameFourier from ImbalancedChen.Part3ActualImaginaryMaassFourierGlobal

theorem v4MaassDescend_zero_of_classical_ae
    (N : ℕ) [NeZero N] (φ : ℍ → ℂ)
    (hφ : ∀ (γ : CongruenceSubgroup.Gamma0 N) (w : ℍ),
      φ (γ • w) = φ w)
    (hcont : ∀ g : SL(2,ℤ), ContinuousOn
      (chartPullback (v4MaassDescend N φ hφ ∘
        normalizedCuspQuotientMap N (NeZero.pos N) g)) upperDomain)
    (hzero : ∀ g : SL(2,ℤ), ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      (if hy : 0 < y then ∫ x in Ico (0 : ℝ) 1,
        φ (normalizedScaling N (NeZero.pos N) g • horizontalPoint y hy x)
      else 0) = 0) :
    ∀ (g : SL(2,ℤ)) (y : ℝ), 0 < y →
      frameFourier N (NeZero.pos N) g (v4MaassDescend N φ hφ) 0 y = 0 := by
  intro g y hy
  let U := v4MaassDescend N φ hφ
  let c := coefficient (chartPullback (U ∘
    normalizedCuspQuotientMap N (NeZero.pos N) g)) 0
  have hc : ContinuousOn c (Ioi (0 : ℝ)) :=
    coefficient_continuousOn (hcont g) 0
  have hcz : c =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))] (fun _ => 0) := by
    filter_upwards [hzero g, ae_restrict_mem measurableSet_Ioi] with u hz hu
    have hp : 0 < u := hu
    change c u = 0
    rw [show c u = frameFourier N (NeZero.pos N) g U 0 u from
      normalized_coefficient_eq_frameFourier N (NeZero.pos N) g U 0 hp,
      frameFourier_positive_height N (NeZero.pos N) g U 0 hp]
    rw [dif_pos hp] at hz
    simpa only [U, neg_zero, fourier_zero, one_mul, v4MaassDescend_projection] using hz
  have hz := Measure.eqOn_open_of_ae_eq hcz isOpen_Ioi hc continuousOn_const hy
  change c y = 0 at hz
  exact (normalized_coefficient_eq_frameFourier N (NeZero.pos N) g U 0 hy).symm.trans hz

#print axioms v4MaassDescend_zero_of_classical_ae
end
end ImbalancedChen.Part3.M001
