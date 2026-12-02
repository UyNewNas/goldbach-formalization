import ImbalancedChen.Part3ActualParabolicPositiveDenominators
import ImbalancedChen.Part3ActualParabolicAllIntegerRows

/-! The native normalized cusp sum with its literal two signed rows
and every positive denominator grouped into physical residue classes. -/
namespace ImbalancedChen.Part3.ActualParabolicScatteringRows20261110

noncomputable section
open Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
open CharacterEisensteinSeries
open PrincipalRealPositiveC20261202 (horizontalPoint)
open Gamma0GeneralCuspWidth20261025a Gamma0GeneralCuspUnitPeriod20261025a
open NativeAllCuspEisenstein20261026b

/-- Physical cusp-pair expansion for every horizontal point. Its positive
denominators carry the old native admissibility predicate in the exact
observing-frame residue block. -/
theorem parabolic_residue_expansion (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (s : ℂ) (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    cuspEisenstein N g s (normalizedScaling N hN h • horizontalPoint y hy x) =
      incoming N g h s y + ∑' c : ℕ+, outgoingRow N g h c s y x := by
  classical
  let Z := scaledPoint (cuspWidth N h) (cuspWidth_pos N hN h) (horizontalPoint y hy x)
  have hp (c : ℕ+) : widthFactor N g s * integerRow N g h Z s (c : ℤ) =
      outgoingRow N g h c s y x := positive_denominator N hN g h c s hs y hy x
  rw [all_integer_rows N hN g h s hs,tsum_int_eq_zero_add_two_mul_tsum_pnat
    (integerRow_even N g h Z s) (selected_summable N g h Z s hs).prod,nsmul_eq_mul]
  change (1/2 : ℂ)*widthFactor N g s*(integerRow N g h Z s 0 +
    2*(∑' c : ℕ+,integerRow N g h Z s (c : ℤ))) = _
  rw [← axis N hN g h s y hy x,← tsum_congr hp,tsum_mul_left]
  ring


end
end ImbalancedChen.Part3.ActualParabolicScatteringRows20261110
