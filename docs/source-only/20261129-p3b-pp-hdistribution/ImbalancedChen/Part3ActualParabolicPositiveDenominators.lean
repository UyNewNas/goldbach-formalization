import ImbalancedChen.Part3ActualCharacterPoissonRows
import ImbalancedChen.Part3NativeCuspScatteringDirichlet
import Mathlib.Logic.Equiv.Fin.Basic

/-! The original positive denominator row in the normalized observing
frame. The lattice kernel normalization is reused from the character rows. -/
namespace ImbalancedChen.Part3.ActualParabolicScatteringRows20261110

noncomputable section
open Complex Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators Classical
open ActualCharacterLatticeCompletion20261110 ActualCharacterPoissonRows20261110
open NativeCuspComplexPowerFourier20261027 NativeCuspComplexPeriodization20261027
open CharacterEisensteinSeries RealEisensteinSeedConvergence
open PrincipalRealPositiveC20261202 (horizontalPoint)
open Gamma0GeneralCuspWidth20261025a NativeAllCuspEisenstein20261026b
open NativeCuspScatteringRowArithmetic20261027 NativeCuspScatteringDirichlet20261027
open private positive_seed from ImbalancedChen.Part3ActualCharacterPoissonRows

def residueShift (N : ℕ) (h : SL(2,ℤ)) (c d : ℕ) : ℝ :=
  (d : ℝ) / ((c : ℝ)*(cuspWidth N h : ℝ))

def denominatorWeight (N : ℕ) (g h : SL(2,ℤ)) (c : ℕ) (s : ℂ) : ℂ :=
  scatteringWidthFactor N g h s * (c : ℂ)^(-(2*s))

def outgoingRow (N : ℕ) (g h : SL(2,ℤ)) (c : ℕ) (s : ℂ) (y x : ℝ) : ℂ :=
  denominatorWeight N g h c s *
    ∑ d ∈ residueBlock N g h c, periodizedComplexPowerSeed y s (x + residueShift N h c d)

private theorem widths (N : ℕ) (hN : 0 < N) (g h : SL(2,ℤ)) (c : ℕ) (s : ℂ) :
    widthFactor N g s * rowScale c (cuspWidth N h) s = denominatorWeight N g h c s := by
  have hw : 0 < (cuspWidth N h : ℝ) := by exact_mod_cast cuspWidth_pos N hN h
  have hlog : Complex.log (cuspWidth N h : ℂ) = (Real.log (cuspWidth N h : ℝ) : ℂ) := by
    simp [Complex.ofReal_log hw.le]
  unfold widthFactor rowScale denominatorWeight scatteringWidthFactor
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne' : (cuspWidth N h : ℂ) ≠ 0),hlog]
  rw [show -s*((Real.log (cuspWidth N g : ℝ)+Real.log (cuspWidth N h : ℝ) : ℝ) : ℂ) =
      -s*(Real.log (cuspWidth N g : ℝ) : ℂ)+(Real.log (cuspWidth N h : ℝ) : ℂ)*(-s) by
    push_cast; ring,Complex.exp_add]
  ring

theorem positive_denominator (N : ℕ) (hN : 0 < N) (g h : SL(2,ℤ))
    (c : ℕ+) (s : ℂ) (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    let Z := scaledPoint (cuspWidth N h) (cuspWidth_pos N hN h) (horizontalPoint y hy x)
    widthFactor N g s * (∑' d : ℤ,
      if framedRow N g h (c : ℤ) d then latticeSeed Z s ![(c : ℤ),d] else 0) =
      outgoingRow N g h c s y x := by
  classical
  let w := cuspWidth N h
  let m := (c : ℕ)*w
  have hw : 0 < w := cuspWidth_pos N hN h
  have hm : 0 < m := Nat.mul_pos c.2 hw
  let : NeZero m := ⟨hm.ne'⟩
  let Z := scaledPoint w hw (horizontalPoint y hy x)
  let f (d : ℤ) : ℂ :=
    if framedRow N g h (c : ℤ) d then latticeSeed Z s ![(c : ℤ),d] else 0
  have hseed : Summable (fun d : ℤ => seed s.re Z ![(c : ℤ),d]) :=
    (seed_summable s.re hs Z).comp_injective (fun _ _ h => congrFun h 1)
  have hsum : Summable f := by
    apply Summable.of_norm_bounded hseed
    intro d
    dsimp only [f]
    split
    · rw [norm_latticeSeed Z s hs]
    · rw [norm_zero, ← norm_latticeSeed Z s hs]
      exact norm_nonneg _
  let e : Fin m × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv m).symm
  have hrep (r : Fin m) (k : ℤ) : e (r,k) = (r.val : ℤ)+(c : ℤ)*(w : ℤ)*k := by
    change k*(m : ℤ)+(r.val : ℤ) = _
    dsimp only [m]
    push_cast
    ring
  have hstep (r : Fin m) (k : ℤ) :
      f (e (r,k)) =
        (if framedRow N g h (c : ℤ) (r.val : ℤ) then rowScale c w s *
          complexPowerSeed y s ((x+residueShift N h c r.val)+(k : ℝ)) else 0) := by
    have hperiod : framedRow N g h (c : ℤ) ((r.val : ℤ)+(c : ℤ)*(w : ℤ)*k) ↔
        framedRow N g h (c : ℤ) (r.val : ℤ) :=
      framedRow_shift_iff N hN g h (c : ℤ) (r.val : ℤ) k
    simp only [f,hrep,hperiod]
    split_ifs
    · let : NeZero (c : ℕ) := ⟨c.2.ne'⟩
      rw [positive_seed w (c : ℕ) hw s _ x y hy]
      congr 2
      unfold residueShift
      change x + (((r.val : ℤ)+(c : ℤ)*(w : ℤ)*k : ℤ) : ℝ)/((c : ℝ)*(w : ℝ)) =
        (x+(r.val : ℝ)/((c : ℝ)*(w : ℝ)))+k
      push_cast
      field_simp [show (c : ℝ) ≠ 0 by positivity,show (w : ℝ) ≠ 0 by exact_mod_cast hw.ne']; ring
    · rfl
  change widthFactor N g s * (∑' d : ℤ, f d) = _
  have hprod : (∑' p : Fin m × ℤ, f (e p)) =
      ∑' r : Fin m, ∑' k : ℤ, f (e (r,k)) :=
    (e.summable_iff.mpr hsum).tsum_prod
  rw [← e.tsum_eq f,hprod,tsum_fintype]
  have hk (r : Fin m) : (∑' k : ℤ, f (e (r,k))) =
      if framedRow N g h (c : ℤ) (r.val : ℤ) then
        rowScale c w s * periodizedComplexPowerSeed y s (x+residueShift N h c r.val) else 0 := by
    simp_rw [hstep]
    split_ifs <;> simp [periodizedComplexPowerSeed,tsum_mul_left]
  simp_rw [hk]
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => if framedRow N g h (c : ℤ) (d : ℤ) then
    rowScale c w s * periodizedComplexPowerSeed y s (x+residueShift N h c d) else 0),
    ← Finset.sum_filter,← Finset.mul_sum,← mul_assoc,widths N hN]
  rfl

end
end ImbalancedChen.Part3.ActualParabolicScatteringRows20261110
