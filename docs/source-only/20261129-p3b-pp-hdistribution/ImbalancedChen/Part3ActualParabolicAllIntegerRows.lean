import ImbalancedChen.Part3ActualParabolicZeroRows
import ImbalancedChen.Part3ActualCharacterLatticeTerm
import ImbalancedChen.Part3PrincipalRealPositiveC
import ImbalancedChen.Part3NativeCuspScatteringRowArithmetic
import Mathlib.Logic.Equiv.Fin.Basic

/-! All signed integer rows of the actual parabolic Eisenstein series in the
two normalized cusp frames, and its native zero-row incoming term. -/

namespace ImbalancedChen.Part3.ActualParabolicScatteringRows20261110

noncomputable section
open Complex Set Matrix Matrix.SpecialLinearGroup EisensteinSeries UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators Classical
open ActualCharacterLatticeCompletion20261110 CharacterEisensteinSeries
open PrimitiveEisensteinParameterAnalytic PrimitiveRealEisensteinAutomorphy RealEisensteinSeedConvergence
open CharacterMiddleZeroFirstPairs20261026b ActualParabolicIncoming20261110
open ActualCharacterCuspExpansion20261110 Gamma0GeneralCuspWidth20261025a
open Gamma0ParabolicBottomRow20261025a Gamma0EffectiveActionKernel20261024z
open Gamma0GeneralCuspUnitPeriod20261025a NativeAllCuspEisenstein20261026b
open NativeCuspScatteringRowArithmetic20261027
open PrincipalRealPositiveC20261202 (horizontalPoint)

local instance (N : ℕ) : DecidableEq (NativeCusps N) := Classical.decEq _

def selected (N : ℕ) (g h : SL(2,ℤ)) (z : ℍ) (s : ℂ) (v : Vec) : ℂ := by
  classical
  exact if framedRow N g h (v 0) (v 1) then latticeSeed z s v else 0

private theorem primitive_selected (N : ℕ) (g h : SL(2,ℤ)) (z : ℍ) (s : ℂ)
    (v : PrimitivePair) :
    selected N g h z s v.val = inClass N g h v * complexSeed z v s := by
  classical
  have hf : framedRow N g h (v.val 0) (v.val 1) ↔
      allowedRow N g ((primitivePairEquiv h).symm v) := by
    simpa only [Equiv.apply_symm_apply] using
      framedRow_primitive_action_iff N g h ((primitivePairEquiv h).symm v)
  have hv : v.val ≠ 0 := by
    intro h0
    have H : (v.1 0).gcd (v.1 1) = 1 := v.2.2
    simp [h0] at H
  by_cases H : framedRow N g h (v.val 0) (v.val 1)
  · simp [selected,inClass,H,hf.mp H,latticeSeed,hv,latticeBase,complexSeed,positiveBase]
  · have hn : ¬ allowedRow N g ((primitivePairEquiv h).symm v) :=
      fun hallowed => H (hf.mpr hallowed)
    simp [selected,inClass,H,hn]

private def pairVec : ℤ × ℤ ≃ Vec := (finTwoArrowEquiv ℤ).symm

private theorem pairVec_apply (c d : ℤ) : pairVec (c,d) = ![c,d] := by
  ext i
  fin_cases i <;> rfl

theorem selected_summable (N : ℕ) (g h : SL(2,ℤ)) (z : ℍ) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun p : ℤ × ℤ => selected N g h z s ![p.1,p.2]) := by
  classical
  have hv : Summable (fun v : Vec => ‖selected N g h z s v‖) := by
    apply (seed_summable s.re hs z).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro v
    by_cases H : framedRow N g h (v 0) (v 1)
    · simp [selected,H,norm_latticeSeed z s hs]
    · simp [selected,H,← norm_latticeSeed z s hs]
  exact (pairVec.summable_iff.mpr hv.of_norm).congr
    (fun ⟨c,d⟩ => congrArg (selected N g h z s) (pairVec_apply c d))

def integerRow (N : ℕ) (g h : SL(2,ℤ)) (z : ℍ) (s : ℂ) (c : ℤ) :=
  ∑' d : ℤ, selected N g h z s ![c,d]

private theorem framed_neg (N : ℕ) (g h : SL(2,ℤ)) (c d : ℤ) :
    framedRow N g h (-c) (-d) ↔ framedRow N g h c d := by
  have H (a b : ℤ) (hr : framedRow N g h a b) : framedRow N g h (-a) (-b) := by
    obtain ⟨γ,hγ⟩ := hr
    refine ⟨gamma0NegOne N * γ,?_⟩
    change bottomRow (g⁻¹ * ((-1 : SL(2,ℤ)) * (γ : SL(2,ℤ))) * h) = _
    rw [neg_one_mul,mul_neg,neg_mul]
    have he : bottomRow (-(g⁻¹ * (γ : SL(2,ℤ)) * h)) =
        -bottomRow (g⁻¹ * (γ : SL(2,ℤ)) * h) := rfl
    rw [he,hγ]
    ext i
    fin_cases i <;> rfl
  exact ⟨fun hr => by simpa using H (-c) (-d) hr,H c d⟩

theorem integerRow_even (N : ℕ) (g h : SL(2,ℤ)) (z : ℍ) (s : ℂ) :
    Function.Even (integerRow N g h z s) := by
  classical
  intro c
  unfold integerRow
  rw [← (Equiv.neg ℤ).tsum_eq (fun d : ℤ => selected N g h z s ![-c,d])]
  apply tsum_congr
  intro d
  change selected N g h z s ![-c,-d] = selected N g h z s ![c,d]
  have hv : (![-c,-d] : Vec) = -![c,d] := by ext i; fin_cases i <;> rfl
  have hz : ((![-c,-d] : Vec) = 0) ↔ (![c,d] : Vec) = 0 := by rw [hv,neg_eq_zero]
  have hlin : ((-c : ℤ) : ℂ) * (z : ℂ) + ((-d : ℤ) : ℂ) =
      -((c : ℂ) * (z : ℂ) + (d : ℂ)) := by push_cast; ring
  have hb : latticeBase z ![-c,-d] = latticeBase z ![c,d] := by
    simp only [latticeBase,Matrix.cons_val_zero,Matrix.cons_val_one,hlin,norm_neg]
  simp only [selected,Matrix.cons_val_zero,Matrix.cons_val_one,framed_neg,latticeSeed,hb,hz]
  by_cases hf : framedRow N g h c d <;> by_cases hn : (![c,d] : Vec) = 0 <;> simp [*]

theorem all_integer_rows (N : ℕ) (hN : 0 < N) (g h : SL(2,ℤ)) (s : ℂ)
    (hs : 1 < s.re) (z : ℍ) :
    let Z := scaledPoint (cuspWidth N h) (cuspWidth_pos N hN h) z
    cuspEisenstein N g s (normalizedScaling N hN h • z) =
      (1/2 : ℂ)*widthFactor N g s * ∑' c : ℤ, integerRow N g h Z s c := by
  classical
  let Z := scaledPoint (cuspWidth N h) (cuspWidth_pos N hN h) z
  rw [parabolic_reindex]
  congr 1
  change (∑' v : PrimitivePair, inClass N g h v * complexSeed Z v s) = _
  simp_rw [← primitive_selected N g h Z s]
  have hsupp : Function.support (selected N g h Z s) ⊆ gammaSet 1 1 0 := by
    intro v hv
    by_cases H : framedRow N g h (v 0) (v 1)
    · exact (mem_gammaSet_one v).mpr (framedRow_bezout N g h _ _ H)
    · exact False.elim (hv (by simp [selected,H]))
  rw [tsum_subtype_eq_of_support_subset hsupp,← pairVec.tsum_eq (selected N g h Z s)]
  change (∑' p : ℤ × ℤ, selected N g h Z s (pairVec p)) = _
  have He : (fun p : ℤ × ℤ => selected N g h Z s (pairVec p)) =
      fun p : ℤ × ℤ => selected N g h Z s ![p.1,p.2] :=
    funext (fun ⟨c,d⟩ => congrArg (selected N g h Z s) (pairVec_apply c d))
  rw [He]
  exact (selected_summable N g h Z s hs).tsum_prod

def incoming (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (s : ℂ) (y : ℝ) : ℂ :=
  if nativeFrameOrbit N h = nativeFrameOrbit N g then (y : ℂ)^s else 0

private theorem width_left_le (N : ℕ) (hN : 0 < N) (γ : CongruenceSubgroup.Gamma0 N)
    (g : SL(2, ℤ)) : cuspWidth N ((γ : SL(2, ℤ)) * g) ≤ cuspWidth N g := by
  apply cuspWidth_minimal N hN _ _ (cuspWidth_pos N hN g)
  have h := width_multiple_mem_gamma0 N hN g 1
  simp only [mul_one] at h
  have hc := (CongruenceSubgroup.Gamma0 N).mul_mem
    ((CongruenceSubgroup.Gamma0 N).mul_mem γ.property h)
    ((CongruenceSubgroup.Gamma0 N).inv_mem γ.property)
  simpa only [_root_.mul_inv_rev, mul_assoc] using hc

private theorem width_left (N : ℕ) (hN : 0 < N) (γ : CongruenceSubgroup.Gamma0 N)
    (g : SL(2, ℤ)) : cuspWidth N ((γ : SL(2, ℤ)) * g) = cuspWidth N g := by
  refine le_antisymm (width_left_le N hN γ g) ?_
  simpa only [Subgroup.coe_inv, inv_mul_cancel_left] using
    width_left_le N hN γ⁻¹ ((γ : SL(2, ℤ)) * g)

private theorem width_right (N : ℕ) (g : SL(2, ℤ)) (k : ℤ) :
    cuspWidth N (g * ModularGroup.T ^ k) = cuspWidth N g := by
  have hc : (g * ModularGroup.T ^ k) 1 0 = g 1 0 := by
    rw [coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply]
    simp [Fin.sum_univ_two]
  unfold cuspWidth
  rw [hc]

private theorem incoming_width_scalar (s : ℂ) {w y : ℝ} (hw : 0 < w) (hy : 0 < y) :
    (1/2 : ℂ) * Complex.exp (-s * (Real.log w : ℂ)) *
      (Complex.exp (s * (Real.log (w*y) : ℂ)) + Complex.exp (s * (Real.log (w*y) : ℂ))) =
        (y : ℂ)^s := by
  rw [Real.log_mul hw.ne' hy.ne', Complex.ofReal_add,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le]
  calc
    _ = Complex.exp (-s * (Real.log w : ℂ)) *
        Complex.exp (s * ((Real.log w : ℂ) + (Real.log y : ℂ))) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 1
      ring

theorem axis (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ)) (s : ℂ)
    (y : ℝ) (hy : 0 < y) (x : ℝ) :
    let Z := scaledPoint (cuspWidth N h) (cuspWidth_pos N hN h) (horizontalPoint y hy x)
    (1/2 : ℂ)*widthFactor N g s*integerRow N g h Z s 0 = incoming N g h s y := by
  classical
  let w := cuspWidth N h
  have hw : 0 < (w : ℝ) := by exact_mod_cast cuspWidth_pos N hN h
  let Z := scaledPoint w (cuspWidth_pos N hN h) (horizontalPoint y hy x)
  have ha : integerRow N g h Z s 0 =
      selected N g h Z s zeroFirstPlus.1 + selected N g h Z s zeroFirstMinus.1 := by
    unfold integerRow
    rw [tsum_eq_sum (s := ({1,-1} : Finset ℤ))]
    · simp [zeroFirstPlus,zeroFirstMinus]
    · intro d hd
      have H : ¬ framedRow N g h 0 d := by
        intro hrow
        exact hd (by rcases framedRow_zero_unit N g h d hrow with rfl | rfl <;> simp)
      simp [selected,H]
  have hx : complexSeed Z zeroFirstPlus s = Complex.exp (s*(Real.log ((w : ℝ)*y) : ℂ)) ∧
      complexSeed Z zeroFirstMinus s = Complex.exp (s*(Real.log ((w : ℝ)*y) : ℂ)) := by
    simp [complexSeed,positiveBase,zeroFirstPlus,zeroFirstMinus,Z,scaledPoint_im,horizontalPoint]
  change (1/2 : ℂ)*widthFactor N g s*integerRow N g h Z s 0 = incoming N g h s y
  rw [ha,primitive_selected,primitive_selected,hx.1,hx.2,
    (class_zero_rows N g h).1,(class_zero_rows N g h).2]
  unfold incoming
  have horbit := nativeFrameOrbit_eq_iff N h g
  by_cases hc : rowClass N (matrixRow h⁻¹) = rowClass N (matrixRow g⁻¹)
  · obtain ⟨γ,k,hk⟩ := (frames_same_class_iff N g h).mp hc.symm
    have hwg : cuspWidth N h = cuspWidth N g := by
      rw [hk,width_right,width_left N hN γ g]
    simp only [if_pos hc, if_pos (horbit.mpr hc), one_mul]
    rw [widthFactor, ← hwg]
    exact incoming_width_scalar s hw hy
  · have hn : nativeFrameOrbit N h ≠ nativeFrameOrbit N g := fun hr => hc (horbit.mp hr)
    simp [hc,hn]

end
end ImbalancedChen.Part3.ActualParabolicScatteringRows20261110
