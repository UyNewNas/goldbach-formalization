import ImbalancedChen.Part3ActualCharacterLatticeTerm
import ImbalancedChen.Part3PrincipalRealPositiveC
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform domination and the true continuous, period-one horizontal trace
of the original signed character lattice in its initial half-plane. -/
namespace ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110
noncomputable section
open Complex Set Filter MeasureTheory EisensteinSeries
open scoped UpperHalfPlane Topology MatrixGroups
open CharacterEisensteinSeries CharacterEisensteinRowAction
open RealEisensteinSeedConvergence PrincipalRealPositiveC20261202

def horizontalLatticeMajorant (q : ℕ) (hq : 0 < q) (s A y : ℝ) (hy : 0 < y)
    (v : Vec) : ℝ :=
  (((q : ℝ)*y)^s * EisensteinSeries.r ⟨⟨(q : ℝ)*A,(q : ℝ)*y⟩,
    mul_pos (Nat.cast_pos.mpr hq) hy⟩ ^ (-(2*s))) * ‖v‖ ^ (-(2*s))

theorem horizontalLatticeMajorant_summable (q : ℕ) (hq : 0 < q) (s A y : ℝ)
    (hs : 1 < s) (hy : 0 < y) : Summable (horizontalLatticeMajorant q hq s A y hy) :=
  (EisensteinSeries.summable_one_div_norm_rpow (by linarith only [hs] : 2 < 2*s)).mul_left _

theorem latticeTerm_horizontal_norm_le {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) (A y : ℝ) (hy : 0 < y) (v : Vec) {x : ℝ} (hx : |x| ≤ A) :
    ‖latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s v‖ ≤
      horizontalLatticeMajorant q hq s.re A y hy v := by
  let z := scaledPoint q hq (horizontalPoint y hy x)
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have him : z.im = (q : ℝ)*y := scaledPoint_im q hq _
  have hre : z.re = (q : ℝ)*x := by
    simpa [z,horizontalPoint,Complex.mul_re] using
      congrArg Complex.re (scaledPoint_coe q hq (horizontalPoint y hy x))
  have hz : z ∈ UpperHalfPlane.verticalStrip ((q : ℝ)*A) ((q : ℝ)*y) := by
    change |z.re| ≤ (q : ℝ)*A ∧ (q : ℝ)*y ≤ z.im
    rw [hre,him,abs_mul,abs_of_pos hqR]
    exact ⟨mul_le_mul_of_nonneg_left hx hqR.le,le_rfl⟩
  have H := seed_bound_on_boundedStrip s.re hs ((q : ℝ)*A) ((q : ℝ)*y) ((q : ℝ)*y)
    (mul_pos hqR hy) v z hz him.le
  change ‖latticeTerm χ z s v‖ ≤ _
  rw [latticeTerm,norm_mul,norm_latticeSeed z s hs]
  exact (mul_le_of_le_one_left (by unfold seed; positivity)
    (characterWeight_norm_le_one χ _ _)).trans H

private theorem scaledHorizontal_coe {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (scaledPoint q hq (horizontalPoint y hy x) : ℂ) = (q : ℂ)*(⟨x,y⟩ : ℂ) :=
  scaledPoint_coe q hq _

theorem latticeTerm_horizontal_continuous {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (y : ℝ) (hy : 0 < y) (v : Vec) :
    Continuous (fun x => latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s v) := by
  by_cases hv : v = 0
  · simpa [latticeTerm,latticeSeed,hv] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  let z (x : ℝ) := scaledPoint q hq (horizontalPoint y hy x)
  let L (x : ℝ) := (v 0 : ℂ)*(z x : ℂ)+(v 1 : ℂ)
  have hL : Continuous L := by
    dsimp [L,z]
    simp_rw [scaledHorizontal_coe hq hy]
    have H : Continuous (fun x : ℝ => (⟨x,y⟩ : ℂ)) := by
      have he : (fun x : ℝ => (⟨x,y⟩ : ℂ)) = fun (x : ℝ) => (x : ℂ) + (y : ℂ)*Complex.I := by
        funext x
        apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
      rw [he]
      exact Complex.continuous_ofReal.add_const _
    exact (continuous_const.mul (continuous_const.mul H)).add_const _
  have hden (x : ℝ) : ‖L x‖^2 ≠ 0 := by
    have hp := latticeBase_pos (z x) hv
    change 0 < (z x).im / ‖L x‖^2 at hp
    intro h
    simp [h] at hp
  have hbase : Continuous (fun x => latticeBase (z x) v) := by
    change Continuous (fun x => (z x).im / ‖L x‖^2)
    have him (x : ℝ) : (z x).im = (q : ℝ)*y := scaledPoint_im q hq _
    simp_rw [him]
    exact continuous_const.div (hL.norm.pow 2) hden
  have hlog : Continuous (fun x => Real.log (latticeBase (z x) v)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (Real.continuousAt_log (latticeBase_pos (z x) hv).ne').comp'
      (f := fun w => latticeBase (z w) v) (x := x) hbase.continuousAt
  change Continuous (fun x => latticeTerm χ (z x) s v)
  simp only [latticeTerm,latticeSeed,if_neg hv]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp hlog)))

/-- Actual continuity on the entire physical line, using a bounded-strip
majorant at each point of the original lattice sum. -/
theorem latticeG_horizontal_continuous {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    Continuous (fun x => latticeG hq χ s (horizontalPoint y hy x)) := by
  unfold latticeG
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]
  intro x
  let A := |x|+1
  have H := tendstoUniformlyOn_tsum
    (horizontalLatticeMajorant_summable q hq s.re A y hs hy)
    (f := fun v w => latticeTerm χ (scaledPoint q hq (horizontalPoint y hy w)) s v)
    (s := Icc (-A) A) (fun v w hw =>
      latticeTerm_horizontal_norm_le hq χ s hs A y hy v (abs_le.mpr hw))
  have hc := H.continuousOn (Frequently.of_forall (fun F =>
    continuousOn_finsetSum F (fun v _ => (latticeTerm_horizontal_continuous hq χ s y hy v).continuousOn)))
  exact hc.continuousAt (Icc_mem_nhds (by dsimp [A]; linarith [neg_abs_le x])
    (by dsimp [A]; linarith [le_abs_self x]))

private theorem latticeTerm_translate {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (y : ℝ) (hy : 0 < y) (x : ℝ) (c d : ℤ) :
    latticeTerm χ (scaledPoint q hq (horizontalPoint y hy (x+1))) s ![c,d] =
      latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s ![c,d+c*q] := by
  let z₀ := scaledPoint q hq (horizontalPoint y hy x)
  let z₁ := scaledPoint q hq (horizontalPoint y hy (x+1))
  have hZ : (z₁ : ℂ) = (z₀ : ℂ) + (q : ℂ) := by
    dsimp [z₀,z₁]
    have hP : (⟨x+1,y⟩ : ℂ) = (⟨x,y⟩ : ℂ)+1 := by apply Complex.ext <;> simp
    rw [scaledHorizontal_coe hq hy,scaledHorizontal_coe hq hy,hP,mul_add,mul_one]
  have hY : z₁.im = z₀.im := by
    dsimp [z₀,z₁]
    rw [scaledPoint_im,scaledPoint_im]
    rfl
  have hzero : (![c,d] : Vec) = 0 ↔ (![c,d+c*q] : Vec) = 0 := by
    constructor
    · intro h
      have hc : c = 0 := congrFun h 0
      have hd : d = 0 := congrFun h 1
      ext i; fin_cases i <;> simp [hc,hd]
    · intro h
      have hc : c = 0 := congrFun h 0
      have hd : d + c*q = 0 := congrFun h 1
      simp only [hc,zero_mul,add_zero] at hd
      ext i; fin_cases i <;> simp [hc,hd]
  have hbase : latticeBase z₁ ![c,d] = latticeBase z₀ ![c,d+c*q] := by
    simp only [latticeBase,Matrix.cons_val_zero,Matrix.cons_val_one,hY,hZ,Int.cast_add,
      Int.cast_mul,Int.cast_natCast]
    congr 3
    ring
  change latticeTerm χ z₁ s ![c,d] = latticeTerm χ z₀ s ![c,d+c*q]
  simp only [latticeTerm,latticeSeed,hbase,hzero,characterWeight,Matrix.cons_val_zero,
    Matrix.cons_val_one,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,add_zero]

/-- Period one follows by the exact reindexing d ↦ d+cq of the whole second
coordinate, in particular preserving its signed character value modulo q. -/
theorem latticeG_horizontal_periodic {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (y : ℝ) (hy : 0 < y) :
    Function.Periodic (fun x => latticeG hq χ s (horizontalPoint y hy x)) 1 := by
  intro x
  let e : ℤ × ℤ ≃ ℤ × ℤ := {
    toFun := fun p => (p.1,p.2+p.1*q)
    invFun := fun p => (p.1,p.2-p.1*q)
    left_inv := fun ⟨c,d⟩ => by simp
    right_inv := fun ⟨c,d⟩ => by simp }
  let P := (finTwoArrowEquiv ℤ).symm
  change (1 / 2 : ℂ) * (∑' v : Vec, latticeTerm χ
    (scaledPoint q hq (horizontalPoint y hy (x+1))) s v) =
    (1 / 2 : ℂ) * (∑' v : Vec, latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s v)
  apply congrArg (fun B : ℂ => (1 / 2 : ℂ)*B)
  calc
    _ = ∑' p : ℤ × ℤ, latticeTerm χ (scaledPoint q hq (horizontalPoint y hy (x+1))) s (P p) :=
      (P.tsum_eq _).symm
    _ = ∑' p : ℤ × ℤ, latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s (P (e p)) :=
      tsum_congr (fun p => latticeTerm_translate hq χ s y hy x p.1 p.2)
    _ = ∑' p : ℤ × ℤ, latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s (P p) :=
      e.tsum_eq (fun p : ℤ × ℤ =>
        latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s (P p))
    _ = _ := P.tsum_eq _

end
end ImbalancedChen.Part3.ActualCharacterLatticeCompletion20261110
