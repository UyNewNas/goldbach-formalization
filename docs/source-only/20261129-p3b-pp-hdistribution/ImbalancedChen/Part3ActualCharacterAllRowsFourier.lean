import ImbalancedChen.Part3ActualCharacterPoissonRows
import ImbalancedChen.Part3ActualCharacterLatticeHorizontal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual signed Young lattice Fourier integral, with absolute
interchange over both physical coordinates on the original period. -/
namespace ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110

noncomputable section
open Complex Set MeasureTheory UpperHalfPlane EisensteinSeries Filter
open scoped UpperHalfPlane BigOperators
open ActualCharacterLatticeCompletion20261110 ActualCharacterPoissonRows20261110
open RealEisensteinSeedConvergence CharacterEisensteinSeries CharacterEisensteinRowAction
open PrincipalRealPositiveC20261202 PowerSeedFourierLaplaceFubini
open NativeCuspComplexPowerFourier20261027 ComplexOrderKBridgeSourceOnly
open ComplexOrderKEntire20261025a

private def pairVec : ℤ × ℤ ≃ Vec where
  toFun p := ![p.1,p.2]
  invFun v := (v 0,v 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private def segment : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
private instance : IsFiniteMeasure segment := ⟨by simp [segment]⟩

def latticeFourier {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (y : ℝ) (hy : 0 < y) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, fourierPhase n x * latticeG hq χ s (horizontalPoint y hy x)

private theorem block_even {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (y : ℝ) (hy : 0 < y) (n : ℤ) :
    Function.Even (fun c : ℤ => blockFourier hq χ c s y hy n) := by
  intro c
  unfold blockFourier
  apply intervalIntegral.integral_congr
  intro x _
  change fourierPhase n x *
    (∑' d : ℤ, latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s ![-c,d]) =
    fourierPhase n x *
    (∑' d : ℤ, latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s ![c,d])
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq (fun d : ℤ =>
    latticeTerm χ (scaledPoint q hq (horizontalPoint y hy x)) s ![-c,d])]
  apply tsum_congr
  intro d
  let z := scaledPoint q hq (horizontalPoint y hy x)
  change latticeTerm χ z s ![-c,-d] = latticeTerm χ z s ![c,d]
  have hv : (![-c,-d] : Vec) = -![c,d] := by ext i; fin_cases i <;> rfl
  have hbase : latticeBase z ![-c,-d] = latticeBase z ![c,d] := by
    simp only [latticeBase,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_neg,
      neg_mul,← neg_add,norm_neg]
  simp only [latticeTerm,Matrix.cons_val_zero,Matrix.cons_val_one,characterWeight_neg]
  congr 1
  unfold latticeSeed
  rw [hbase]
  simp only [hv,neg_eq_zero]

theorem block_zero {q : ℕ} (hq : 0 < q) (h1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (s : ℂ) (y : ℝ) (hy : 0 < y) (n : ℤ) :
    blockFourier hq χ 0 s y hy n = 0 := by
  simp [blockFourier,block,latticeTerm_zero_row h1]

/-- Absolute horizontal Fourier interchange for the character-weighted all-lattice
sum. Both positive and negative c are still present at this step. -/
theorem latticeFourier_all_c {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) (n : ℤ) :
    Summable (fun c : ℤ => blockFourier hq χ c s y hy n) ∧
    latticeFourier hq χ s y hy n =
      (1 / 2 : ℂ) * ∑' c : ℤ, blockFourier hq χ c s y hy n := by
  classical
  let z (x : ℝ) := scaledPoint q hq (horizontalPoint y hy x)
  let F (p : ℤ × ℤ) (x : ℝ) := fourierPhase n x * latticeTerm χ (z x) s (pairVec p)
  let M (p : ℤ × ℤ) := horizontalLatticeMajorant q hq s.re 1 y hy (pairVec p)
  have hM : Summable M := pairVec.summable_iff.mpr
    (horizontalLatticeMajorant_summable q hq s.re 1 y hs hy)
  have hbound (p : ℤ × ℤ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : ‖F p x‖ ≤ M p := by
    have hx' : |x| ≤ (1 : ℝ) := by rw [abs_of_pos hx.1]; exact hx.2
    dsimp only [F]
    rw [norm_mul,fourierPhase_norm,one_mul]
    exact latticeTerm_horizontal_norm_le hq χ s hs 1 y hy (pairVec p) hx'
  have hmeas (p : ℤ × ℤ) : Measurable (F p) := by
    have hφ : Continuous (fourierPhase n) := by unfold fourierPhase; fun_prop
    exact (hφ.mul (latticeTerm_horizontal_continuous hq χ s y hy (pairVec p))).measurable
  have hmass : segment.real univ = 1 := by simp [segment,measureReal_def]
  have hbae (p : ℤ × ℤ) : ∀ᵐ x ∂segment, ‖F p x‖ ≤ M p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hbound p hx
  have hint (p : ℤ × ℤ) : Integrable (F p) segment :=
    Integrable.of_bound (hmeas p).aestronglyMeasurable (M p) (hbae p)
  have hnorm : Summable (fun p : ℤ × ℤ => ∫ x, ‖F p x‖ ∂segment) := by
    apply hM.of_nonneg_of_le (fun p => integral_nonneg (fun x => norm_nonneg _))
    intro p
    simpa only [integral_const,hmass,one_smul] using
      integral_mono_ae (hint p).norm (integrable_const (M p)) (hbae p)
  let a (p : ℤ × ℤ) := ∫ x, F p x ∂segment
  have ha : Summable a := (hnorm.of_nonneg_of_le (fun p => norm_nonneg (a p))
    (fun p => norm_integral_le_integral_norm _)).of_norm
  have hc (c : ℤ) : (∑' d : ℤ, a (c,d)) = blockFourier hq χ c s y hy n := by
    rw [blockFourier,intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    change (∑' d : ℤ, ∫ x, F (c,d) x ∂segment) = _
    rw [integral_tsum_of_summable_integral_norm (fun d => hint (c,d)) (hnorm.prod_factor c)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [F,block,tsum_mul_left,z]
    rfl
  refine ⟨ha.prod.congr hc,?_⟩
  rw [latticeFourier,intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ x, (1 / 2 : ℂ) * ∑' p : ℤ × ℤ, F p x ∂segment := by
      apply integral_congr_ae
      filter_upwards [] with x
      unfold F latticeG
      rw [tsum_mul_left,pairVec.tsum_eq]
      ring
    _ = (1 / 2 : ℂ) * ∑' p : ℤ × ℤ, a p := by
      rw [integral_const_mul,← integral_tsum_of_summable_integral_norm hint hnorm]
    _ = _ := by rw [ha.tsum_prod]; simp_rw [hc]

theorem latticeFourier_nat_c {q : ℕ} (hq : 0 < q) (h1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) (n : ℤ) :
    latticeFourier hq χ s y hy n = ∑' c : ℕ, blockFourier hq χ c s y hy n := by
  obtain ⟨hS,hE⟩ := latticeFourier_all_c hq χ s hs y hy n
  have h0 := block_zero hq h1 χ s y hy n
  rw [hE,tsum_int_eq_zero_add_two_mul_tsum_pnat (block_even hq χ s y hy n) hS,
    h0,zero_add,nsmul_eq_mul]
  have hp : (∑' c : ℕ+, blockFourier hq χ (c : ℕ) s y hy n) =
      ∑' c : ℕ, blockFourier hq χ c s y hy n :=
    tsum_pnat_eq_tsum_of_eq_zero
      (f := fun c : ℕ => blockFourier hq χ (c : ℤ) s y hy n)
      (by simpa only [Nat.cast_zero] using h0)
  rw [hp]
  ring

end
end ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110
