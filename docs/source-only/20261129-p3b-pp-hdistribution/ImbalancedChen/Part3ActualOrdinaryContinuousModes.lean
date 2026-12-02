import ImbalancedChen.Part3ActualIncomingFourierSection
import ImbalancedChen.Part3ActualEisensteinOrdinaryGrowth
import ImbalancedChen.Part3ActualCharacterOriginalCuspFourier
import ImbalancedChen.Part3ActualPrincipalSignedDilation
import ImbalancedChen.Part3ActualPrincipalFrickeDilation

/-! The original two physical rows of each ordinary oldform. Both branches
retain the signed observed mode, the complementary legal dilation and
the physical cusp-one phase. -/
namespace ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110

noncomputable section
open Complex Set Filter Topology UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualYoungCriticalD20261110 ActualCriticalCuspEvaluation20261110
open ActualCharacterCriticalFamily20261110 ActualCharacterOriginalCuspFourier20261110
open ActualPrincipalOldformRemoval20261102r ActualPrincipalCuspOneRemoval20261102r
open ActualFrickeCuspPhase20261025a ActualContinuousSpatialProfiles20261110
open ComplexOrderKBridgeSourceOnly FiniteLevelEisensteinOldforms20261025a LevelOldformFricke20261026a
open CompletedActualEisensteinIdentity20261025a FrickeNormalizer Gamma0DegeneracyMapSourceOnly
open PowerSeedFourierLaplaceFubini CompletedKWeightedIntegral20261026b
open PrincipalRealPositiveC20261202 (horizontalPoint)
open FiniteLevelEisensteinOldforms20261025a (pnatDilate)
open ActualPrincipalOldformRemoval20261102r (pnatDilate_eq_degeneracy)

def infR {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (d : ℕ+) (n : ℤ) (t : ℝ) : ℂ :=
  if q = 1 then principalFactor (criticalPoint t) * principalDilationAmplitude d n.natAbs (criticalPoint t)
  else infinityK χ d n (criticalPoint t)/2

def cuspR {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (e : ℕ+) (n : ℤ) (t : ℝ) : ℂ :=
  sourceCuspPhase N n*(χ (-1 : ZMod q)*infR χ e n t)

private theorem t_ne (t : ℝ) : criticalPoint t ≠ 0 ∧ criticalPoint t ≠ 1 := by
  constructor <;> intro he <;> have h := congrArg Complex.re he <;> norm_num [criticalPoint,Complex.mul_re] at h

private theorem phase_eq (n : ℤ) (x : ℝ) : fourierPhase n x = integerPhase (-n) x := by
  unfold fourierPhase integerPhase
  congr 1
  push_cast
  ring

theorem incoming_fricke {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (N : ℕ) (hN : 0 < N) (d : ℕ+) (hle : q^2*(d : ℕ) ∣ N) (t : ℝ) (z : ℍ) :
    incoming χ d t (frickeSL N hN • z) =
      χ (-1 : ZMod q)*incoming χ (complement N q hN (NeZero.pos q) d hle) t z := by
  by_cases h : q = 1
  · subst q
    have hd : (d : ℕ) ∣ N := by simpa using hle
    have he : complement N 1 hN (NeZero.pos 1) d hle = complementaryIndex N hN d hd := by
      apply Subtype.ext
      simp [complement,complementaryIndex]
    have H := completed_levelOne_fricke_integer N hN d hd (criticalPoint t) (t_ne t).1 (t_ne t).2 z
    simp only [incoming,ordinary,if_true,principalOrdinary,he,← pnatDilate_eq_degeneracy,H,
      Subsingleton.elim (-1 : ZMod 1) 1,map_one,one_mul]
  · simpa only [incoming,ordinary,if_neg h,oldform] using
      oldform_fricke (NeZero.pos q) h χ hχ N hN d hle (criticalPoint t) z

theorem incoming_horizontal_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (d : ℕ+) (t y : ℝ) (hy : 0 < y) :
    Continuous (fun x : ℝ => incoming χ d t (horizontalPoint y hy x)) := by
  have hZ : Continuous (horizontalPoint y hy) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (⟨x,y⟩ : ℂ))
    have e : (fun x : ℝ => (⟨x,y⟩ : ℂ)) =
        fun x : ℝ => (x : ℂ) + (y : ℂ)*Complex.I := by
      funext x
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [e]
    exact Complex.continuous_ofReal.add_const _
  exact (incoming_spatial χ d t).comp hZ

private theorem principal_signed_integral (d : ℕ+) (n : ℤ) (hn : n ≠ 0) (t y : ℝ) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, fourierPhase n x*completedActualEisenstein (criticalPoint t)
      (pnatDilate d (horizontalPoint y hy x))) =
        radial n t y*principalDilationAmplitude d n.natAbs (criticalPoint t) := by
  let ε : ℤ := if n < 0 then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by by_cases h : n < 0 <;> simp [ε,h]
  have he : ε*(n.natAbs : ℤ) = -n := by
    by_cases h : n < 0
    · simp [ε,h,abs_of_neg h]
    · simp [ε,h,abs_of_nonneg (le_of_not_gt h)]
  have hnR : (n.natAbs : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have H := completed_integer_fourier_eq_principalAmplitude d n.natAbs (Int.natAbs_pos.mpr hn)
    (criticalPoint t) y hy ε hε
  rw [he,hnR] at H
  calc
    _ = ∫ x in (0 : ℝ)..1, completedActualEisenstein (criticalPoint t)
          (pnatDilate d (horizontalPoint y hy x))*integerPhase (-n) x := by
      apply intervalIntegral.integral_congr
      intro x _
      change fourierPhase n x * _ = _ * integerPhase (-n) x
      rw [phase_eq,mul_comm]
    _ = _ := by rw [H,radial]; ring

theorem incoming_infinity_mode {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (d : ℕ+) (n : ℤ) (hn : n ≠ 0) (t y : ℝ) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, fourierPhase n x*incoming χ d t (horizontalPoint y hy x)) =
      radial n t y*infR χ d n t := by
  by_cases h : q = 1
  · subst q
    have H (x : ℝ) : fourierPhase n x*incoming χ d t (horizontalPoint y hy x) =
      principalFactor (criticalPoint t)*(fourierPhase n x*completedActualEisenstein (criticalPoint t)
        (pnatDilate d (horizontalPoint y hy x))) := by
      simp only [incoming,ordinary,if_true,principalOrdinary,principalFactor,pnatDilate_eq_degeneracy]
      ring
    simp_rw [H]
    rw [intervalIntegral.integral_const_mul,principal_signed_integral d n hn t y hy,infR,if_pos rfl]
    ring
  · simp only [incoming,ordinary,if_neg h,infR]
    change (∫ x in (0 : ℝ)..1,fourierPhase n x*oldform χ d (criticalPoint t) (horizontalPoint y hy x)) = _
    rw [infinity_fourier χ d (criticalPoint t) y hy n hn,radial]
    ring

def dilationR {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 0 < N)
    (d : ℕ+) (hle : q^2*(d : ℕ) ∣ N) (one : Bool) (n : ℤ) (t : ℝ) : ℂ :=
  if one then cuspR χ N (complement N q hN (NeZero.pos q) d hle) n t else infR χ d n t

theorem incoming_mode {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (N : ℕ) (hN : 0 < N) (d : ℕ+) (hle : q^2*(d : ℕ) ∣ N) (one : Bool)
    (n : ℤ) (hn : n ≠ 0) (t y : ℝ) (hy : 0 < y) :
    sectionMode N hN one (incoming χ d t) n y hy = radial n t y*dilationR χ N hN d hle one n t := by
  cases one
  · exact incoming_infinity_mode χ d n hn t y hy
  · simp only [sectionMode,dilationR,if_true,cuspR,incoming_fricke χ hχ N hN d hle]
    simp_rw [mul_left_comm (fourierPhase n _) (χ (-1 : ZMod q))]
    rw [intervalIntegral.integral_const_mul,incoming_infinity_mode χ _ n hn t y hy]
    ring
end
end ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110
