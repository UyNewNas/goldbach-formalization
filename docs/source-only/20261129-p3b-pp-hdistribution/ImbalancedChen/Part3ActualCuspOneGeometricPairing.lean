import ImbalancedChen.Part3ActualCuspOneFrickeVector
import ImbalancedChen.Part3ActualMarkedFrickeFiber
import Batteries.Tactic.OpenPrivate

/-! The original oriented infinity/one geometry, with its signed indices,
level-one diagonal and full positive-denominator series. -/

namespace ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112

noncomputable section
open Set Filter MeasureTheory
open Gamma0QuotientCellPushforward20261025a Gamma0ActualParabolicUnfolding20261025a
open InfinityZeroActualQuotientGeometricAssembly20261026b
open InfinityZeroActualFiberGeometricPair20261026a
open InfinityZeroActualFiniteGeometricAssembly20261026b ActualCompactBruhatAllModuli20261025a
open ActualCompactBruhatKernel20261025a ActualInfinityKloostermanSeed20261025a
open CompactCuspParabolicL220261025a CompactCuspGeometricFubini20261025a
open ActualContinuousPoincarePairing20261110
open OriginalNonzeroCuspOneSource20261102 OriginalSmoothPoissonTail
open P3Period64NativeReconstructionSourceOnly (e)
open private star_kloosterman from ImbalancedChen.Part3ActualMarkedFrickeFiber

def sourceDiagonal (N : ℕ) (m n : ℤ) (ψ φ : ℝ → ℂ) : ℂ :=
  P3Period64NativeReconstructionSourceOnly.e ((n : ℝ)/(N : ℝ))*star (if N=1 ∧ m=n then ∫ y : ℝ,radialWeight ψ y*φ y else 0)

def sourceOrbit (N : ℕ) (m n : ℤ) (ψ φ : ℝ → ℂ) (d : ℕ+) : ℂ :=
  (if hd : N.Coprime (d : ℕ) then cuspOneMatrixSum N d hd m n else 0) *
    star (∫ x : ℝ,∫ y : ℝ,mixedOrbitKernel N d m n ψ φ (x,y))

/-- The complete positive-modulus series in the original orientation.
Compact height support supplies a common physical cutoff for the
denominator fibers before the horizontal and vertical integrations. -/
theorem signed_geometric_pair (N : ℕ) [NeZero N] (m n : ℤ) (ψ φ : ℝ → ℂ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hpψ : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hpφ : tsupport φ ⊆ Ioi (0 : ℝ)) :
    Summable (sourceOrbit N m n ψ φ) ∧
      (∫ q,star (originalPoincare N true n φ q)*originalPoincare N false m ψ q ∂carrierPushforward N) =
        sourceDiagonal N m n ψ φ + ∑' d : ℕ+,sourceOrbit N m n ψ φ d := by
  classical
  let hN := NeZero.pos N
  let E := P3Period64NativeReconstructionSourceOnly.e ((n : ℝ)/(N : ℝ))
  let R := fun d : ℕ+ => ∫ y,mixedFiberPairSlice N hN d m n ψ φ y
  have orient (d : ℕ+) : E*star (R d)=sourceOrbit N m n ψ φ d := by
    dsimp only [R,sourceOrbit]
    rw [integrated_actualMixedFiber_eq_geometric N hN d m n ψ φ hψ hcψ hpψ hφ hcφ hpφ]
    by_cases hd : N.Coprime (d : ℕ)
    · rw [if_pos hd, dif_pos hd, star_mul, star_kloosterman,
        neg_mul, neg_neg, neg_neg,
        cuspOneMatrixSum_eq_phase_mul_kloosterman N d hN hd m n]
      dsimp only [E]
      ring
    · simp only [if_neg hd,dif_neg hd,zero_mul,star_zero,mul_zero]
  obtain ⟨a,ha,hfloorφ⟩ := radial_support_positive_floor φ hcφ hpφ
  obtain ⟨b,hb,hfloorψ⟩ := radial_support_positive_floor ψ hcψ hpψ
  obtain ⟨C,hC⟩ := exists_positive_modulus_cutoff a b ha hb
  let S := Finset.Icc (1 : ℕ+) C
  have finite : HasSum (sourceOrbit N m n ψ φ) (∑ d ∈ S,sourceOrbit N m n ψ φ d) := by
    apply hasSum_sum_of_ne_finset_zero
    intro d hd
    have hCd : C<d := lt_of_not_ge (fun h => hd (Finset.mem_Icc.mpr ⟨d.property,h⟩))
    have Z := mixedFiberPairSlice_zero_of_large N hN d m n ψ φ a b ha hb hfloorφ hfloorψ
      (mixed_large_of_cutoff N hN a b ha hb C d hC hCd)
    rw [← orient]
    simp only [R,Z,integral_zero,star_zero,mul_zero]
  refine ⟨finite.summable,?_⟩
  have hd : Integrable (fun y => if N=1 ∧ m=n then radialWeight ψ y*φ y else 0) := by
    by_cases h : N=1 ∧ m=n
    · simp only [if_pos h]
      exact ((radialWeight_continuous ψ hψ hpψ).mul hφ).integrable_of_hasCompactSupport
        (radialWeight_hasCompactSupport ψ hcψ).mul_right
    · simp only [if_neg h]
      exact integrable_zero _ _ _
  have H : (∫ q,star (parabolicComplexPoincare N (fourierRadialSeed m ψ) q)*
      zeroCuspPoincare N hN n φ hcφ hpφ q ∂carrierPushforward N) =
      (if N=1 ∧ m=n then ∫ y : ℝ,radialWeight ψ y*φ y else 0)+∑ d ∈ S,R d := by
    rw [mixed_quotient_pairing_unfolding N hN m n ψ φ hψ hcψ hpψ hφ hcφ hpφ,
      mixed_strip_pairing_eq_integrated_slices N hN m n ψ φ hψ hcψ hpψ hφ hcφ hpφ,
      funext (mixedActualPairSlice_eq_finite N hN m n ψ φ hpψ hφ hcφ hpφ a b ha hb hfloorφ hfloorψ C hC)]
    have I (d : ℕ+) := mixedFiberPairSlice_integrable N hN d m n ψ φ hψ hcψ hpψ hφ hcφ hpφ
    rw [integral_add hd (integrable_finsetSum _ (fun d _ => I d)),integral_finsetSum _ (fun d _ => I d)]
    by_cases h : N = 1 ∧ m = n
    · simp only [if_pos h, R, S]
    · simp only [if_neg h, integral_zero, R, S]
  have swap : (∫ q,star (zeroCuspPoincare N hN n φ hcφ hpφ q)*originalPoincare N false m ψ q
      ∂carrierPushforward N) = star (∫ q,star (parabolicComplexPoincare N (fourierRadialSeed m ψ) q)*
        zeroCuspPoincare N hN n φ hcφ hpφ q ∂carrierPushforward N) := by
    change _ = (starRingEnd ℂ) (∫ q, star (parabolicComplexPoincare N (fourierRadialSeed m ψ) q) *
      zeroCuspPoincare N hN n φ hcφ hpφ q ∂carrierPushforward N)
    rw [← integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ (fun _ => by simp only [← Complex.star_def,star_mul,star_star] <;> rfl)
  have hF : MemLp (originalPoincare N false m ψ) 2 (carrierPushforward N) :=
    compactCuspPoincare_memLp_two N m ψ hψ hcψ hpψ
  rw [one_zero_pair N n φ hφ hcφ hpφ _ hF,
    swap,H,star_add,mul_add,star_sum,Finset.mul_sum,finite.tsum_eq]
  exact congrArg (fun z => sourceDiagonal N m n ψ φ+z) (Finset.sum_congr rfl (fun d _ => orient d))

end
end ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112
