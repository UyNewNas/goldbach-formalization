import ImbalancedChen.P3BM001ActualSquareE2W4B15PositiveHolomorphic
import ImbalancedChen.Part3OriginalPositiveProjection

/-! The original positive B15 contour term at the same marks and moduli. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Finset CommonIntervalFourier ActualPoissonNormalizedFSourceOnly MeasureTheory
open OriginalHolomorphicWeightSum20261112 (holSpectrum)
open OriginalPositiveStrip20261112 (h residual original_projection)
open InfinityZeroActualFiberFourier20261026a (zeroModulus)
open ActualPositiveHolomorphicDiagonal20261112 (diagonalMoment)
open OriginalOppositeMarkedKuznetsov20261112 (modulusTerm)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest actualCoeff)
open scoped BigOperators
open private b15_scales_pos from ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeTensor

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem residual_modulus_eq_contour (l : D4 → ℤ) {Y : ℝ} (hY : 0 < Y)
    (z n : ℕ) (hz : 0 < z) (b : ℤ) (d : ℕ+) :
    modulusTerm (residual l Y) z n b d =
      modulusTerm (fun t => ∫ w : ℝ, h l Y w * (Real.cos (t * Real.cosh w) : ℂ)) z n b d := by
  by_cases hd : z.Coprime (d : ℕ)
  · have hD : 0 < zeroModulus z d :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hz)) (Nat.cast_pos.mpr d.property)
    have ht : 0 ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * (b.natAbs : ℝ)) / zeroModulus z d := by
      positivity
    simp only [modulusTerm, dif_pos hd, original_projection l hY ht]
  · simp [modulusTerm, hd]

/-- The original positive B15 block with its full holomorphic contribution,
original collision and actual contour integral, all at the same beta and phases. -/
theorem f041ActualBeta_signedPoissonBlock_hasSum_positiveContour
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j J₀ : ℕ) (negativeM : Bool) (ha : a.residue ≠ 0)
    (hsign : let r := if negativeM then -a.residue else a.residue
      if negativeU then r < 0 else 0 < r) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^j
    let A : ℝ := a.residue.natAbs
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let σ : ℝ := if negativeM then -1 else 1
    let Y₀ := spectralScale A P Y Z C
    HasSum (fun l : D4 → ℤ => actualCoeff (P * D / C) σ l * ((D * Real.sqrt Z : ℝ) : ℂ) *
      ∑ q ∈ T, ∑ n ∈ I,
        let u : ℝ := q.1.natAbs
        let z : ℝ := q.2
        let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
        (β q * phase ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z)) *
          phase (-(h : ℝ) / z)) * phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
          (if hz : 0 < q.2 then
            letI : NeZero q.2 := ⟨hz.ne'⟩
            let Φ := spectralTest l Y₀
            holSpectrum q.2 n h.natAbs Φ +
              (if q.2 = 1 ∧ (n : ℤ) = h then diagonalMoment 0 Φ / (2 * (Real.pi : ℂ)) else 0) +
              ∑' d : ℕ+, modulusTerm
                (fun t => ∫ w : ℝ, OriginalPositiveStrip20261112.h l Y₀ w *
                  (Real.cos (t * Real.cosh w) : ℂ)) q.2 n h d
          else 0))
      (∑ q ∈ T, β q * f041BetaKernelSignedPoissonBlock a p q X j negativeM) := by
  intro T β D C P A I σ Y₀
  apply (f041ActualBeta_signedPoissonBlock_hasSum_positiveHolomorphic a k S i y p₁ t₀ H p
    Y Z negativeU X j J₀ negativeM ha hsign).congr_fun
  intro l
  apply congrArg (fun total : ℂ => actualCoeff (P * D / C) σ l * ((D * Real.sqrt Z : ℝ) : ℂ) * total)
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hY,hZ,hz⟩ := b15_scales_pos a k S i y H p Y Z negativeU hq
  have hA : 0 < A := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hscale : 0 < Y₀ := by dsimp [Y₀, spectralScale, P, C]; positivity
  apply Finset.sum_congr rfl
  intro n _
  simp only [dif_pos hz]
  dsimp only [Y₀, A, P, C] at hscale ⊢
  simp_rw [residual_modulus_eq_contour l hscale q.2 n hz]
  rfl

end
end ImbalancedChen.Part3.M001
