import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeTensor
import ImbalancedChen.Part3OriginalHolomorphicModulusSplit

/-! The exact B15 positive geometric series written with its verified
holomorphic spectrum, original collision, and original residual series. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Finset CommonIntervalFourier ActualPoissonNormalizedFSourceOnly
open OriginalHolomorphicWeightSum20261112 (holSpectrum positive_modulus_split)
open ActualPositiveHolomorphicDiagonal20261112 (diagonalMoment)
open OriginalOppositeMarkedKuznetsov20261112 (modulusTerm)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest actualCoeff)
open scoped BigOperators
open private b15_scales_pos from ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeTensor

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

/-- The original beta, phase and Poisson block on the positive sign.
At each physical pair the odd J projection has been evaluated exactly,
with the entire remaining positive scalar series still present. -/
theorem f041ActualBeta_signedPoissonBlock_hasSum_positiveHolomorphic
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
              ∑' d : ℕ+, modulusTerm (OriginalPositiveStrip20261112.residual l Y₀) q.2 n h d
          else 0))
      (∑ q ∈ T, β q * f041BetaKernelSignedPoissonBlock a p q X j negativeM) := by
  intro T β D C P A I σ Y₀
  apply (f041ActualBeta_signedPoissonBlock_hasSum_fullCusp a k S i y p₁ t₀ H p
    Y Z negativeU X j J₀ negativeM ha).congr_fun
  intro l
  apply congrArg (fun total : ℂ => actualCoeff (P * D / C) σ l * ((D * Real.sqrt Z : ℝ) : ℂ) * total)
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hY,hZ,hz⟩ := b15_scales_pos a k S i y H p Y Z negativeU hq
  let : NeZero q.2 := ⟨hz.ne'⟩
  have hA : 0 < A := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hscale : 0 < Y₀ := by dsimp [Y₀, spectralScale, P, C]; positivity
  let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
  have hpos : 0 < h := by
    have hU := (Finset.mem_filter.mp hq).2.2.1
    let r := if negativeM then -a.residue else a.residue
    have hr : h = r * q.1 := by cases negativeM <;> simp [h, r, neg_mul]
    rw [hr]
    change (if negativeU then r < 0 else 0 < r) at hsign
    cases negativeU
    · exact mul_pos hsign hU
    · exact mul_pos_of_neg_of_neg hsign hU
  apply Finset.sum_congr rfl
  intro n hn
  have hnPos : 0 < n := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hn).1
  have Hsplit := (positive_modulus_split q.2 n hnPos hpos l hscale).2.2.2
  simp only [dif_pos hz]
  rw [← f041B15_modulusTerm_tsum_eq (spectralTest l Y₀) q.2 n h, Hsplit]

end
end ImbalancedChen.Part3.M001
