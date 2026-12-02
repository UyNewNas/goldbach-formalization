import ImbalancedChen.P3BM001ActualSquareE2W4PoissonFullModuli
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp

/-! F041: the actual separated W4 input in the normalized cusp-one
geometric sum, with the positive first index and the original signed
second index transported by the simultaneous-sign involution. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier OriginalSmoothPoissonTail
open ActualPoissonNormalizedFSourceOnly OriginalNonzeroCuspOneSource20261102
open P3Period64NativeReconstructionSourceOnly (actualCoeff spectralMode spectralTest)
open P3NativePeriod64SamplingSourceOnly (D4)
open scoped BigOperators
open private f041SignedPoisson_ratios from ImbalancedChen.P3BM001ActualSquareE2W4PoissonSeparation
open private f041PosOfDyadicRatio from ImbalancedChen.P3BM001ActualSquareE2W4PoissonFullModuli

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

/-- The literal geometric side to be consumed by the signed fixed-cusp
Kuznetsov formula. The inverse cusp phase lies in the beta coefficient;
the positive first index still has the same common interval and phase. -/
theorem f041ActualBeta_signedPoissonBlock_hasSum_fullCusp
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j J₀ : ℕ) (negativeM : Bool) (ha : a.residue ≠ 0) :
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
          phase (-(h : ℝ) / z)) *
          phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
          ∑' c : ℕ, if hgate : 0 < c ∧ q.2.Coprime c then
            letI : NeZero c := ⟨hgate.1.ne'⟩
            ((1 / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
              spectralTest l Y₀ (spectralArgument 1 n h.natAbs z c) *
              cuspOneMatrixSum q.2 c hgate.2 (n : ℤ) h
          else 0)
      (∑ q ∈ T, β q * f041BetaKernelSignedPoissonBlock a p q X j negativeM) := by
  intro T β D C P A I σ Y₀
  apply (f041ActualBeta_signedPoissonBlock_hasSum_fullModuli a k S i y p₁ t₀ H p
    Y Z negativeU X j J₀ negativeM ha).congr_fun
  intro l
  apply congrArg (fun total : ℂ => actualCoeff (P * D / C) σ l * ((D * Real.sqrt Z : ℝ) : ℂ) * total)
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro n hn
  let u : ℝ := q.1.natAbs
  let z : ℝ := q.2
  let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
  let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
  let βphase := β q * phase ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z))
  let mphase := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
  let cusp (c : ℕ) : ℂ := if hgate : 0 < c ∧ q.2.Coprime c then
    letI : NeZero c := ⟨hgate.1.ne'⟩
    ((1 / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
      spectralTest l Y₀ (spectralArgument 1 n h.natAbs z c) *
      cuspOneMatrixSum q.2 c hgate.2 (n : ℤ) h
    else 0
  let original (c : ℕ) : ℂ := if 0 < c ∧ q.2.Coprime c then
    ((1 / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
      spectralMode l (spectralArgument A n u z c / Y₀) *
      kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1)
    else 0
  have hZRatio := (f041SignedPoisson_ratios a k S i y H p Y Z negativeU hq X j hn).2.2
  have hzReal : 0 < (q.2 : ℝ) := (f041PosOfDyadicRatio (Nat.cast_nonneg _) hZRatio).1
  have hz : 0 < q.2 := by exact_mod_cast hzReal
  have hAbs : (h.natAbs : ℝ) = A * u := by
    dsimp only [h, A, u]
    cases negativeM <;> simp [Int.natAbs_mul]
  have hArg (c : ℕ) : spectralArgument 1 n h.natAbs z c = spectralArgument A n u z c := by
    have hmul : (1 : ℝ) * (n : ℝ) * (h.natAbs : ℝ) = A * n * u := by rw [hAbs]; ring
    simp only [spectralArgument, hmul]
  have hCusp : (∑' c, original c) = phase (-(h : ℝ) / z) * ∑' c, cusp c := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro c
    by_cases hgate : 0 < c ∧ q.2.Coprime c
    · let : NeZero c := ⟨hgate.1.ne'⟩
      simp only [original, cusp, if_pos hgate, dif_pos hgate, spectralTest, hArg]
      rw [show kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1) =
          phase (-(h : ℝ) / z) * cuspOneMatrixSum q.2 c hgate.2 (n : ℤ) h from
        f041SignedPoissonKloosterman_eq_positive_cuspOne a q c n hz hgate.2 negativeM]
      ring
    · simp only [original, cusp, if_neg hgate, dif_neg hgate, mul_zero]
  change (βphase * phase (-(h : ℝ) / z)) * mphase * (∑' c, cusp c) =
    βphase * mphase * (∑' c, original c)
  rw [hCusp]
  ring

end
end ImbalancedChen.Part3.M001
