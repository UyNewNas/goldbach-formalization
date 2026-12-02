import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeMarked
import ImbalancedChen.Part3PrescribedTensorModulusExchange

/-! The opposite-sign branch of the original B15 sum as a sum of actual
finite marked quotient pairs. Both Fourier series retain their original
weights, and the second series is taken inside each original Fourier mode. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Finset CommonIntervalFourier ActualPoissonNormalizedFSourceOnly
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorExpansion20261112 (c)
open PrescribedTensorBesselGeometry20261112 (b15_moduli_reconstruction)
open PrescribedTensorOrbitExchange20261112 (orbit)
open OriginalOppositeMarkedKuznetsov20261112 (modulusTerm)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest actualCoeff)
open OriginalNonzeroCuspOneSource20261102 (cuspOneMatrixSum)
open scoped BigOperators

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem b15_scales_pos (a : MediumAtom) (k S : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (H : ℝ) (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    {q : F041BetaKey} (hq : q ∈ f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU) :
    0 < Y ∧ 0 < Z ∧ 0 < q.2 := by
  have h := (Finset.mem_filter.mp hq).2
  have hY : 0 < Y := by linarith only [h.2.2.1, h.2.2.2.1]
  have hZ : 0 < Z := by linarith only [h.2.2.2.2.1, h.2.2.2.2.2.1]
  exact ⟨hY, hZ, Nat.cast_pos.mp (hZ.trans_le h.2.2.2.2.1)⟩

/-- At each original level, reconstruct the whole compact test by the
weighted quotient pairs. The exact negative signed labels are retained. -/
theorem f041B15_negativeLevel_tensor_reconstruction
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (ha : a.residue ≠ 0) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let A : ℝ := a.residue.natAbs
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let Y₀ := spectralScale A P Y Z C
    let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
    let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
    let b₀ (q : F041BetaKey) := β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
      (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
    HasSum (fun ξ : Modes => c l Y₀ ξ *
      f041B15_negativeAtom_integral a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ)
      (∑ q ∈ Tz, ∑ n ∈ I, w n * b₀ q * (∑' d : ℕ+, modulusTerm (spectralTest l Y₀) z n (h q) d)) := by
  classical
  intro T β D C P A I Y₀ h Tz w b₀
  have pair (q : F041BetaKey) (hq : q ∈ Tz) (n : ℕ) (hn : n ∈ I) :
      HasSum (fun ξ : Modes => w n * b₀ q *
        (c l Y₀ ξ * (∑' d : ℕ+, modulusTerm (orbit ξ) z n (h q) d)))
        (w n * b₀ q * (∑' d : ℕ+, modulusTerm (spectralTest l Y₀) z n (h q) d)) := by
    obtain ⟨hT, hLevel, hSign⟩ := Finset.mem_filter.mp hq
    obtain ⟨hY, hZ, hqpos⟩ := b15_scales_pos a k S i y H p Y Z negativeU hT
    have hnPos : 0 < n := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hn).1
    have hA : 0 < A := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
    have hScale : 0 < Y₀ := by dsimp [Y₀, spectralScale, P, C]; positivity
    have H := (b15_moduli_reconstruction l hScale a q hqpos n hnPos negativeM hSign).mul_left (w n * b₀ q)
    simpa only [hLevel] using H
  have H := hasSum_sum (s := Tz) (fun q hq => hasSum_sum (s := I) (pair q hq))
  apply H.congr_fun
  intro ξ
  rw [f041B15_negativeAtom_marked_pair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- On the actual opposite-sign branch, the original B15 series is the
same outer series with the full marked quotient pair at each level. -/
theorem f041ActualBeta_signedPoissonBlock_hasSum_negativeMarked
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j J₀ : ℕ) (negativeM : Bool) (ha : a.residue ≠ 0)
    (hsign : let r := if negativeM then -a.residue else a.residue
      if negativeU then 0 < r else r < 0) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let A : ℝ := a.residue.natAbs
    let σ : ℝ := if negativeM then -1 else 1
    let Y₀ := spectralScale A P Y Z C
    HasSum (fun l : D4 → ℤ => actualCoeff (P * D / C) σ l * ((D * Real.sqrt Z : ℝ) : ℂ) *
      ∑ z ∈ T.image Prod.snd, if hz : 0 < z then
        letI : NeZero z := ⟨hz.ne'⟩
        ∑' ξ : Modes, c l Y₀ ξ *
          f041B15_negativeAtom_integral a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z ξ
        else 0)
      (∑ q ∈ T, f041ActualBeta a k S i y p₁ t₀ H p q * f041BetaKernelSignedPoissonBlock a p q X j negativeM) := by
  classical
  intro T D C P A σ Y₀
  let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
  have hNeg (q : F041BetaKey) (hq : q ∈ T) : h q < 0 := by
    have hU := (Finset.mem_filter.mp hq).2.2.1
    let r := if negativeM then -a.residue else a.residue
    have hr : h q = r * q.1 := by cases negativeM <;> simp [h, r, neg_mul]
    rw [hr]
    change (if negativeU then 0 < r else r < 0) at hsign
    cases negativeU
    · exact mul_neg_of_neg_of_pos hsign hU
    · exact mul_neg_of_pos_of_neg hsign hU
  apply (f041ActualBeta_signedPoissonBlock_hasSum_fullCusp a k S i y p₁ t₀ H p Y Z negativeU
    X j J₀ negativeM ha).congr_fun
  intro l
  apply congrArg (fun total : ℂ => actualCoeff (P * D / C) σ l * ((D * Real.sqrt Z : ℝ) : ℂ) * total)
  let I := commonBlock (f041CommonPoissonCutoff D C X) j
  let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
  let b₀ (q : F041BetaKey) := f041ActualBeta a k S i y p₁ t₀ H p q *
    phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) + (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) *
      phase (-(h q : ℝ) / (q.2 : ℝ))
  let G (q : F041BetaKey) := ∑ n ∈ I, b₀ q * w n *
    ∑' d : ℕ, if hgate : 0 < d ∧ q.2.Coprime d then
      letI : NeZero d := ⟨hgate.1.ne'⟩
      ((1 / ((d : ℝ) * Real.sqrt (q.2 : ℝ)) : ℝ) : ℂ) *
        spectralTest l Y₀ (spectralArgument 1 n (h q).natAbs q.2 d) *
          cuspOneMatrixSum q.2 d hgate.2 (n : ℤ) (h q)
    else 0
  change _ = ∑ q ∈ T, G q
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := T.image Prod.snd)
    (fun (q : F041BetaKey) hq => Finset.mem_image_of_mem Prod.snd hq) G]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
  have hzpos := (b15_scales_pos a k S i y H p Y Z negativeU hq).2.2
  let : NeZero q.2 := ⟨hzpos.ne'⟩
  simp only [dif_pos hzpos]
  rw [(f041B15_negativeLevel_tensor_reconstruction a k S i y p₁ t₀ H p Y Z negativeU
      X j negativeM ha l q.2).tsum_eq]
  apply Finset.sum_congr
  · ext r
    simp only [Finset.mem_filter]
    exact ⟨fun hr => ⟨hr.1, hr.2.1⟩, fun hr => ⟨hr.1, hr.2, hNeg r hr.1⟩⟩
  · intro r hr
    have hrLevel : r.2 = q.2 := (Finset.mem_filter.mp hr).2
    apply Finset.sum_congr rfl
    intro n hn
    rw [f041B15_modulusTerm_tsum_eq, mul_comm (w n)]
    simp only [b₀, hrLevel]
    rfl

end
end ImbalancedChen.Part3.M001
