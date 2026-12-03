import ImbalancedChen.Part3RegularSubpowerHeightSum
import ImbalancedChen.P3BM001ActualSquareE2W4RegularContinuous

/-! Actual continuous packet with the full cited (zLT)^δ cumulative loss.
The prior height-independent specialization is preserved unchanged. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
open ActualCuspDenominatorClasses20261110 GeometricCriticalEisenstein20261123
open OriginalPositiveMaassCentralTransform20261110
open RegularPositiveMeasureExhaustion20261102
open RegularCumulativeShellPayment20261102
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (norm_e)
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e
open ActualPoissonNormalizedFSourceOnly (spectralScale)
open CommonIntervalFourier

local instance cuspSubpowerMeasurable (z : ℕ) : MeasurableSpace (Parameters z) := ⊤
local instance cuspSubpowerSingleton (z : ℕ) : MeasurableSingletonClass (Parameters z) :=
  ⟨fun _ => trivial⟩

set_option maxHeartbeats 800000 in
theorem f041ActualCoprimePacket_regular_continuous_subpower
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z X : ℝ) (j : ℕ)
    (negativeU negativeM : Bool) (l : D4 → ℤ)
    (z ν : ℕ) [NeZero z] (hν : 0 < ν)
    (ha : a.residue ≠ 0) (hY : 0 < Y) (hZ : 0 < Z)
    (Ctest KN KM δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hCtest : 0 ≤ Ctest) (hKN : 0 ≤ KN) (hKM : 0 ≤ KM) :
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let L : ℝ := Y / (ν : ℝ)
    let Y₀ := spectralScale (a.residue.natAbs : ℝ) P Y Z C
    let T := (f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU).filter
      (fun q => q.2 = z)
    let Q := f041CoprimePacketQuotientCarrier a T ν
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let η : ℤ := (if negativeM then -1 else 1) * a.residue.sign *
      (if negativeU then -1 else 1)
    let b (q : F041BetaKey) :=
      phase ((1 - (η : ℝ)) * (q.1.natAbs : ℝ) / (z : ℝ)) *
        f041ActualCoprimePacketBeta a k S i y p₁ t₀ H p T ν (16 * Y) (16 * Z) (l 2) (l 3) q
    let w (n : ℕ) := star (phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P)))
    let Nrow (c : Parameters z × ℝ) := ∑ q ∈ Q,
      b q * printedR c.1 true (η * (q.1.natAbs : ℤ)) c.2
    let Mrow (c : Parameters z × ℝ) := ∑ n ∈ I,
      w n * printedR c.1 false (n : ℤ) c.2
    let F (c : Parameters z × ℝ) := signedRegularTransform (decide (η < 0)) l Y₀ c.2
    let μ := f041ContinuousMeasure z
    let ht (c : Parameters z × ℝ) := c.2
    AEStronglyMeasurable (fun c => F c * Nrow c * conj (Mrow c)) μ →
    (∀ V : ℝ, 1 ≤ V → MemLp Nrow 2 (μ.restrict (spectralCut ht V))) →
    (∀ V : ℝ, 1 ≤ V → MemLp Mrow 2 (μ.restrict (spectralCut ht V))) →
    (∀ V : ℝ, 1 ≤ V →
      (∫ c in spectralCut ht V, ‖Nrow c‖^2 ∂μ) ≤
        ((z : ℝ)*L*V)^δ * ((V^2 + L / (z : ℝ)) * (KN * ∑ q ∈ Q, ‖b q‖^2))) →
    (∀ V : ℝ, 1 ≤ V →
      (∫ c in spectralCut ht V, ‖Mrow c‖^2 ∂μ) ≤
        ((z : ℝ)*P*V)^δ * ((V^2 + P / (z : ℝ)) * (KM * ∑ n ∈ I, ‖w n‖^2))) →
    (∀ c ∈ spectralCut ht (regularBase Y₀),
      ‖F c‖ ≤ Ctest * (1 + |Real.log Y₀|) / (1 + Y₀)) →
    (∀ c, regularBase Y₀ ≤ |ht c| →
      ‖F c‖ ≤ Ctest * (1 / (|ht c|^2 * Real.sqrt |ht c|) + Y₀ / |ht c|^3)) →
    Integrable (fun c => F c * Nrow c * conj (Mrow c)) μ ∧
      (∫ c, ‖F c * Nrow c * conj (Mrow c)‖ ∂μ) ≤
        1540 * Ctest * (regularBase Y₀)^δ * (1 + |Real.log Y₀|) / (1 + Y₀) *
        Real.sqrt (((1 + Y₀^2 + L / (z : ℝ)) *
          (((z : ℝ)*L)^δ * KN * ∑ q ∈ f041CoprimePacketFibre a T ν, ‖f041ActualBeta a k S i y p₁ t₀ H p q‖^2)) *
          ((1 + Y₀^2 + P / (z : ℝ)) * (((z : ℝ)*P)^δ * KM * P))) := by
  intro D C P L Y₀ T Q I η b w Nrow Mrow F μ ht hF hN hM hCumN hCumM hlow hdecay
  have hzp : 0 < (z : ℝ) := Nat.cast_pos.mpr (NeZero.pos z)
  have hP : 0 < P := by dsimp [P]; positivity
  have hL : 0 < L := div_pos hY (Nat.cast_pos.mpr hν)
  have hY₀ : 0 < Y₀ := by
    have hA : 0 < (a.residue.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
    dsimp [Y₀, spectralScale, C]
    positivity
  have hmN : (∑ q ∈ Q, ‖b q‖^2) =
      ∑ q ∈ f041CoprimePacketFibre a T ν, ‖f041ActualBeta a k S i y p₁ t₀ H p q‖^2 := by
    calc
      _ = ∑ q ∈ Q, ‖f041ActualCoprimePacketBeta a k S i y p₁ t₀ H p T ν
          (16 * Y) (16 * Z) (l 2) (l 3) q‖^2 := by
        apply sum_congr rfl
        intro q _
        simp only [b, norm_mul, norm_e, one_mul]
      _ = _ := f041ActualCoprimePacketBeta_mass_eq_fibre a k S i y p₁ t₀ H p T ν
        (16 * Y) (16 * Z) (l 2) (l 3)
  have hmM : (∑ n ∈ I, ‖w n‖^2) ≤ P := by
    have hc : I.card ≤ 2^j := by
      dsimp only [I]
      unfold commonBlock
      rw [Nat.card_Ico]
      have hh : min (2^(j+1)) (f041CommonPoissonCutoff D C X + 1) ≤ 2^(j+1) := min_le_left _ _
      rw [pow_succ] at hh
      omega
    calc
      _ = (I.card : ℝ) := by simp [w, norm_e]
      _ ≤ P := by
        change (I.card : ℝ) ≤ (2 : ℝ)^j
        exact_mod_cast hc
  have hN' (V : ℝ) (hV : 1 ≤ V) :
      (∫ c in spectralCut ht V, ‖Nrow c‖^2 ∂μ) ≤
        V^δ * ((V^2 + L / (z : ℝ)) *
          (((z : ℝ)*L)^δ * KN * ∑ q ∈ f041CoprimePacketFibre a T ν, ‖f041ActualBeta a k S i y p₁ t₀ H p q‖^2)) := by
    calc
      _ ≤ ((z : ℝ)*L*V)^δ * ((V^2 + L / (z : ℝ)) * (KN * ∑ q ∈ Q, ‖b q‖^2)) :=
        hCumN V hV
      _ = _ := by
        rw [hmN, Real.mul_rpow (mul_nonneg hzp.le hL.le) (by linarith : 0 ≤ V)]
        ring
  have hM' (V : ℝ) (hV : 1 ≤ V) :
      (∫ c in spectralCut ht V, ‖Mrow c‖^2 ∂μ) ≤
        V^δ * ((V^2 + P / (z : ℝ)) * (((z : ℝ)*P)^δ * KM * P)) := by
    calc
      _ ≤ ((z : ℝ)*P*V)^δ * ((V^2 + P / (z : ℝ)) * (KM * ∑ n ∈ I, ‖w n‖^2)) :=
        hCumM V hV
      _ ≤ ((z : ℝ)*P*V)^δ * ((V^2 + P / (z : ℝ)) * (KM * P)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmM hKM) (by positivity))
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg hzp.le hP.le) (zero_le_one.trans hV)) _)
      _ = _ := by
        rw [Real.mul_rpow (mul_nonneg hzp.le hP.le) (by linarith : 0 ≤ V)]
        ring
  exact regular_R1_integrable_subpower μ ht F Nrow Mrow measurable_snd hF hδ hδ' hCtest hY₀
    (div_nonneg hL.le hzp.le) (div_nonneg hP.le hzp.le)
    (by positivity) (by positivity) hN hM hN' hM' hlow hdecay

end
end ImbalancedChen.Part3.M001
