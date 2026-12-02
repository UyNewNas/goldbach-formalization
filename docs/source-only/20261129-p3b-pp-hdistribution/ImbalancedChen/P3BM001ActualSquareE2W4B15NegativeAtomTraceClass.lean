import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomL2
import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeTensor
import ImbalancedChen.Part3PrescribedSpatialPacketBudget
import ImbalancedChen.Part3PrescribedLogTensorExpansion

/-! The original prescribed tensor series is trace class for the exact
opposite-sign B15 packets. -/

namespace ImbalancedChen.Part3.M001

noncomputable section

open MeasureTheory CommonIntervalFourier
open Gamma0QuotientCellPushforward20261025a
open OriginalContinuousPoincarePackets20261110 (packet packet_L2)
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorWindows20261112 (pattern rightPattern pattern_test right_test)
open PrescribedLogTensorExpansion20261112 (c heightWeight absolute_centers)
open PrescribedProbeSpatialOverlap20261202 (original_spatial_packet_budget)
open P3NativePeriod64SamplingSourceOnly (D4)

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem infinityVector_budget (p : F041W4Block) (X : ℝ) (j : ℕ)
    (l : D4 → ℤ) (z : ℕ) [NeZero z] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Modes, ‖f041B15_negativeAtom_infinityVector p X j l z ξ‖ ≤
      C * Real.exp (12 * |(ξ.1.1 : ℝ)|) := by
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  let P : ℝ := 2 ^ j
  let I := commonBlock (f041CommonPoissonCutoff D C X) j
  let w (n : ℕ) := phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P))
  have hn (n : ℕ) (h : n ∈ I) : (n : ℤ) ≠ 0 := by
    have hI : n ∈ Finset.Ico (2 ^ j)
        (min (2 ^ (j + 1)) (f041CommonPoissonCutoff D C X + 1)) := h
    have hpos := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hI).1
    exact_mod_cast hpos.ne'
  obtain ⟨K, hK, hb⟩ := original_spatial_packet_budget z false false I
    (fun n => star (w n)) (fun n => (n : ℤ)) hn
  refine ⟨K, hK, fun ξ => hb ξ.1.1 ξ.2.1 _ ?_⟩
  let ψ := pattern ξ.1.1 ξ.2.1
  have hψ := pattern_test ξ.1.1 ξ.2.1
  exact (packet_L2 z false I (fun n => star (w n)) (fun n => (n : ℤ)) hn
    ψ hψ.1 hψ.2.1 hψ.2.2).coeFn_toLp

private theorem cuspOneVector_budget (a : MediumAtom) (k S : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Modes,
      ‖f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ‖ ≤
        C * Real.exp (12 * |(ξ.1.2 : ℝ)|) := by
  let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
  let β := f041ActualBeta a k S i y p₁ t₀ H p
  let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
  let Tz := T.filter (fun q => q.2 = z ∧ h q < 0)
  let enc : F041BetaKey ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let labels := Tz.map enc
  let key (r : ℕ) : F041BetaKey := (Encodable.decode r).getD (0, z)
  let b₀ (q : F041BetaKey) :=
    β q * phase ((l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
      (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)) * phase (-(h q : ℝ) / (q.2 : ℝ))
  have hn (r : ℕ) (hr : r ∈ labels) : (h ∘ key) r ≠ 0 := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
    have decode : key (enc q) = q := by
      change (Encodable.decode (Encodable.encode q) : Option F041BetaKey).getD (0, z) = q
      rw [Encodable.encodek]
      rfl
    change h (key (enc q)) ≠ 0
    rw [decode]
    exact (Finset.mem_filter.mp hq).2.2.ne
  obtain ⟨K, hK, hb⟩ := original_spatial_packet_budget z true true labels
    (b₀ ∘ key) (h ∘ key) hn
  refine ⟨K, hK, fun ξ => hb ξ.1.2 ξ.2.2 _ ?_⟩
  let φ := rightPattern ξ.1.2 ξ.2.2
  have hφ := right_test ξ.1.2 ξ.2.2
  exact (packet_L2 z true labels (b₀ ∘ key) (h ∘ key) hn
    φ hφ.1 hφ.2.1 hφ.2.2).coeFn_toLp

/-- The original prescribed coefficients give an absolutely trace-class
sum of the two actual B15 spatial vectors. -/
theorem f041B15_negativeAtom_trace_class
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] {R : ℝ} (hR : 0 < R) :
    Summable (fun ξ : Modes =>
      ‖c l R ξ‖ *
        (‖f041B15_negativeAtom_infinityVector p X j l z ξ‖ *
          ‖f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ‖)) := by
  obtain ⟨A, hA, hInfinity⟩ := infinityVector_budget p X j l z
  obtain ⟨B, hB, hOne⟩ := cuspOneVector_budget a k S i y p₁ t₀ H p Y Z negativeU negativeM l z
  apply ((absolute_centers l hR (A := 12) (by norm_num)).mul_right (A * B)).of_nonneg_of_le
    (fun ξ => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  intro ξ
  have e : heightWeight 12 ξ = Real.exp (12 * |(ξ.1.1 : ℝ)|) * Real.exp (12 * |(ξ.1.2 : ℝ)|) := by
    rw [heightWeight, mul_add, Real.exp_add]
  calc
    _ ≤ ‖c l R ξ‖ * ((A * Real.exp (12 * |(ξ.1.1 : ℝ)|)) *
          (B * Real.exp (12 * |(ξ.1.2 : ℝ)|))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hInfinity ξ) (hOne ξ) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    _ = _ := by rw [e]; ring

open ActualPoissonNormalizedFSourceOnly (spectralScale)
open private b15_scales_pos from ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeTensor

/-- Trace class at the original B15 scale and at every level in the actual
signed dyadic carrier. The scale conditions come from that carrier. -/
theorem f041B15_negativeAtom_trace_class_at_scale
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (ha : a.residue ≠ 0) (l : D4 → ℤ)
    (z : ℕ) [NeZero z]
    (hz : z ∈ (f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU).image Prod.snd) :
    let Y₀ := spectralScale (a.residue.natAbs : ℝ) (2 ^ j : ℝ) Y Z (2 ^ p.2.1 : ℝ)
    Summable (fun ξ : Modes =>
      ‖c l Y₀ ξ‖ *
        (‖f041B15_negativeAtom_infinityVector p X j l z ξ‖ *
          ‖f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ‖)) := by
  obtain ⟨q, hq, -⟩ := Finset.mem_image.mp hz
  obtain ⟨hY, hZ, -⟩ := b15_scales_pos a k S i y H p Y Z negativeU hq
  have hA : 0 < (a.residue.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hR : 0 < spectralScale (a.residue.natAbs : ℝ) (2 ^ j : ℝ) Y Z (2 ^ p.2.1 : ℝ) := by
    unfold spectralScale
    positivity
  exact f041B15_negativeAtom_trace_class a k S i y p₁ t₀ H p Y Z negativeU X j negativeM l z hR

end

end ImbalancedChen.Part3.M001
