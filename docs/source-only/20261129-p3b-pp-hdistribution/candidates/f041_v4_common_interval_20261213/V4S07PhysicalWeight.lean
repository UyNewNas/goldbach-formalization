import V4S07Terminal

/-! F041.S07: consume the revised common physical interval estimate at
the actual positive spectral weight. The scalar continuation is the
existing manuscript-internal threshold_multiplier_le. No new spectral
input and no additional DFT/log payment are introduced.
Candidate: strict compilation and kernel replay pending. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Finset
open scoped BigOperators NNReal
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly (phaseAt)

theorem v4_s07_actual_physical_weight
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CJ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hTau : ∀ z v, 0 ≤ tau (lambda z v) ∧ tau (lambda z v) ≤ 7/32)
    (hJfull : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^(δ/2))*N*(N+Q))
    (levels : Finset ℕ+) {P Z W : ℝ}
    (hP : 1/2 ≤ P) (hZ : 1/2 ≤ Z) (hW : 0 < W)
    (hlev : ∀ z ∈ levels, Z ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ 2*Z)
    (lo hi : ℕ)
    (hI : ∀ n ∈ Finset.Ico lo hi, P ≤ (n:ℝ) ∧ (n:ℝ) < 2*P)
    (ω : ℝ) :
    weightedEnergy (Finset.Ico lo hi) ω W
      (fun v : ExceptionalOn E levels => tau (lambda v.1.val v.2))
      (fun v n => RE v.1.val false v.2 (n:ℤ)) ≤
        ((4:ℝ)^(7/32:ℝ) * v4_s07_constant CJ δ) *
          (P*Z)^δ * P*(P+Z) *
          (1+(P*W/(P+Z)^2)^(7/32:ℝ)) := by
  have hPpos : 0 < P := by linarith
  have hZpos : 0 < Z := by linarith
  let ex (v : ExceptionalOn E levels) := tau (lambda v.1.val v.2)
  let a (v : ExceptionalOn E levels) (n : ℕ) := RE v.1.val false v.2 (n:ℤ)
  let B := v4_s07_constant CJ δ * (P*Z)^δ * P*(P+Z)
  have hfull : weightedEnergy (Finset.Ico lo hi) ω (threshold P Z) ex a ≤ B :=
    v4_s07_actual_physical_interval lambda RE CJ hδ hTau hJfull
      levels hP hZ hlev lo hi hI ω
  have hB : 0 ≤ B :=
    (weightedEnergy_nonneg (Finset.Ico lo hi) ω
      (threshold_pos hPpos (Z := Z)).le ex a).trans hfull
  have htrans := weightedEnergy_le_threshold (Finset.Ico lo hi) ω hW
    (threshold_pos hPpos (Z := Z)) ex
    (fun v => (hTau v.1.val v.2).1)
    (fun v => (hTau v.1.val v.2).2) a
  have hpoly := threshold_multiplier_le hPpos hZpos hW
    (show (0:ℝ) ≤ 7/32 by norm_num)
  change weightedEnergy (Finset.Ico lo hi) ω W ex a ≤ _
  calc
    _ ≤ max 1 ((W/threshold P Z)^(7/32:ℝ)) *
        weightedEnergy (Finset.Ico lo hi) ω (threshold P Z) ex a := htrans
    _ ≤ max 1 ((W/threshold P Z)^(7/32:ℝ)) * B :=
      mul_le_mul_of_nonneg_left hfull (le_trans zero_le_one (le_max_left _ _))
    _ ≤ ((4:ℝ)^(7/32:ℝ)*(1+(P*W/(P+Z)^2)^(7/32:ℝ)))*B :=
      mul_le_mul_of_nonneg_right hpoly hB
    _ = _ := by dsimp only [B]; ring

#print axioms v4_s07_actual_physical_weight
end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
