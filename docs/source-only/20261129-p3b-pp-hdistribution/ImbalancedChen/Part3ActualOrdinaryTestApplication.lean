import ImbalancedChen.Part3ActualMaassPacketApplication

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open scoped NNReal
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualSampledLatticeSourceOnly (testWeight)
open RegularCumulativeShellPayment20261102
open private regularHeight from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

/-- Printed four-jet Drappeau envelope, after the registered normalization. -/
def ordinaryDrappeauEnvelope (Y T : ℝ) : ℝ :=
  (1 + |Real.log Y|) / (1 + Y) *
    min 1 ((1 + Y * Real.sqrt Y) / (1 + T^3))

private theorem envelope_low {Y T : ℝ} (hY : 0 < Y) :
    ordinaryDrappeauEnvelope Y T ≤ (1 + |Real.log Y|) / (1 + Y) := by
  unfold ordinaryDrappeauEnvelope
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (min_le_left 1 ((1 + Y * Real.sqrt Y) / (1 + T^3))) (by positivity : 0 ≤ (1 + |Real.log Y|) / (1 + Y))

private theorem envelope_high {Y T : ℝ} (hY : 0 < Y) (hYmin : 1/64 ≤ Y)
    (hT : 1 ≤ T) :
    ordinaryDrappeauEnvelope Y T ≤
      64 * (1 / (T^2 * Real.sqrt T) + Y / T^3) := by
  have hTp : 0 < T := by linarith
  have hA : (1 + |Real.log Y|) * ((1 + Y * Real.sqrt Y)/(1+Y)) ≤ 64 + 2*Y := by
    by_cases hy : 1 ≤ Y
    · have hs : 1 ≤ Real.sqrt Y := (Real.le_sqrt (by norm_num) hY.le).2 (by simpa using hy)
      have hlog : 1 + |Real.log Y| ≤ 2 * Real.sqrt Y := by
        rw [abs_of_nonneg (Real.log_nonneg hy)]
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hY)
        rw [Real.log_sqrt hY.le] at h
        linarith
      have hr : (1 + Y*Real.sqrt Y)/(1+Y) ≤ Real.sqrt Y := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith only [hs]
      calc
        _ ≤ (2*Real.sqrt Y)*Real.sqrt Y :=
          mul_le_mul hlog hr (by positivity) (by positivity)
        _ = 2*Y := by nlinarith [Real.sq_sqrt hY.le]
        _ ≤ _ := by linarith
    · have hy' : Y ≤ 1 := le_of_not_ge hy
      have hs : Real.sqrt Y ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by simpa using hy'⟩
      have hr : (1+Y*Real.sqrt Y)/(1+Y) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [mul_le_mul_of_nonneg_left hs hY.le]
      have hlog : 1 + |Real.log Y| ≤ 64 := by
        rw [abs_of_nonpos (Real.log_nonpos hY.le hy')]
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hY)
        rw [Real.log_inv] at h
        have hi : Y⁻¹ ≤ 64 := by
          rw [inv_eq_one_div, div_le_iff₀ hY]
          linarith
        linarith
      calc
        _ ≤ 64*1 := mul_le_mul hlog hr (by positivity) (by norm_num)
        _ ≤ _ := by linarith
  have hsmall : ordinaryDrappeauEnvelope Y T ≤
      ((1 + |Real.log Y|) * ((1 + Y * Real.sqrt Y)/(1+Y))) / T^3 := by
    unfold ordinaryDrappeauEnvelope
    calc
      _ ≤ (1 + |Real.log Y|)/(1+Y) * ((1 + Y*Real.sqrt Y)/(1+T^3)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ (1 + |Real.log Y|)/(1+Y) * ((1 + Y*Real.sqrt Y)/T^3) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
          (by positivity) (by linarith : T^3 ≤ 1+T^3)) (by positivity)
      _ = _ := by ring
  have hsT : Real.sqrt T ≤ T := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hTp.le, by nlinarith [mul_nonneg (sub_nonneg.mpr hT) hTp.le]⟩
  have hi : 1/T^3 ≤ 1/(T^2*Real.sqrt T) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc
      T^2 * Real.sqrt T ≤ T^2*T := mul_le_mul_of_nonneg_left hsT (sq_nonneg _)
      _ = T^3 := by ring
  calc
    _ ≤ (64+2*Y)/T^3 := hsmall.trans (div_le_div_of_nonneg_right hA (by positivity))
    _ = 64*(1/T^3)+2*(Y/T^3) := by ring
    _ ≤ 64 * (1/(T^2*Real.sqrt T)+Y/T^3) := by
      have h := mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 64)
      have hp : 0 ≤ Y/T^3 := by positivity
      linarith

/-- Combine the two registered normalized classical source bounds.
The small-scale input is the result of the original BHM partition
application, not a claimed Lean proof of the partition or Bessel estimate. -/
theorem ordinaryTest_of_classical_envelopes
    {M : ℕ+ → Type} (t : ∀ z, M z → ℝ)
    (CD CB : ℝ≥0) (J₀ : ℕ) (hJ : 4 ≤ J₀)
    (hD : ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y : ℝ}, 0 < Y →
      ∀ v : Index z (M z) (HolomorphicIndex z.val),
      ‖multiplier (t z) (holomorphicWeight z.val) opp l Y v‖ ≤
        (CD * testWeight 4 (l 0)) *
          ordinaryDrappeauEnvelope Y |regularHeight (t z) (holomorphicWeight z.val) v|)
    (hB : ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y : ℝ}, 0 < Y → Y < 1/64 →
      ∀ v : Index z (M z) (HolomorphicIndex z.val),
      1 ≤ |regularHeight (t z) (holomorphicWeight z.val) v| →
      ‖multiplier (t z) (holomorphicWeight z.val) opp l Y v‖ ≤
        (CB * testWeight 4 (l 0)) *
          (1 / (|regularHeight (t z) (holomorphicWeight z.val) v| ^ 2 *
            Real.sqrt |regularHeight (t z) (holomorphicWeight z.val) v|) +
            Y / |regularHeight (t z) (holomorphicWeight z.val) v| ^ 3)) :
    ∃ Creg : ℝ≥0, ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y : ℝ}, 0 < Y →
    ∀ v : Index z (M z) (HolomorphicIndex z.val),
      (|regularHeight (t z) (holomorphicWeight z.val) v| ≤ regularBase Y →
        ‖multiplier (t z) (holomorphicWeight z.val) opp l Y v‖ ≤
          (Creg * testWeight J₀ (l 0)) * (1 + |Real.log Y|) / (1 + Y)) ∧
      (regularBase Y ≤ |regularHeight (t z) (holomorphicWeight z.val) v| →
        ‖multiplier (t z) (holomorphicWeight z.val) opp l Y v‖ ≤
          (Creg * testWeight J₀ (l 0)) *
          (1 / (|regularHeight (t z) (holomorphicWeight z.val) v| ^ 2 *
            Real.sqrt |regularHeight (t z) (holomorphicWeight z.val) v|) +
            Y / |regularHeight (t z) (holomorphicWeight z.val) v| ^ 3)) := by
  let C : ℝ≥0 := ⟨64*(CD:ℝ)+(CB:ℝ), by positivity⟩
  refine ⟨C, ?_⟩
  intro z opp l Y hY v
  let T := |regularHeight (t z) (holomorphicWeight z.val) v|
  have hw : testWeight 4 (l 0) ≤ testWeight J₀ (l 0) := by
    unfold testWeight
    exact pow_le_pow_right₀ (by linarith [abs_nonneg (l 0 : ℝ)] : (1:ℝ) ≤ 1 + |(l 0 : ℝ)|) hJ
  have hW : 0 ≤ testWeight 4 (l 0) := by unfold testWeight; positivity
  have hcD : (CD:ℝ) * testWeight 4 (l 0) ≤ (C:ℝ)*testWeight J₀ (l 0) := by
    exact mul_le_mul (by change (CD:ℝ) ≤ 64*(CD:ℝ)+(CB:ℝ); linarith [CD.property,CB.property]) hw hW C.property
  have hcD64 : ((CD:ℝ)*testWeight 4 (l 0))*64 ≤ (C:ℝ)*testWeight J₀ (l 0) := by
    rw [show (CD:ℝ)*testWeight 4 (l 0)*64 = (64*(CD:ℝ))*testWeight 4 (l 0) by ring]
    exact mul_le_mul (by change 64*(CD:ℝ) ≤ 64*(CD:ℝ)+(CB:ℝ); linarith [CB.property]) hw hW C.property
  have hcB : (CB:ℝ)*testWeight 4 (l 0) ≤ (C:ℝ)*testWeight J₀ (l 0) := by
    exact mul_le_mul (by change (CB:ℝ) ≤ 64*(CD:ℝ)+(CB:ℝ); linarith [CD.property]) hw hW C.property
  constructor
  · intro _
    calc
      _ ≤ ((CD:ℝ)*testWeight 4 (l 0))*ordinaryDrappeauEnvelope Y T := hD z opp l hY v
      _ ≤ ((CD:ℝ)*testWeight 4 (l 0))*((1+|Real.log Y|)/(1+Y)) :=
        mul_le_mul_of_nonneg_left (envelope_low hY) (by positivity)
      _ ≤ (C:ℝ)*testWeight J₀ (l 0)*((1+|Real.log Y|)/(1+Y)) :=
        mul_le_mul_of_nonneg_right hcD (by positivity)
      _ = _ := by ring
  · intro hT
    have hT1 : 1 ≤ T := (le_max_left 1 (2*Y)).trans hT
    have hTp : 0 < T := by linarith
    let B := 1/(T^2*Real.sqrt T)+Y/T^3
    have hBp : 0 ≤ B := by dsimp [B]; positivity
    change _ ≤ (C:ℝ)*testWeight J₀ (l 0)*B
    by_cases hy : 1/64 ≤ Y
    · calc
        _ ≤ ((CD:ℝ)*testWeight 4 (l 0))*ordinaryDrappeauEnvelope Y T := hD z opp l hY v
        _ ≤ ((CD:ℝ)*testWeight 4 (l 0))*(64*B) :=
          mul_le_mul_of_nonneg_left (envelope_high hY hy hT1) (by positivity)
        _ = (((CD:ℝ)*testWeight 4 (l 0))*64)*B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcD64 hBp
    · exact (hB z opp l hY (lt_of_not_ge hy) v hT1).trans
        (mul_le_mul_of_nonneg_right hcB hBp)

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
