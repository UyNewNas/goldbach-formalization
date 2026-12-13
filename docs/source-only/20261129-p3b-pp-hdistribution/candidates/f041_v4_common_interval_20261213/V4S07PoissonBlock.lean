import V4S07PhysicalWeight

/-! Bind the exact occupied Poisson prefix to the V4 physical interval.
The level set and the spectral family are unchanged. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Finset
open scoped BigOperators NNReal
open CommonIntervalFourier ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly (phaseAt)

theorem v4_s07_actual_commonBlock_weight
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CJ : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ z v, (975:ℝ)/4096 ≤ lambda z v)
    (hJfull : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^(δ/2))*N*(N+Q))
    (levels : Finset ℕ+) {Z W : ℝ} (hZ : 1 ≤ Z) (hW : 0 < W)
    (hlev : ∀ z ∈ levels, Z ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ 2*Z)
    (J j : ℕ) (ω : ℝ) :
    let P : ℝ := 2^j
    let KM := (4:ℝ)^(7/32:ℝ) * v4_s07_constant CJ δ * (P*Z)^δ
    weightedEnergy (commonBlock J j) ω W
      (fun v : ExceptionalOn E levels => tau (lambda v.1.val v.2))
      (fun v n => RE v.1.val false v.2 (n:ℤ)) ≤
      KM*P*(P+Z)*(1+(P*W/(P+Z)^2)^(7/32:ℝ)) := by
  intro P KM
  have hP : 1 ≤ P := by dsimp [P]; exact one_le_pow₀ (by norm_num)
  have hI (n : ℕ) (hn : n ∈ Finset.Ico (2^j) (min (2^(j+1)) (J+1))) :
      P ≤ (n:ℝ) ∧ (n:ℝ) < 2*P := by
    have hn' := Finset.mem_Ico.mp hn
    have hlo : (2^j:ℕ) ≤ n := hn'.1
    have hhi : n < (2^(j+1):ℕ) := lt_of_lt_of_le hn'.2 (min_le_left _ _)
    have hlo' : (2:ℝ)^j ≤ (n:ℝ) := by exact_mod_cast hlo
    have hhi' : (n:ℝ) < (2:ℝ)^(j+1) := by exact_mod_cast hhi
    refine ⟨hlo',?_⟩
    simpa only [P,pow_succ,mul_comm] using hhi'
  have h := v4_s07_actual_physical_weight lambda RE CJ hδ
    (fun z v => ⟨tau_nonneg _,tau_le_seven_thirtyseconds (hgap z v)⟩) hJfull
    levels (show 1/2 ≤ P by linarith) (show 1/2 ≤ Z by linarith) hW
    hlev (2^j) (min (2^(j+1)) (J+1)) hI ω
  exact h

#print axioms v4_s07_actual_commonBlock_weight
end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
