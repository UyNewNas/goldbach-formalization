import V4S07ActualAverage

/-! F041.S07 (V4): combine actual level windows, preserving the common
frequency interval and phase. Candidate until compiler/kernel acceptance. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Classical Finset
open scoped BigOperators NNReal
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly (phaseAt)
open V4S07Scalar

/-- Uniform conversion of the two half-exponent losses and the scale factor. -/
theorem v4_s07_scale_budget {P L Z Q M δ : ℝ}
    (hP : 0 < P) (hL : 0 ≤ L) (hZ : 1/2 ≤ Z) (hQ : 0 ≤ Q)
    (hM : 0 ≤ M) (hLP : L ≤ 3*P/2) (hQZ : Q ≤ Z)
    (hML : M ≤ 6*L) (hδ : 0 ≤ δ) :
    M^(δ/2)*(Q*L)^(δ/2)*(L*(L+Q)) ≤
      (27 : ℝ)^(δ/2)*(P*Z)^δ*((9/4:ℝ)*P*(P+Z)) := by
  have hZ0 : 0 ≤ Z := by linarith
  have hLsq : L^2 ≤ (3*P/2)^2 := pow_le_pow_left₀ hL hLP 2
  have hzsq : Z ≤ 2*Z^2 := by
    have hh := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*Z by linarith) hZ0
    nlinarith only [hh]
  have hprod : M*(Q*L) ≤ 27*(P*Z)^2 := calc
    _ ≤ (6*L)*(Z*L) := mul_le_mul hML
      (mul_le_mul_of_nonneg_right hQZ hL) (mul_nonneg hQ hL) (by positivity)
    _ = 6*Z*L^2 := by ring
    _ ≤ 6*Z*(3*P/2)^2 := mul_le_mul_of_nonneg_left hLsq (by positivity)
    _ = (27/2:ℝ)*P^2*Z := by ring
    _ ≤ (27/2:ℝ)*P^2*(2*Z^2) := mul_le_mul_of_nonneg_left hzsq (by positivity)
    _ = _ := by ring
  have hexp : (2:ℝ)*(δ/2) = δ := by ring
  have hpow : M^(δ/2)*(Q*L)^(δ/2) ≤ (27:ℝ)^(δ/2)*(P*Z)^δ := by
    rw [← Real.mul_rpow hM (mul_nonneg hQ hL)]
    calc
      _ ≤ (27*(P*Z)^2)^(δ/2) :=
        Real.rpow_le_rpow (mul_nonneg hM (mul_nonneg hQ hL)) hprod (by positivity)
      _ = (27:ℝ)^(δ/2)*(P*Z)^δ := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (27:ℝ)) (sq_nonneg (P*Z))]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hP.le hZ0)]
        simp only [Nat.cast_ofNat, hexp]
  have hsum : L+Q ≤ 3*(P+Z)/2 := by linarith
  have hshape : L*(L+Q) ≤ (9/4:ℝ)*P*(P+Z) := calc
    _ ≤ (3*P/2)*(3*(P+Z)/2) := mul_le_mul hLP hsum (by positivity) (by positivity)
    _ = _ := by ring
  exact mul_le_mul hpow hshape (by positivity) (by positivity)

/-- Every actual level label belongs to exactly one of the two standard
windows when Z≥1. In the subunit case the single standard window contains
all labels. No phase or frequency window is chosen per label. -/
theorem v4_s07_physical_level_merge
    {ι : Type*} [Fintype ι] (lev : ι → ℕ)
    {Z : ℝ} (hZ : 1/2 ≤ Z)
    (hlev : ∀ v, Z ≤ (lev v : ℝ) ∧ (lev v : ℝ) ≤ 2*Z)
    (I : Finset ℕ) (ω W : ℝ) (ex : ι → ℝ) (a : ι → ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hwin : ∀ Q : ℝ, 1/2 ≤ Q → Q ≤ Z → Z ≤ 2*Q →
      levelEnergy I ω W ex a lev Q ≤ B) :
    (∑ v, W^ex v * ‖∑ n ∈ I, phaseAt ω n*a v n‖^2) ≤ 2*B := by
  by_cases hZ1 : 1 ≤ Z
  · have hqlo : 1/2 ≤ Z/2 := by linarith
    have hqle : Z/2 ≤ Z := by linarith
    have he : (∑ v, W^ex v * ‖∑ n ∈ I, phaseAt ω n*a v n‖^2) =
        levelEnergy I ω W ex a lev (Z/2) + levelEnergy I ω W ex a lev Z := by
      unfold levelEnergy
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      have hv := hlev v
      by_cases h : (lev v : ℝ) ≤ Z
      · have hlow : (lev v : ℝ) ∈ Set.Ioc (Z/2) (2*(Z/2)) :=
          ⟨by linarith [hv.1], by linarith⟩
        have hhigh : (lev v : ℝ) ∉ Set.Ioc Z (2*Z) := fun hh => (not_lt_of_ge h) hh.1
        simp [hlow,hhigh]
      · have hlow : (lev v : ℝ) ∉ Set.Ioc (Z/2) (2*(Z/2)) := by
          intro hh
          exact h (by linarith [hh.2])
        have hhigh : (lev v : ℝ) ∈ Set.Ioc Z (2*Z) :=
          ⟨lt_of_not_ge h,hv.2⟩
        simp [hlow,hhigh]
    rw [he]
    have ha := hwin (Z/2) hqlo hqle (by linarith)
    have hb := hwin Z (by linarith) le_rfl (by linarith)
    linarith
  · have he : (∑ v, W^ex v * ‖∑ n ∈ I, phaseAt ω n*a v n‖^2) =
        levelEnergy I ω W ex a lev (1/2) := by
      unfold levelEnergy
      apply Finset.sum_congr rfl
      intro v _
      have hv := hlev v
      have hone := v4_levelWindow_small hZ (lt_of_not_ge hZ1) hv.1 hv.2
      have hmem : (lev v : ℝ) ∈ Set.Ioc (1/2:ℝ) (2*(1/2)) := by
        rw [hone]
        norm_num [Set.mem_Ioc]
      rw [if_pos hmem]
    rw [he]
    have hb := hwin (1/2) le_rfl hZ (by linarith)
    linarith

#print axioms v4_s07_scale_budget
#print axioms v4_s07_physical_level_merge
end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
