import ImbalancedChen.P3BM001ActualSquareE2RoughOwners
import ImbalancedChen.P3BM001ActualSquareE2EndpointScale
import ImbalancedChen.P3BM001ActualSquareE2ScaleSubstitution

/-!
F041, frozen ana:Lambda, ana:E3-bare-reduction and ana:scale-substitution.
The actual nonzero W2 slice supplies the coefficient witnesses needed by
the physical endpoint-scale bounds. Both smooth labels and all four rough
owners remain independent. The original occupied Lambda at the same d
then supplies the original cutoff scale, with its finite constant 5120.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter
open scoped BigOperators
open private f041Z f041Y f041UpperWeight from
  ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041SmoothCost_eventually from
  ImbalancedChen.P3BM001ActualSquareE2ScaleSubstitution

/-- A nonzero actual W2 slice has actual nonzero coefficients in its own
two owned supports. The exact signed Fourier identity supplies the witness. -/
theorem f041W2RoughSlice_nonzero_factors
    {a : MediumAtom} {d k sep : ℕ} {H : ℝ}
    {i : Fin 3} {y : E2GridIndex → ℕ} {b₁ b₂ : ℕ}
    {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
    (h : f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0) :
    ∃ z₁ ∈ f041RoughOwnedPairs a u₁, ∃ z₂ ∈ f041RoughOwnedPairs a u₂,
      f041FourierWeight a d b₁ p₁ z₁ t ≠ 0 ∧
        f041UpperWeight a d b₂ p₂ z₂ ≠ 0 := by
  by_contra hnone
  apply h
  rw [← f041FourierRoughSlice_eq_W2RoughSlice]
  unfold f041FourierRoughSlice
  dsimp only
  apply sum_eq_zero
  intro v _
  apply sum_eq_zero
  intro z₂ hz₂
  apply sum_eq_zero
  intro z₁ hz₁
  by_cases h₁ : f041FourierWeight a d b₁ p₁ z₁ t = 0
  · simp [h₁]
  by_cases h₂ : f041UpperWeight a d b₂ p₂ z₂ = 0
  · simp [h₂]
  exact (hnone ⟨z₁,hz₁,z₂,hz₂,h₁,h₂⟩).elim

/-- Two complete owner-product scales in a nonzero actual W2 slice are
within a factor sixteen; none of the individual owners is identified. -/
theorem f041W2RoughSlice_product_scales_comparable
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d k sep : ℕ} {H : ℝ} {i : Fin 3} {y : E2GridIndex → ℕ}
    {b₁ b₂ : ℕ} {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
    (h : f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0) :
    (2:ℝ)^u₁.2*(2:ℝ)^u₁.1 ≤ 16*(2:ℝ)^u₂.2*(2:ℝ)^u₂.1 ∧
      (2:ℝ)^u₂.2*(2:ℝ)^u₂.1 ≤ 16*(2:ℝ)^u₁.2*(2:ℝ)^u₁.1 := by
  obtain ⟨z₁,hz₁,z₂,hz₂,h₁,h₂⟩ := f041W2RoughSlice_nonzero_factors h
  exact f041FourierUpperWeight_dyadicProducts_comparable ha h₁ h₂
    (mem_inter.mp (mem_product.mp hz₁).1).2
    (mem_inter.mp (mem_product.mp hz₁).2).2
    (mem_inter.mp (mem_product.mp hz₂).1).2
    (mem_inter.mp (mem_product.mp hz₂).2).2

/-- The original occupied Lambda fixes k for both independent sides of
the actual nonzero W2 slice, even after endpoint subtraction. -/
theorem f041W2RoughSlice_originalScale_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d k sep w : ℕ} {H : ℝ} {i : Fin 3} {y : E2GridIndex → ℕ}
    {b₁ b₂ : ℕ} {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
    (hw : w ∈ dyadicCarrier k) (hLam : actualDispersionLambda a d w ≠ 0)
    (h : f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0) :
    (2:ℝ)^k ≤ 16*(2:ℝ)^u₁.2*(2:ℝ)^u₁.1 ∧
      (2:ℝ)^k ≤ 16*(2:ℝ)^u₂.2*(2:ℝ)^u₂.1 := by
  obtain ⟨z₁,hz₁,z₂,hz₂,h₁,h₂⟩ := f041W2RoughSlice_nonzero_factors h
  exact ⟨f041FourierWeight_dyadicScale_le ha hw hLam h₁
      (mem_inter.mp (mem_product.mp hz₁).1).2
      (mem_inter.mp (mem_product.mp hz₁).2).2,
    f041UpperWeight_dyadicScale_le ha hw hLam h₂
      (mem_inter.mp (mem_product.mp hz₂).1).2
      (mem_inter.mp (mem_product.mp hz₂).2).2⟩

/-- The literal retained cutoff is bound to each side of the actual
nonzero slice. The original Lambda supplies the smooth cap; the endpoint
enlargement costs exactly 20 * 16^2 = 5120. -/
theorem f041W2RoughSlice_cutoff_le_smoothCost
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {j d k sep w : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
    {b₁ b₂ : ℕ} {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
    (hd : d ∈ dyadicCarrier j) (hw : w ∈ dyadicCarrier k)
    (hLam : actualDispersionLambda a d w ≠ 0)
    (h : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
      i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0) :
    actualSquareE2Cutoff a j k ≤
        5120*(f041Y a)^2*(Real.log a.scale)^5*f041H0 a (2^u₁.2) (2^u₁.1) ∧
      actualSquareE2Cutoff a j k ≤
        5120*(f041Y a)^2*(Real.log a.scale)^5*f041H0 a (2^u₂.2) (2^u₂.1) := by
  have hj := (actualBlock_scale_bounds a (f041Z a) (f041Y a) j k
    ha.2.2.2.1 ha.2.2.2.2.1 ⟨d,hd,w,hw,hLam⟩).1
  obtain ⟨hk₁,hk₂⟩ := f041W2RoughSlice_originalScale_le ha hw hLam h
  have hx : 1 ≤ a.scale := one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have hlog : 0 ≤ Real.log a.scale := Real.log_nonneg hx
  have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
  have hQ : 0 ≤ a.Q1 := zero_le_one.trans ha.2.2.1
  have bound (u : ℕ × ℕ) (hk : (2:ℝ)^k ≤ 16*(2:ℝ)^u.2*(2:ℝ)^u.1) :
      actualSquareE2Cutoff a j k ≤
        5120*(f041Y a)^2*(Real.log a.scale)^5*f041H0 a (2^u.2) (2^u.1) := by
    unfold actualSquareE2Cutoff f041H0
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 20*a.Q1*(f041Y a)^2*(16*(2:ℝ)^u.2*(2:ℝ)^u.1)^2*
          (Real.log a.scale)^5/a.V := by gcongr
      _ = _ := by ring
  exact ⟨bound u₁ hk₁, bound u₂ hk₂⟩

private theorem f041OwnedSmoothCost_eventually {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᶠ x : ℝ in atTop,
      5120*(x^(1/Real.log (Real.log x)))^2*(Real.log x)^5 ≤ x^epsilon := by
  have he₂ : 0 < epsilon/2 := by positivity
  have hsmall := f041SmoothCost_eventually he₂
  have hlarge := (tendsto_rpow_atTop he₂).eventually_ge_atTop (16:ℝ)
  filter_upwards [hsmall,hlarge,eventually_gt_atTop (0:ℝ)] with x hs hl hx
  calc
    _ = 16*(320*(x^(1/Real.log (Real.log x)))^2*(Real.log x)^5) := by ring
    _ ≤ 16*x^(epsilon/2) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ x^(epsilon/2)*x^(epsilon/2) :=
      mul_le_mul_of_nonneg_right hl (Real.rpow_pos_of_pos hx _).le
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

/-- One threshold precedes the atoms, labels and four independent owners.
The frozen H <= x^epsilon H0 substitution now applies to the actual slice,
using its own nonzero coefficient witnesses and the original Lambda. -/
theorem f041W2RoughSlice_cutoff_scaleSubstitution {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ x0 : ℝ, 1 < x0 ∧
      ∀ {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B sigma kappa c0 a)
        {j d k sep w : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {b₁ b₂ : ℕ} {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0) (_hlarge : x0 ≤ a.scale)
        (_h : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
          i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0),
      actualSquareE2Cutoff a j k ≤ a.scale^epsilon*f041H0 a (2^u₁.2) (2^u₁.1) ∧
        actualSquareE2Cutoff a j k ≤ a.scale^epsilon*f041H0 a (2^u₂.2) (2^u₂.1) := by
  obtain ⟨x0,hx0⟩ := (f041OwnedSmoothCost_eventually he).exists_forall_of_atTop
  refine ⟨max 2 x0,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro B sigma kappa c0 a ha j d k sep w i y b₁ b₂ t p₁ p₂ u₁ u₂ hd hw hLam hlarge h
  have hc := hx0 a.scale ((le_max_right _ _).trans hlarge)
  obtain ⟨h₁,h₂⟩ := f041W2RoughSlice_cutoff_le_smoothCost ha hd hw hLam h
  have hH0 (u : ℕ × ℕ) : 0 ≤ f041H0 a (2^u.2) (2^u.1) := by
    unfold f041H0
    have hQ : 0 ≤ a.Q1 := zero_le_one.trans ha.2.2.1
    have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
    positivity
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hc (hH0 u₁)),
    h₂.trans (mul_le_mul_of_nonneg_right hc (hH0 u₂))⟩

#print axioms f041W2RoughSlice_nonzero_factors
#print axioms f041W2RoughSlice_product_scales_comparable
#print axioms f041W2RoughSlice_originalScale_le
#print axioms f041W2RoughSlice_cutoff_le_smoothCost
#print axioms f041W2RoughSlice_cutoff_scaleSubstitution
end
end ImbalancedChen.Part3.M001
