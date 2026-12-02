import ImbalancedChen.P3BM001ActualSquareE2Fourier
import ImbalancedChen.P3BM001ActualCrossNonzero

/-!
F041, frozen ana:Lambda, ana:E3-bare-reduction and ana:scale-substitution.
After four-upper-endpoint subtraction and Fourier expansion, an individual
new rough product need not remain in the original dyadic product carrier.
Its actual nonzero coefficient still retains both physical factor carriers.
Together with an original occupied Lambda at the same d, these carriers
bind the original dyadic scale to each new independent rough-factor pair.
This module does not assert the remaining spectral estimate or F041 closure.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open private f041Gamma2 f041Gamma3 f041UpperWeight from
  ImbalancedChen.P3BM001ActualSquareE2Factors
open private cross_active_factor_product_le from
  ImbalancedChen.P3BM001ActualCrossNonzero

/-- A nonzero Fourier coefficient retains the fixed-d gate and both
original physical factor carriers, without any original product cutoff. -/
theorem f041FourierWeight_physical_support
    {a : MediumAtom} {d b : ℕ} {p z : ℕ × ℕ}
    {t : ZMod (f041FourierPeriod a)}
    (h : f041FourierWeight a d b p z t ≠ 0) :
    p.1*p.2 = d ∧ z.1*p.1 ∈ factorCarrier a.Q2 ∧
      z.2*p.2 ∈ factorCarrier a.Q3 := by
  unfold f041FourierWeight at h
  split_ifs at h with hp
  · refine ⟨hp, ?_, ?_⟩
    · by_contra hz
      simp [f041Gamma2, hz] at h
    · by_contra hz
      simp [f041Gamma3, hz] at h
  · exact (h rfl).elim

/-- The second, independently factorized upper-endpoint coefficient
retains the same physical support information. -/
theorem f041UpperWeight_physical_support
    {a : MediumAtom} {d b : ℕ} {p z : ℕ × ℕ}
    (h : f041UpperWeight a d b p z ≠ 0) :
    p.1*p.2 = d ∧ z.1*p.1 ∈ factorCarrier a.Q2 ∧
      z.2*p.2 ∈ factorCarrier a.Q3 := by
  unfold f041UpperWeight at h
  split_ifs at h with hp
  · refine ⟨hp.1, ?_, ?_⟩
    · by_contra hz
      simp [f041Gamma2, hz] at h
    · by_contra hz
      simp [f041Gamma3, hz] at h
  · exact (h rfl).elim

private theorem f041Endpoint_physical_product_bounds
    {a : MediumAtom} {d : ℕ} {p z : ℕ × ℕ}
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    (h : p.1*p.2 = d ∧ z.1*p.1 ∈ factorCarrier a.Q2 ∧
      z.2*p.2 ∈ factorCarrier a.Q3) :
    0 < d ∧ a.Q2*a.Q3 ≤ (d:ℝ)*z.1*z.2 ∧
      (d:ℝ)*z.1*z.2 ≤ 4*a.Q2*a.Q3 := by
  obtain ⟨hp,hs,hr⟩ := h
  have hs' := e1FactorCarrier_bounds (zero_le_one.trans hQ2) hs
  have hr' := e1FactorCarrier_bounds (zero_le_one.trans hQ3) hr
  have hs0 : 0 < z.1*p.1 := by
    exact_mod_cast ((zero_lt_one.trans_le hQ2).trans_le hs'.1)
  have hr0 : 0 < z.2*p.2 := by
    exact_mod_cast ((zero_lt_one.trans_le hQ3).trans_le hr'.1)
  have hd0 : 0 < d := by
    rw [← hp]
    exact Nat.mul_pos
      (Nat.pos_of_ne_zero (by intro h0; simp [h0] at hs0))
      (Nat.pos_of_ne_zero (by intro h0; simp [h0] at hr0))
  have heq : ((z.1*p.1:ℕ):ℝ)*((z.2*p.2:ℕ):ℝ) = (d:ℝ)*z.1*z.2 := by
    rw [← hp]
    push_cast
    ring
  refine ⟨hd0, ?_, ?_⟩
  · rw [← heq]
    exact mul_le_mul hs'.1 hr'.1 (zero_le_one.trans hQ3) (Nat.cast_nonneg _)
  · rw [← heq]
    calc
      _ ≤ (2*a.Q2)*(2*a.Q3) :=
        mul_le_mul hs'.2 hr'.2 (Nat.cast_nonneg _) (by linarith)
      _ = _ := by ring

/-- Both bounds concern the actual new product with its own independent
smooth pair; no equality between different factorizations of d is used. -/
theorem f041FourierWeight_product_bounds
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d b : ℕ} {p z : ℕ × ℕ} {t : ZMod (f041FourierPeriod a)}
    (h : f041FourierWeight a d b p z t ≠ 0) :
    0 < d ∧ a.Q2*a.Q3 ≤ (d:ℝ)*z.1*z.2 ∧
      (d:ℝ)*z.1*z.2 ≤ 4*a.Q2*a.Q3 :=
  f041Endpoint_physical_product_bounds ha.2.2.2.1 ha.2.2.2.2.1
    (f041FourierWeight_physical_support h)

theorem f041UpperWeight_product_bounds
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d b : ℕ} {p z : ℕ × ℕ}
    (h : f041UpperWeight a d b p z ≠ 0) :
    0 < d ∧ a.Q2*a.Q3 ≤ (d:ℝ)*z.1*z.2 ∧
      (d:ℝ)*z.1*z.2 ≤ 4*a.Q2*a.Q3 :=
  f041Endpoint_physical_product_bounds ha.2.2.2.1 ha.2.2.2.2.1
    (f041UpperWeight_physical_support h)

private theorem f041Endpoint_originalScale_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d k w : ℕ} {z : ℕ × ℕ}
    (hw : w ∈ dyadicCarrier k) (hLam : actualDispersionLambda a d w ≠ 0)
    (hd : 0 < d) (hz : a.Q2*a.Q3 ≤ (d:ℝ)*z.1*z.2) :
    (2:ℝ)^k ≤ 4*(z.1:ℝ)*z.2 := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  apply (mul_le_mul_iff_right₀ hd').mp
  calc
    _ ≤ (d:ℝ)*w :=
      mul_le_mul_of_nonneg_left (dyadicCarrier_real_bounds hw).1 hd'.le
    _ ≤ 4*a.Q2*a.Q3 :=
      cross_active_factor_product_le a d w ha.2.2.2.1 ha.2.2.2.2.1 hLam
    _ ≤ 4*((d:ℝ)*z.1*z.2) := by linarith only [hz]
    _ = _ := by ring

/-- The original occupied Lambda and an actual nonzero Fourier term
share d, so the original product scale is at most four times the new one. -/
theorem f041FourierWeight_originalScale_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d k w b : ℕ} {p z : ℕ × ℕ} {t : ZMod (f041FourierPeriod a)}
    (hw : w ∈ dyadicCarrier k) (hLam : actualDispersionLambda a d w ≠ 0)
    (h : f041FourierWeight a d b p z t ≠ 0) :
    (2:ℝ)^k ≤ 4*(z.1:ℝ)*z.2 := by
  obtain ⟨hd,hlo,_⟩ := f041FourierWeight_product_bounds ha h
  exact f041Endpoint_originalScale_le ha hw hLam hd hlo

theorem f041UpperWeight_originalScale_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d k w b : ℕ} {p z : ℕ × ℕ}
    (hw : w ∈ dyadicCarrier k) (hLam : actualDispersionLambda a d w ≠ 0)
    (h : f041UpperWeight a d b p z ≠ 0) :
    (2:ℝ)^k ≤ 4*(z.1:ℝ)*z.2 := by
  obtain ⟨hd,hlo,_⟩ := f041UpperWeight_product_bounds ha h
  exact f041Endpoint_originalScale_le ha hw hLam hd hlo

private theorem f041Endpoint_dyadic_product_le
    {jS jR : ℕ} {z : ℕ × ℕ}
    (hs : z.1 ∈ dyadicCarrier jS) (hr : z.2 ∈ dyadicCarrier jR) :
    4*(z.1:ℝ)*z.2 ≤ 16*(2:ℝ)^jR*(2:ℝ)^jS := by
  have hs' : (z.1:ℝ) ≤ 2*(2:ℝ)^jS := by
    simpa only [pow_succ, mul_comm] using (dyadicCarrier_real_bounds hs).2.le
  have hr' : (z.2:ℝ) ≤ 2*(2:ℝ)^jR := by
    simpa only [pow_succ, mul_comm] using (dyadicCarrier_real_bounds hr).2.le
  calc
    _ ≤ 4*(2*(2:ℝ)^jS)*(2*(2:ℝ)^jR) := by gcongr
    _ = _ := by ring

/-- Endpoint/Fourier expansion permits independent rough owners. Each
actual nonzero term pays the fixed factor sixteen in the original scale. -/
theorem f041FourierWeight_dyadicScale_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d k w b jS jR : ℕ} {p z : ℕ × ℕ} {t : ZMod (f041FourierPeriod a)}
    (hw : w ∈ dyadicCarrier k) (hLam : actualDispersionLambda a d w ≠ 0)
    (h : f041FourierWeight a d b p z t ≠ 0)
    (hs : z.1 ∈ dyadicCarrier jS) (hr : z.2 ∈ dyadicCarrier jR) :
    (2:ℝ)^k ≤ 16*(2:ℝ)^jR*(2:ℝ)^jS :=
  (f041FourierWeight_originalScale_le ha hw hLam h).trans
    (f041Endpoint_dyadic_product_le hs hr)

theorem f041UpperWeight_dyadicScale_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d k w b jS jR : ℕ} {p z : ℕ × ℕ}
    (hw : w ∈ dyadicCarrier k) (hLam : actualDispersionLambda a d w ≠ 0)
    (h : f041UpperWeight a d b p z ≠ 0)
    (hs : z.1 ∈ dyadicCarrier jS) (hr : z.2 ∈ dyadicCarrier jR) :
    (2:ℝ)^k ≤ 16*(2:ℝ)^jR*(2:ℝ)^jS :=
  (f041UpperWeight_originalScale_le ha hw hLam h).trans
    (f041Endpoint_dyadic_product_le hs hr)

/-- The two actual nonzero coefficients may have different smooth
factorizations and rough owners. Their complete rough products are
nevertheless within a factor four because both physical products use d. -/
theorem f041FourierUpperWeight_product_comparable
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d b₁ b₂ : ℕ} {p₁ p₂ z₁ z₂ : ℕ × ℕ}
    {t : ZMod (f041FourierPeriod a)}
    (h₁ : f041FourierWeight a d b₁ p₁ z₁ t ≠ 0)
    (h₂ : f041UpperWeight a d b₂ p₂ z₂ ≠ 0) :
    (z₁.1:ℝ)*z₁.2 ≤ 4*(z₂.1:ℝ)*z₂.2 ∧
      (z₂.1:ℝ)*z₂.2 ≤ 4*(z₁.1:ℝ)*z₁.2 := by
  obtain ⟨hd,hlo₁,hhi₁⟩ := f041FourierWeight_product_bounds ha h₁
  obtain ⟨_,hlo₂,hhi₂⟩ := f041UpperWeight_product_bounds ha h₂
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · apply (mul_le_mul_iff_right₀ hd').mp
    calc
      _ = (d:ℝ)*z₁.1*z₁.2 := by ring
      _ ≤ 4*a.Q2*a.Q3 := hhi₁
      _ ≤ 4*((d:ℝ)*z₂.1*z₂.2) := by linarith only [hlo₂]
      _ = _ := by ring
  · apply (mul_le_mul_iff_right₀ hd').mp
    calc
      _ = (d:ℝ)*z₂.1*z₂.2 := by ring
      _ ≤ 4*a.Q2*a.Q3 := hhi₂
      _ ≤ 4*((d:ℝ)*z₁.1*z₁.2) := by linarith only [hlo₁]
      _ = _ := by ring

/-- The four rough owners remain independent. Their two product scales
are comparable by sixteen, as a consequence of the actual coefficients. -/
theorem f041FourierUpperWeight_dyadicProducts_comparable
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    {d b₁ b₂ jS₁ jR₁ jS₂ jR₂ : ℕ} {p₁ p₂ z₁ z₂ : ℕ × ℕ}
    {t : ZMod (f041FourierPeriod a)}
    (h₁ : f041FourierWeight a d b₁ p₁ z₁ t ≠ 0)
    (h₂ : f041UpperWeight a d b₂ p₂ z₂ ≠ 0)
    (hs₁ : z₁.1 ∈ dyadicCarrier jS₁) (hr₁ : z₁.2 ∈ dyadicCarrier jR₁)
    (hs₂ : z₂.1 ∈ dyadicCarrier jS₂) (hr₂ : z₂.2 ∈ dyadicCarrier jR₂) :
    (2:ℝ)^jR₁*(2:ℝ)^jS₁ ≤ 16*(2:ℝ)^jR₂*(2:ℝ)^jS₂ ∧
      (2:ℝ)^jR₂*(2:ℝ)^jS₂ ≤ 16*(2:ℝ)^jR₁*(2:ℝ)^jS₁ := by
  obtain ⟨h₁₂,h₂₁⟩ := f041FourierUpperWeight_product_comparable ha h₁ h₂
  have hlo₁ : (2:ℝ)^jR₁*(2:ℝ)^jS₁ ≤ (z₁.1:ℝ)*z₁.2 := by
    rw [mul_comm]
    exact mul_le_mul (dyadicCarrier_real_bounds hs₁).1
      (dyadicCarrier_real_bounds hr₁).1 (by positivity) (Nat.cast_nonneg _)
  have hlo₂ : (2:ℝ)^jR₂*(2:ℝ)^jS₂ ≤ (z₂.1:ℝ)*z₂.2 := by
    rw [mul_comm]
    exact mul_le_mul (dyadicCarrier_real_bounds hs₂).1
      (dyadicCarrier_real_bounds hr₂).1 (by positivity) (Nat.cast_nonneg _)
  exact ⟨hlo₁.trans (h₁₂.trans (f041Endpoint_dyadic_product_le hs₂ hr₂)),
    hlo₂.trans (h₂₁.trans (f041Endpoint_dyadic_product_le hs₁ hr₁))⟩

#print axioms f041FourierWeight_dyadicScale_le
#print axioms f041UpperWeight_dyadicScale_le
#print axioms f041FourierUpperWeight_product_comparable
#print axioms f041FourierUpperWeight_dyadicProducts_comparable
end
end ImbalancedChen.Part3.M001
