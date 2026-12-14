import Mathlib

/-!
F075.scale.rev1 — exact arithmetic parameterization.

This module records the scale choices *after* an actual positive cover
margin m0 has been certified from the frozen coarse policy:
  zeta < m0/256, sigma = zeta/2000,
  epsilonMax = min(10^-4, zeta/(1000 nu)),
  J = ceil(Lambda/(nu epsilon^2)),
  tauMax = m0/(256(J+2)).
It does not manufacture m0, q0, or alpha0. Their connection to every
valid label of the actual table remains a separate cover0/coverW proof.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section

def f075ScaleNu : ℝ := 249 / 448
def f075ScaleLambda : ℝ := 153 / 256

def f075ScaleZeta (m0 : ℝ) : ℝ := m0 / 512
def f075ScaleSigma (m0 : ℝ) : ℝ := f075ScaleZeta m0 / 2000
def f075ScaleEpsilonMax (m0 : ℝ) : ℝ :=
  min (1 / 10000 : ℝ) (f075ScaleZeta m0 / (1000 * f075ScaleNu))

def f075ScaleJ (epsilon : ℝ) : ℕ :=
  Nat.ceil (f075ScaleLambda / (f075ScaleNu * epsilon ^ 2))

def f075ScaleTauMax (m0 epsilon : ℝ) : ℝ :=
  m0 / (256 * ((f075ScaleJ epsilon : ℝ) + 2))

/-- A positive cover margin yields the required strict geometric
tolerance, with room to spare relative to m0/256. -/
theorem f075_scale_zeta_positive (m0 : ℝ) (hm0 : 0 < m0) :
    0 < f075ScaleZeta m0 ∧ f075ScaleZeta m0 < m0 / 256 := by
  constructor <;> dsimp [f075ScaleZeta] <;> linarith

/-- The auxiliary endpoint tolerance is fixed after zeta and remains
strictly positive. -/
theorem f075_scale_sigma_positive (m0 : ℝ) (hm0 : 0 < m0) :
    0 < f075ScaleSigma m0 ∧
      f075ScaleSigma m0 = f075ScaleZeta m0 / 2000 := by
  constructor
  · dsimp [f075ScaleSigma, f075ScaleZeta]
    positivity
  · rfl

/-- The common presieve upper scale is positive and obeys both prescribed
upper bounds. -/
theorem f075_scale_epsilonMax_bounds (m0 : ℝ) (hm0 : 0 < m0) :
    0 < f075ScaleEpsilonMax m0 ∧
      f075ScaleEpsilonMax m0 ≤ 1 / 10000 ∧
      f075ScaleEpsilonMax m0 ≤
        f075ScaleZeta m0 / (1000 * f075ScaleNu) := by
  have hnu : 0 < f075ScaleNu := by norm_num [f075ScaleNu]
  have hz := (f075_scale_zeta_positive m0 hm0).1
  have hzlt := (f075_scale_zeta_positive m0 hm0).2
  have hden : 0 < 1000 * f075ScaleNu := mul_pos (by norm_num) hnu
  have hsecond : 0 < f075ScaleZeta m0 / (1000 * f075ScaleNu) :=
    div_pos hz hden
  unfold f075ScaleEpsilonMax
  exact ⟨lt_min (by norm_num) hsecond, min_le_left _ _, min_le_right _ _⟩

/-- The ceiling J is the least natural scale at least Lambda/(nu epsilon²). -/
theorem f075_scale_J_lower (epsilon : ℝ) :
    f075ScaleLambda / (f075ScaleNu * epsilon ^ 2) ≤
      (f075ScaleJ epsilon : ℝ) := by
  exact Nat.le_ceil _

/-- The V4 rounding ceiling is always a positive finite real scale. -/
theorem f075_scale_tauMax_positive (m0 epsilon : ℝ) (hm0 : 0 < m0) :
    0 < f075ScaleTauMax m0 epsilon := by
  unfold f075ScaleTauMax
  apply div_pos hm0
  positivity

/-- The exact tau ceiling required by F075.scale.rev1. -/
theorem f075_scale_tauMax_exact (m0 epsilon : ℝ) :
    f075ScaleTauMax m0 epsilon =
      m0 / (256 * ((f075ScaleJ epsilon : ℝ) + 2)) := rfl

/-- The still-to-be-derived local scale condition from F075.scale.rev1.
q0 and alpha0 must be the actual local-scale and residue parameters of
the selected physical coefficient, not arbitrary substitutes. -/
def F075ScaleLocalAdmissibility (m0 q0 alpha0 : ℝ) : Prop :=
  0 < m0 ∧ |q0 - 1| < m0 / 256 ∧ |alpha0 - 1| < m0 / 256

/-- Conditional scale package: once the actual cover margin and the
actual q0/alpha0 closeness are supplied, all numerical choices are fixed
in the prescribed order. This theorem deliberately does not assert that
the raw table already supplies that margin. -/
theorem f075_scale_rev1_parameter_package
    (m0 q0 alpha0 : ℝ)
    (hlocal : F075ScaleLocalAdmissibility m0 q0 alpha0) :
    0 < f075ScaleZeta m0 ∧
    f075ScaleZeta m0 < m0 / 256 ∧
    f075ScaleSigma m0 = f075ScaleZeta m0 / 2000 ∧
    0 < f075ScaleEpsilonMax m0 ∧
    f075ScaleEpsilonMax m0 ≤ 1 / 10000 ∧
    f075ScaleEpsilonMax m0 ≤
      f075ScaleZeta m0 / (1000 * f075ScaleNu) ∧
    |q0 - 1| < m0 / 256 ∧ |alpha0 - 1| < m0 / 256 ∧
    ∀ epsilon : ℝ, 0 < epsilon →
      0 < f075ScaleTauMax m0 epsilon ∧
      f075ScaleJ epsilon =
        Nat.ceil (f075ScaleLambda / (f075ScaleNu * epsilon ^ 2)) ∧
      f075ScaleTauMax m0 epsilon =
        m0 / (256 * ((f075ScaleJ epsilon : ℝ) + 2)) := by
  rcases hlocal with ⟨hm0, hq0, ha0⟩
  have hz := f075_scale_zeta_positive m0 hm0
  have hs := f075_scale_sigma_positive m0 hm0
  have he := f075_scale_epsilonMax_bounds m0 hm0
  refine ⟨hz.1, hz.2, hs.2, he.1, he.2.1, he.2.2, hq0, ha0, ?_⟩
  intro epsilon hepsilon
  exact ⟨f075_scale_tauMax_positive m0 epsilon hm0, rfl,
    f075_scale_tauMax_exact m0 epsilon⟩

/-- The literal positive presieve tolerance pays the linear scale
budget. This does not supply the still-required complete cover margin. -/
theorem f075_scale_presieve_budget (m0 epsilon : ℝ) (hm0 : 0 < m0)
    (he : epsilon ≤ f075ScaleEpsilonMax m0) :
    (1000 * f075ScaleNu) * epsilon ≤ f075ScaleZeta m0 := by
  have hn : 0 < 1000 * f075ScaleNu := by norm_num [f075ScaleNu]
  have hb := he.trans (f075_scale_epsilonMax_bounds m0 hm0).2.2
  simpa only [mul_comm] using (le_div_iff₀ hn).mp hb

/-- The prescribed fine mesh pays at most m0/256 for every rank
bounded by the original ceiling J, including two extra slots. -/
theorem f075_scale_rank_rounding_budget (m0 epsilon tau : ℝ) (r : ℕ)
    (ht0 : 0 ≤ tau) (ht : tau ≤ f075ScaleTauMax m0 epsilon)
    (hr : r ≤ f075ScaleJ epsilon) :
    ((r : ℝ) + 2) * tau ≤ m0 / 256 := by
  have hden : 0 < 256 * ((f075ScaleJ epsilon : ℝ) + 2) := by positivity
  unfold f075ScaleTauMax at ht
  have hm := (le_div_iff₀ hden).mp ht
  have hr' : (r : ℝ) ≤ (f075ScaleJ epsilon : ℝ) := by exact_mod_cast hr
  calc
    _ ≤ ((f075ScaleJ epsilon : ℝ) + 2) * tau :=
      mul_le_mul_of_nonneg_right (by linarith only [hr']) ht0
    _ ≤ _ := by nlinarith only [hm]

/-- Full rank coordinate displacement, with two further slots paid.
The input is an actual coordinatewise mesh bound, not a claim that
all valid labels already obey a complete cover. -/
theorem f075_scale_coordinate_sum_budget (m0 epsilon tau : ℝ) (r : ℕ)
    (ht0 : 0 ≤ tau) (ht : tau ≤ f075ScaleTauMax m0 epsilon)
    (hr : r ≤ f075ScaleJ epsilon)
    (x y : Fin r → ℝ) (hxy : ∀ i, |x i - y i| ≤ tau) :
    |(∑ i, x i) - (∑ i, y i)| + 2 * tau ≤ m0 / 256 := by
  rw [← Finset.sum_sub_distrib]
  have hsum : |∑ i : Fin r, x i - y i| ≤ (r : ℝ) * tau := by
    calc
      _ ≤ ∑ i : Fin r, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin r, tau := Finset.sum_le_sum (fun i _ => hxy i)
      _ = _ := by simp
  have hb := f075_scale_rank_rounding_budget m0 epsilon tau r ht0 ht hr
  linarith only [hsum, hb]


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_scale_rev1_parameter_package

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_scale_presieve_budget
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_scale_rank_rounding_budget
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_scale_coordinate_sum_budget
