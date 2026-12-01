import ImbalancedChen.P3BM001PrincipalVariance

/-!
# The literal fixed-support Lambda of the 1106 manuscript

The two divisor antidiagonals are exactly st=d and uv=r. Individual
supports are fixed before q,d,r are selected. Both original gamma factors
remain inside the complex sum, and Lambda has no q argument.

This finite formula is ana:Lambda on its fixed individual supports. Its
identification with an entire dyadic ownership/decomposition of the original
signed discrepancy is a separate obligation; no such identification is
asserted by this module.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Literal ana:Lambda, including the original physical factor supports. -/
def literalLambda (a : MediumAtom) (Is It Iu Iv : Finset ℕ) (d r : ℕ) : ℂ :=
  ∑ p ∈ d.divisorsAntidiagonal, ∑ z ∈ r.divisorsAntidiagonal,
    if p.1 ∈ Is ∧ p.2 ∈ It ∧ z.1 ∈ Iu ∧ z.2 ∈ Iv ∧
        z.1*p.1 ∈ factorCarrier a.Q2 ∧ z.2*p.2 ∈ factorCarrier a.Q3 then
      a.gamma2 (z.1*p.1) * a.gamma3 (z.2*p.2)
    else 0

/-- The manuscript coefficient has the exact divisor budget needed by BDH.
No positivity or reality of gamma2/gamma3 is assumed. -/
theorem literalLambda_norm_le (a : MediumAtom)
    (h2 : ∀ n ∈ factorCarrier a.Q2, ‖a.gamma2 n‖ ≤ 1)
    (h3 : ∀ n ∈ factorCarrier a.Q3, ‖a.gamma3 n‖ ≤ 1)
    (Is It Iu Iv : Finset ℕ) (d r : ℕ) :
    ‖literalLambda a Is It Iu Iv d r‖ ≤
      (d.divisors.card : ℝ)*(r.divisors.card : ℝ) := by
  have hcard (n : ℕ) : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors]
    exact Finset.card_map _
  unfold literalLambda
  calc
    _ ≤ ∑ p ∈ d.divisorsAntidiagonal,
        ‖∑ z ∈ r.divisorsAntidiagonal,
          if p.1 ∈ Is ∧ p.2 ∈ It ∧ z.1 ∈ Iu ∧ z.2 ∈ Iv ∧
              z.1*p.1 ∈ factorCarrier a.Q2 ∧ z.2*p.2 ∈ factorCarrier a.Q3 then
            a.gamma2 (z.1*p.1) * a.gamma3 (z.2*p.2) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ d.divisorsAntidiagonal,
        ∑ _z ∈ r.divisorsAntidiagonal, (1 : ℝ) := by
      apply sum_le_sum
      intro p _
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro z _
      split_ifs with h
      · rw [norm_mul]
        exact (mul_le_mul (h2 _ h.2.2.2.2.1) (h3 _ h.2.2.2.2.2)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · simp only [norm_zero, zero_le_one]
    _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_one, hcard]

private theorem varianceReal_gram_symm (ell r s : ℕ) :
    gram ell r s = gram ell s r := by
  unfold gram
  rw [show ell * r * s = ell * s * r by ac_rfl]
  congr 1
  ring

private theorem varianceReal_star (S Q D R : Finset ℕ)
    (alpha : ℕ → ℂ) (eta : ℕ → ℕ → ℂ) (psi : ℕ → ℝ) :
    star (varianceBlock S Q D R alpha eta psi) =
      varianceBlock S Q D R alpha eta psi := by
  unfold varianceBlock
  simp only [star_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  simp only [star_mul, star_sum, star_star]
  rw [varianceReal_gram_symm (q * d) s r]
  simp only [Complex.star_def, Complex.conj_ofReal, mul_comm, mul_left_comm, mul_assoc]

theorem varianceBlock_im_eq_zero (S Q D R : Finset ℕ)
    (alpha : ℕ → ℂ) (eta : ℕ → ℕ → ℂ) (psi : ℕ → ℝ) :
    (varianceBlock S Q D R alpha eta psi).im = 0 := by
  have h := congrArg Complex.im (varianceReal_star S Q D R alpha eta psi)
  change -(varianceBlock S Q D R alpha eta psi).im =
    (varianceBlock S Q D R alpha eta psi).im at h
  linarith

theorem varianceBlock_norm_eq_re (S Q D R : Finset ℕ)
    (alpha : ℕ → ℂ) (eta : ℕ → ℕ → ℂ) (psi : ℕ → ℝ)
    (hQ : ∀ q ∈ Q, 0 < q) (hD : ∀ d ∈ D, 0 < d)
    (hR : ∀ r ∈ R, 0 < r) (hpsi : ∀ q ∈ Q, 0 ≤ psi q) :
    ‖varianceBlock S Q D R alpha eta psi‖ =
      (varianceBlock S Q D R alpha eta psi).re := by
  have hreal : ((varianceBlock S Q D R alpha eta psi).re : ℂ) =
      varianceBlock S Q D R alpha eta psi := by
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · simp only [Complex.ofReal_im, varianceBlock_im_eq_zero]
  calc
    _ = ‖((varianceBlock S Q D R alpha eta psi).re : ℂ)‖ :=
      congrArg norm hreal.symm
    _ = |(varianceBlock S Q D R alpha eta psi).re| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    _ = _ := abs_of_nonneg
      (varianceBlock_re_nonneg S Q D R alpha eta psi hQ hD hR hpsi)


/-- The manuscript's principal variance with its literal fixed-support
Lambda and the common V*h0 factor.  The SW, coefficient and geometric
premises are the original manuscript premises; no free eta budget remains.
The output norm is justified by the exact real-valuedness of varianceBlock. -/
theorem uniformAuxiliarySW_literalPrincipalVariance
    {ι : Type*} (F : ι → MediumAtom) (C0 : ℕ)
    (hSW : UniformAuxiliarySW F C0)
    (hU : ∀ i, 1 ≤ (F i).U) (hV : ∀ i, 1 ≤ (F i).V)
    (ha : ∀ i, ∀ n ∈ (F i).alphaCarrier, ‖(F i).alpha n‖ ≤ 1)
    (h2 : ∀ i, ∀ n ∈ factorCarrier (F i).Q2, ‖(F i).gamma2 n‖ ≤ 1)
    (h3 : ∀ i, ∀ n ∈ factorCarrier (F i).Q3, ‖(F i).gamma3 n‖ ≤ 1)
    {sigma : ℝ} (hsigma : 0 < sigma) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale →
      ∀ (Y T : ℝ) (Q D R Is It Iu Iv : Finset ℕ)
        (psi : ℕ → ℝ) (h0 : ℝ),
        1 ≤ Y → Y ≤ (F i).U * (F i).scale^(-sigma/3) →
        1 ≤ T → T ≤ 4*(F i).scale^2 →
        (∀ q ∈ Q, 0 < q) → (∀ d ∈ D, 0 < d) →
        (∀ r ∈ R, T ≤ (r : ℝ)) →
        R ⊆ Icc 1 (Nat.floor (2*T)) →
        (∀ q ∈ Q, ∀ d ∈ D,
          Y/2 ≤ ((q*d : ℕ) : ℝ) ∧ q*d ≤ Nat.floor (8*Y)) →
        (∀ q ∈ Q, 0 ≤ psi q ∧ psi q ≤ 1) →
        ‖(((F i).V*h0 : ℝ) : ℂ) *
          varianceBlock (F i).alphaCarrier Q D R (F i).alpha
            (literalLambda (F i) Is It Iu Iv) psi‖ ≤
          C*(F i).V*|h0| *(F i).U^2 / (Y*(Real.log (F i).scale)^A) := by
  obtain ⟨C, hC, x0, hx0, hbound⟩ :=
    uniformAuxiliarySW_principalVariance F C0 hSW hU hV ha hsigma A
  refine ⟨C, hC, x0, hx0, ?_⟩
  intro i hi Y T Q D R Is It Iu Iv psi h0 hY hmargin hT hTx hQ hD hRlo hRhi
    hlevel hpsi
  have hRpos : ∀ r ∈ R, 0 < r := by
    intro r hr
    have h : (0 : ℝ) < r :=
      (zero_lt_one.trans_le hT).trans_le (hRlo r hr)
    exact_mod_cast h
  have heta : ∀ d ∈ D, ∀ r ∈ R,
      ‖literalLambda (F i) Is It Iu Iv d r‖ ≤
        (d.divisors.card : ℝ)*(r.divisors.card : ℝ) := by
    intro d _ r _
    exact literalLambda_norm_le (F i) (h2 i) (h3 i) Is It Iu Iv d r
  have hb := hbound i hi Y T Q D R (literalLambda (F i) Is It Iu Iv) psi
    hY hmargin hT hTx hQ hD hRlo hRhi hlevel hpsi heta
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (zero_le_one.trans (hV i)),
    varianceBlock_norm_eq_re _ _ _ _ _ _ _ hQ hD hRpos (fun q hq => (hpsi q hq).1)]
  calc
    _ ≤ (F i).V*|h0| * (C*(F i).U^2/(Y*(Real.log (F i).scale)^A)) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (zero_le_one.trans (hV i)) (abs_nonneg h0))
    _ = _ := by ring


open MeasureTheory

/-- Literal ana:principal-variance with the same fixed majorant sampled at
q/Q1 and its integral h0. Individual Lambda supports remain fixed throughout
the q,d,r,s sums. -/
def literalPrincipalVariance (a : MediumAtom)
    (Q D R Is It Iu Iv : Finset ℕ) (psi : ℝ → ℝ) : ℂ :=
  ((a.V * (∫ t : ℝ, psi t) : ℝ) : ℂ) *
    varianceBlock a.alphaCarrier Q D R a.alpha
      (literalLambda a Is It Iu Iv) (fun q => psi ((q : ℝ)/a.Q1))

theorem literalPrincipalVariance_re_nonneg (a : MediumAtom)
    (Q D R Is It Iu Iv : Finset ℕ) (psi : ℝ → ℝ)
    (hV : 0 ≤ a.V) (hpsi : ∀ t, 0 ≤ psi t)
    (hQ : ∀ q ∈ Q, 0 < q) (hD : ∀ d ∈ D, 0 < d)
    (hR : ∀ r ∈ R, 0 < r) :
    0 ≤ (literalPrincipalVariance a Q D R Is It Iu Iv psi).re := by
  unfold literalPrincipalVariance
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (mul_nonneg hV (integral_nonneg hpsi))
    (varianceBlock_re_nonneg _ _ _ _ _ _ _ hQ hD hR (fun q _ => hpsi _))

/-- The principal-variance estimate after fixing the manuscript's majorant.
Its integral is absorbed into one positive family-uniform constant. This
is the stated V*U^2/(Y*log(x)^A) scale, with no free eta or h0 premise. -/
theorem uniformAuxiliarySW_literalPrincipalVariance_bound
    {ι : Type*} (F : ι → MediumAtom) (C0 : ℕ)
    (hSW : UniformAuxiliarySW F C0)
    (hU : ∀ i, 1 ≤ (F i).U) (hV : ∀ i, 1 ≤ (F i).V)
    (ha : ∀ i, ∀ n ∈ (F i).alphaCarrier, ‖(F i).alpha n‖ ≤ 1)
    (h2 : ∀ i, ∀ n ∈ factorCarrier (F i).Q2, ‖(F i).gamma2 n‖ ≤ 1)
    (h3 : ∀ i, ∀ n ∈ factorCarrier (F i).Q3, ‖(F i).gamma3 n‖ ≤ 1)
    {sigma : ℝ} (hsigma : 0 < sigma) (A : ℝ)
    (psi : ℝ → ℝ) (hpsi : ∀ t, 0 ≤ psi t ∧ psi t ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale →
      ∀ (Y T : ℝ) (Q D R Is It Iu Iv : Finset ℕ),
        1 ≤ Y → Y ≤ (F i).U * (F i).scale^(-sigma/3) →
        1 ≤ T → T ≤ 4*(F i).scale^2 →
        (∀ q ∈ Q, 0 < q) → (∀ d ∈ D, 0 < d) →
        (∀ r ∈ R, T ≤ (r : ℝ)) →
        R ⊆ Icc 1 (Nat.floor (2*T)) →
        (∀ q ∈ Q, ∀ d ∈ D,
          Y/2 ≤ ((q*d : ℕ) : ℝ) ∧ q*d ≤ Nat.floor (8*Y)) →
        ‖literalPrincipalVariance (F i) Q D R Is It Iu Iv psi‖ ≤
          C*(F i).V*(F i).U^2 / (Y*(Real.log (F i).scale)^A) := by
  obtain ⟨C, hC, xB, hxB, hb⟩ :=
    uniformAuxiliarySW_literalPrincipalVariance F C0 hSW hU hV ha h2 h3 hsigma A
  let H : ℝ := |∫ t : ℝ, psi t|
  refine ⟨C*(H+1), mul_pos hC (by dsimp [H]; positivity),
    max xB (Real.exp 1), hxB.trans_le (le_max_left _ _), ?_⟩
  intro i hi Y T Q D R Is It Iu Iv hY hmargin hT hTx hQ hD hRlo hRhi hlevel
  have hiB : xB ≤ (F i).scale := (le_max_left _ _).trans hi
  have hxe : Real.exp 1 ≤ (F i).scale := (le_max_right _ _).trans hi
  have hlog : 1 ≤ Real.log (F i).scale := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hden : 0 ≤ Y*(Real.log (F i).scale)^A :=
    mul_nonneg (zero_le_one.trans hY) (Real.rpow_nonneg (by linarith) A)
  have hh := hb i hiB Y T Q D R Is It Iu Iv
    (fun q => psi ((q : ℝ)/(F i).Q1)) (∫ t : ℝ, psi t)
    hY hmargin hT hTx hQ hD hRlo hRhi hlevel (fun q _ => hpsi _)
  change ‖literalPrincipalVariance (F i) Q D R Is It Iu Iv psi‖ ≤
    C*(F i).V*H*(F i).U^2 / (Y*(Real.log (F i).scale)^A) at hh
  refine hh.trans (div_le_div_of_nonneg_right ?_ hden)
  calc
    _ ≤ C*(F i).V*(H+1)*(F i).U^2 := by
      have hH : H ≤ H+1 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH
          (mul_nonneg hC.le (zero_le_one.trans (hV i)))) (sq_nonneg _)
    _ = _ := by ring

end
end ImbalancedChen.Part3.M001
