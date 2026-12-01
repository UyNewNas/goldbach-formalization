import ImbalancedChen.P3BM001FilteredBDH
import ImbalancedChen.P3BM001VarianceDivisor
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

/-!
# The principal-variance divisor-mean budget

This module pays the literal auxiliary divisor cost in `ana:filtered-BDH`.
The exponent `4 + 2*C0` is averaged over the original rough carrier; it is
never hidden in a constant depending on the auxiliary integer.  The single
constant and threshold are chosen before the atom, both block scales, and
the finite rough carrier.  The permitted rough cap is `T <= 4*x^2`.

The only analytic hypothesis is the existing `UniformAuxiliarySW` on the
same complex alpha family.  No absolute-value replacement of alpha is made.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- An arbitrary finite rough carrier below `2*T` has the ordinary fixed
divisor moment.  In particular, this applies to the original dyadic carrier
and all of its arithmetic subsets. -/
theorem principalVariance_rough_divisor_mean
    (R : Finset ℕ) {T : ℝ} (hT : 1 ≤ T)
    (hR : R ⊆ Icc 1 (Nat.floor (2*T))) (j : ℕ) :
    (∑ r ∈ R, (r.divisors.card : ℝ)^j) ≤
      2*T*(1+Real.log (2*T))^(2^j-1) := by
  have hsub : R ⊆ Ioc 0 (Nat.floor (2*T)) := by
    intro r hr
    obtain ⟨hr0, hrT⟩ := mem_Icc.mp (hR hr)
    exact mem_Ioc.mpr ⟨hr0, hrT⟩
  calc
    _ ≤ ∑ r ∈ Ioc 0 (Nat.floor (2*T)), (r.divisors.card : ℝ)^j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => by positivity)
    _ ≤ _ := by
      simpa only [fouvryTau_two] using
        (sum_fouvryTau_pow_le_real (k := 2) (r := j) (by norm_num)
          (x := 2*T) (by linarith))

private theorem principalVariance_rough_log_le
    {T x : ℝ} (hT : 1 ≤ T) (hTx : T ≤ 4*x^2)
    (hx : Real.exp 1 ≤ x) :
    1+Real.log (2*T) ≤ (3+Real.log 8)*Real.log x := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using
      (Real.log_le_log (Real.exp_pos 1) hx)
  have hcap : 2*T ≤ 8*x^2 := by linarith
  have hh := Real.log_le_log (by linarith : 0 < 2*T) hcap
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (pow_ne_zero 2 hx0.ne'),
    Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hlog8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  calc
    1+Real.log (2*T) ≤ 1+(Real.log 8+2*Real.log x) := add_le_add le_rfl hh
    _ = (1+Real.log 8)+2*Real.log x := by ring
    _ ≤ (1+Real.log 8)*Real.log x+2*Real.log x :=
      add_le_add
        (le_mul_of_one_le_right (by linarith : 0 ≤ 1+Real.log 8) hlog) le_rfl
    _ = _ := by ring

/-- The weighted double sum produced by finite Gram/Cauchy is paid by the
accepted filtered-BDH estimate and the ordinary rough divisor mean.

The BDH logarithmic precision is `A + (2^(4+2*C0)-1)`.  Thus the exact
divisor-mean logarithm is paid before choosing any atom or block.  The rough
cap allows the original polynomial support; no pointwise subpower bound is
used on the rough integers. -/
theorem uniformAuxiliarySW_principalWeightedSum
    {ι : Type*} (F : ι → MediumAtom) (C0 : ℕ)
    (hSW : UniformAuxiliarySW F C0)
    (hU : ∀ i, 1 ≤ (F i).U) (hV : ∀ i, 1 ≤ (F i).V)
    (ha : ∀ i, ∀ n ∈ (F i).alphaCarrier, ‖(F i).alpha n‖ ≤ 1)
    {sigma : ℝ} (hsigma : 0 < sigma) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale →
      ∀ (Y T : ℝ) (R : Finset ℕ),
        1 ≤ Y → Y ≤ (F i).U * (F i).scale^(-sigma/3) →
        1 ≤ T → T ≤ 4*(F i).scale^2 →
        R ⊆ Icc 1 (Nat.floor (2*T)) →
        2/(Y*T) * (∑ r ∈ R, (r.divisors.card : ℝ)^4 *
          ∑ ell ∈ Icc 1 (Nat.floor (8*Y)), (ell.divisors.card : ℝ)^5 *
            centeredEnergy (F i).alphaCarrier (F i).alpha ell r) ≤
          C * (F i).U^2 / (Y*(Real.log (F i).scale)^A) := by
  let j : ℕ := 4+2*C0
  let E : ℕ := 2^j-1
  let K : ℝ := 3+Real.log 8
  have hK : 0 < K := by
    have hh := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)
    dsimp only [K]
    linarith
  obtain ⟨C, hC, xB, hxB, hBDH⟩ :=
    uniformAuxiliarySW_filteredBDH F C0 hSW hU hV ha hsigma
      (5 : ℕ) (A+(E : ℝ))
  let Cout : ℝ := 4*C*K^E
  have hCout : 0 < Cout := by dsimp only [Cout]; positivity
  refine ⟨Cout, hCout, max xB (Real.exp 1),
    hxB.trans_le (le_max_left _ _), ?_⟩
  intro i hi Y T R hY hmargin hT hTx hR
  let d := F i
  let L := Real.log d.scale
  have hiB : xB ≤ d.scale := (le_max_left _ _).trans hi
  have hxe : Real.exp 1 ≤ d.scale := (le_max_right _ _).trans hi
  have hlog : 1 ≤ L := by
    simpa only [Real.log_exp] using
      (Real.log_le_log (Real.exp_pos 1) hxe)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hbound (r : ℕ) (hr : r ∈ R) :
      (∑ ell ∈ Icc 1 (Nat.floor (8*Y)), (ell.divisors.card : ℝ)^5 *
        centeredEnergy d.alphaCarrier d.alpha ell r) ≤
        C * (r.divisors.card : ℝ)^(2*C0) * d.U^2 /
          L^(A+(E : ℝ)) := by
    have hr0 : 0 < r := (mem_Icc.mp (hR hr)).1
    simpa only [Real.rpow_natCast] using
      (hBDH i hiB r Y hr0 hY hmargin)
  have hsum :
      (∑ r ∈ R, (r.divisors.card : ℝ)^4 *
        ∑ ell ∈ Icc 1 (Nat.floor (8*Y)), (ell.divisors.card : ℝ)^5 *
          centeredEnergy d.alphaCarrier d.alpha ell r) ≤
        (C*d.U^2/L^(A+(E : ℝ))) *
          ∑ r ∈ R, (r.divisors.card : ℝ)^j := by
    calc
      _ ≤ ∑ r ∈ R, (r.divisors.card : ℝ)^4 *
          (C*(r.divisors.card : ℝ)^(2*C0)*d.U^2/L^(A+(E : ℝ))) :=
        sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (hbound r hr)
          (by positivity))
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r _
        dsimp only [j]
        rw [pow_add]
        ring
  have hrough := principalVariance_rough_divisor_mean R hT hR j
  have hroughlog : 1+Real.log (2*T) ≤ K*L :=
    principalVariance_rough_log_le hT hTx hxe
  have hroughlog0 : 0 ≤ 1+Real.log (2*T) := by
    have hh := Real.log_nonneg (by linarith : 1 ≤ 2*T)
    linarith
  have hmean : (∑ r ∈ R, (r.divisors.card : ℝ)^j) ≤
      2*T*K^E*L^E := by
    calc
      _ ≤ 2*T*(1+Real.log (2*T))^E := hrough
      _ ≤ 2*T*(K*L)^E :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hroughlog0 hroughlog E) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hdouble := hsum.trans
    (mul_le_mul_of_nonneg_left hmean (by positivity))
  calc
    _ ≤ 2/(Y*T) * ((C*d.U^2/L^(A+(E : ℝ))) *
        (2*T*K^E*L^E)) :=
      mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = _ := by
      change 2/(Y*T) * ((C*d.U^2/L^(A+(E : ℝ))) *
        (2*T*K^E*L^E)) = Cout*d.U^2/(Y*L^A)
      rw [Real.rpow_add hL A (E : ℝ), Real.rpow_natCast]
      dsimp only [Cout]
      field_simp [hY0.ne', hT0.ne', (Real.rpow_pos_of_pos hL A).ne',
        pow_ne_zero E hL.ne'] <;> ring

/-- Principal variance for the original complex alpha family.  The lower
level `Y/2` allows the complete support of the fixed smooth q majorant.
All constants precede the finite q,d,r carriers and their coefficients. -/
theorem uniformAuxiliarySW_principalVariance
    {ι : Type*} (F : ι → MediumAtom) (C0 : ℕ)
    (hSW : UniformAuxiliarySW F C0)
    (hU : ∀ i, 1 ≤ (F i).U) (hV : ∀ i, 1 ≤ (F i).V)
    (ha : ∀ i, ∀ n ∈ (F i).alphaCarrier, ‖(F i).alpha n‖ ≤ 1)
    {sigma : ℝ} (hsigma : 0 < sigma) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale →
      ∀ (Y T : ℝ) (Q D R : Finset ℕ)
        (eta : ℕ → ℕ → ℂ) (psi : ℕ → ℝ),
        1 ≤ Y → Y ≤ (F i).U * (F i).scale^(-sigma/3) →
        1 ≤ T → T ≤ 4*(F i).scale^2 →
        (∀ q ∈ Q, 0 < q) → (∀ d ∈ D, 0 < d) →
        (∀ r ∈ R, T ≤ (r : ℝ)) →
        R ⊆ Icc 1 (Nat.floor (2*T)) →
        (∀ q ∈ Q, ∀ d ∈ D,
          Y/2 ≤ ((q*d : ℕ) : ℝ) ∧ q*d ≤ Nat.floor (8*Y)) →
        (∀ q ∈ Q, 0 ≤ psi q ∧ psi q ≤ 1) →
        (∀ d ∈ D, ∀ r ∈ R,
          ‖eta d r‖ ≤ (d.divisors.card : ℝ)*(r.divisors.card : ℝ)) →
        (varianceBlock (F i).alphaCarrier Q D R (F i).alpha eta psi).re ≤
          C * (F i).U^2 / (Y*(Real.log (F i).scale)^A) := by
  obtain ⟨C, hC, x0, hx0, hbound⟩ :=
    uniformAuxiliarySW_principalWeightedSum F C0 hSW hU hV ha hsigma A
  refine ⟨2*C, by positivity, x0, hx0, ?_⟩
  intro i hi Y T Q D R eta psi hY hmargin hT hTx hQ hD hRlo hRhi
    hlevel hpsi heta
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hcardNat : R.card ≤ Nat.floor (2*T) := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hRhi
  have hcard : (R.card : ℝ) ≤ 2*T :=
    (show (R.card : ℝ) ≤ (Nat.floor (2*T) : ℝ) by exact_mod_cast hcardNat).trans
      (Nat.floor_le (by positivity))
  have hf := varianceBlock_re_le_divisorWeightedCenteredEnergy
    (F i).alphaCarrier Q D R (F i).alpha eta psi (Y/2) T (Nat.floor (8*Y))
    (by positivity) hT0 hQ hD hRlo hcard hlevel hpsi heta
  have hb := hbound i hi Y T R hY hmargin hT hTx hRhi
  calc
    _ ≤ 2/((Y/2)*T) * (∑ r ∈ R, (r.divisors.card : ℝ)^4 *
        ∑ ell ∈ Icc 1 (Nat.floor (8*Y)), (ell.divisors.card : ℝ)^5 *
          centeredEnergy (F i).alphaCarrier (F i).alpha ell r) := hf
    _ = 2 * (2/(Y*T) * (∑ r ∈ R, (r.divisors.card : ℝ)^4 *
        ∑ ell ∈ Icc 1 (Nat.floor (8*Y)), (ell.divisors.card : ℝ)^5 *
          centeredEnergy (F i).alphaCarrier (F i).alpha ell r)) := by
      field_simp [hY0.ne', hT0.ne'] <;> ring
    _ ≤ 2 * (C*(F i).U^2/(Y*(Real.log (F i).scale)^A)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end
end ImbalancedChen.Part3.M001
