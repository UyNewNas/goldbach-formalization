import ImbalancedChen.P3BM001FiniteZeroFrequency
import ImbalancedChen.P3BM001GramPositive
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite principal-variance diagonal bound

Finite diagonal bound for the current M001 `varianceBlock`, with its literal
`gram`, `centeredMass`, and `centeredEnergy`.  The period-average interface is
reused from `P3BM001GramPositive` at project ref 94790d4.  The finite Cauchy
interface is `Finset.sum_mul_sq_le_sq_mul_sq`, checked at Mathlib revision
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.

The common period is ell * (prod R)^2, so it covers ell*r*s even when r = s.
Its size disappears on averaging.  The coefficient is phi(ell) only once;
the complex coefficient eta is never required to be nonnegative or bounded.
No actual-family or old principal-variance source-only module is imported.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

private theorem varianceDiagonal_gramFeature_norm_le (ell r v : ℕ) :
    ‖(gramFeature ell r v : ℂ)‖ ≤ 1 / ((ell * r).totient : ℝ) := by
  unfold gramFeature
  split_ifs with h
  · simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      norm_div, norm_one, Complex.norm_natCast] using
      (le_refl (1 / ((ell * r).totient : ℝ)))
  · simp only [Complex.ofReal_zero, norm_zero]
    positivity

private theorem varianceDiagonal_gram_eq_phi_center (ell r s : ℕ) :
    gram ell r s = (ell.totient : ℝ) * gramCenter ell r s := by
  unfold gram gramCenter
  ring

/-- The literal Gram form, bounded by its reciprocal-totient diagonal.
The only loss from the finite Cauchy inequality is the size of R. -/
private theorem varianceDiagonal_gram_quadratic_le
    (ell : ℕ) (R : Finset ℕ) (hell : 0 < ell)
    (hR : ∀ r ∈ R, 0 < r) (z : ℕ → ℂ) :
    (∑ r ∈ R, ∑ s ∈ R, z r * star (z s) * (gram ell r s : ℂ)).re ≤
      (ell.totient : ℝ) * (R.card : ℝ) *
        ∑ r ∈ R, ‖z r‖ ^ 2 / ((ell * r).totient : ℝ) ^ 2 := by
  let P := ∏ r ∈ R, r
  let L := ell * P ^ 2
  have hP : 0 < P := prod_pos (fun r hr => hR r hr)
  have hL : 0 < L := Nat.mul_pos hell (pow_pos hP _)
  have hd (r s : ℕ) (hr : r ∈ R) (hs : s ∈ R) : ell * r * s ∣ L := by
    have h1 : r ∣ P := dvd_prod_of_mem (fun n : ℕ => n) hr
    have h2 : s ∣ P := dvd_prod_of_mem (fun n : ℕ => n) hs
    have h := mul_dvd_mul (dvd_refl ell) (mul_dvd_mul h1 h2)
    simpa only [L, pow_two, mul_assoc] using h
  let a := fun (r v : ℕ) => z r * (gramFeature ell r v : ℂ)
  let C := (ell.totient : ℝ) / (L : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (r s : ℕ) (hr : r ∈ R) (hs : s ∈ R) :
      z r * star (z s) * (gram ell r s : ℂ) =
        (C : ℂ) * ∑ v ∈ range L, a r v * star (a s v) := by
    rw [varianceDiagonal_gram_eq_phi_center,
      gramCenter_eq_period_average hell (hR r hr) (hR s hs) hL (hd r s hr hs)]
    push_cast
    rw [mul_sum]
    simp only [C, a, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_natCast]
    have h : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp [h]
    simp only [mul_sum, sum_mul]
    apply sum_congr rfl
    intro v _
    field_simp [h]
  have he :
      (∑ r ∈ R, ∑ s ∈ R, z r * star (z s) * (gram ell r s : ℂ)) =
        (C : ℂ) * ∑ v ∈ range L, ((‖∑ r ∈ R, a r v‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = ∑ r ∈ R, ∑ s ∈ R,
          (C : ℂ) * ∑ v ∈ range L, a r v * star (a s v) :=
        sum_congr rfl (fun r hr => sum_congr rfl (fun s hs => hterm r s hr hs))
      _ = (C : ℂ) * ∑ r ∈ R, ∑ s ∈ R, ∑ v ∈ range L,
          a r v * star (a s v) := by
        simp only [mul_sum]
      _ = (C : ℂ) * ∑ v ∈ range L, ∑ r ∈ R, ∑ s ∈ R,
          a r v * star (a s v) := by
        congr 1
        calc
          _ = ∑ r ∈ R, ∑ v ∈ range L, ∑ s ∈ R,
              a r v * star (a s v) :=
            sum_congr rfl (fun r _ => sum_comm)
          _ = _ := sum_comm
      _ = _ := by
        congr 1
        apply sum_congr rfl
        intro v _
        rw [←sum_mul_sum, ←star_sum, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
  have hpoint (v : ℕ) :
      ‖∑ r ∈ R, a r v‖ ^ 2 ≤
        (R.card : ℝ) * ∑ r ∈ R, ‖z r‖ ^ 2 / ((ell * r).totient : ℝ) ^ 2 := by
    calc
      _ ≤ (∑ r ∈ R, ‖a r v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le R (fun r => a r v)) 2
      _ ≤ (R.card : ℝ) * ∑ r ∈ R, ‖a r v‖ ^ 2 := by
        simpa [mul_comm] using
          Finset.sum_mul_sq_le_sq_mul_sq R (fun r => ‖a r v‖) (fun _ => (1 : ℝ))
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro r _
        dsimp only [a]
        rw [norm_mul, mul_pow]
        have hh := pow_le_pow_left₀ (norm_nonneg _)
          (varianceDiagonal_gramFeature_norm_le ell r v) 2
        have h := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖z r‖)
        simpa only [div_pow, one_pow, mul_one_div] using h
  rw [he, ←Complex.ofReal_sum, ←Complex.ofReal_mul, Complex.ofReal_re]
  calc
    _ ≤ C * ∑ _v ∈ range L,
        (R.card : ℝ) * ∑ r ∈ R, ‖z r‖ ^ 2 / ((ell * r).totient : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun v _ => hpoint v)) hC
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      dsimp only [C]
      have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp [hLR] <;> ring

/-- The actual finite M001 variance is bounded by its own centered diagonal.
All original q,d,r carriers and complex eta coefficients are retained.
The nonnegative outer weight psi is the only sign hypothesis. -/
theorem varianceBlock_re_le_centeredEnergy
    (S Q D R : Finset ℕ) (alpha : ℕ → ℂ) (eta : ℕ → ℕ → ℂ)
    (psi : ℕ → ℝ) (hQ : ∀ q ∈ Q, 0 < q) (hD : ∀ d ∈ D, 0 < d)
    (hR : ∀ r ∈ R, 0 < r) (hpsi : ∀ q ∈ Q, 0 ≤ psi q) :
    (varianceBlock S Q D R alpha eta psi).re ≤
      ∑ q ∈ Q, ∑ d ∈ D,
        psi q * ((q * d).totient : ℝ) * (R.card : ℝ) *
          ∑ r ∈ R, ‖eta d r‖ ^ 2 * centeredEnergy S alpha (q * d) r /
            ((q * d * r).totient : ℝ) ^ 2 := by
  unfold varianceBlock
  rw [Complex.re_sum]
  apply sum_le_sum
  intro q hq
  rw [Complex.re_sum]
  apply sum_le_sum
  intro d hd
  let ell := q * d
  let z := fun (b r : ℕ) => eta d r * centeredMass S alpha ell r b
  have he :
      (∑ r ∈ R, ∑ s ∈ R,
        (psi q : ℂ) * eta d r * star (eta d s) * (gram ell r s : ℂ) *
          (∑ b ∈ unitClasses ell,
            centeredMass S alpha ell r b * star (centeredMass S alpha ell s b))) =
        (psi q : ℂ) * ∑ b ∈ unitClasses ell, ∑ r ∈ R, ∑ s ∈ R,
          z b r * star (z b s) * (gram ell r s : ℂ) := by
    calc
      _ = ∑ r ∈ R, ∑ s ∈ R, ∑ b ∈ unitClasses ell,
          (psi q : ℂ) * (z b r * star (z b s) * (gram ell r s : ℂ)) := by
        apply sum_congr rfl
        intro r _
        apply sum_congr rfl
        intro s _
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        dsimp only [z]
        rw [star_mul]
        ring
      _ = ∑ b ∈ unitClasses ell, ∑ r ∈ R, ∑ s ∈ R,
          (psi q : ℂ) * (z b r * star (z b s) * (gram ell r s : ℂ)) := by
        calc
          _ = ∑ r ∈ R, ∑ b ∈ unitClasses ell, ∑ s ∈ R,
              (psi q : ℂ) * (z b r * star (z b s) * (gram ell r s : ℂ)) :=
            sum_congr rfl (fun r _ => sum_comm)
          _ = _ := sum_comm
      _ = _ := by simp only [mul_sum]
  have hdiag :
      (∑ b ∈ unitClasses ell, ∑ r ∈ R, ∑ s ∈ R,
        z b r * star (z b s) * (gram ell r s : ℂ)).re ≤
        (ell.totient : ℝ) * (R.card : ℝ) *
          ∑ r ∈ R, ‖eta d r‖ ^ 2 * centeredEnergy S alpha ell r /
            ((ell * r).totient : ℝ) ^ 2 := by
    rw [Complex.re_sum]
    calc
      _ ≤ ∑ b ∈ unitClasses ell, (ell.totient : ℝ) * (R.card : ℝ) *
          ∑ r ∈ R, ‖z b r‖ ^ 2 / ((ell * r).totient : ℝ) ^ 2 :=
        sum_le_sum (fun b _ => varianceDiagonal_gram_quadratic_le ell R
          (Nat.mul_pos (hQ q hq) (hD d hd)) hR (z b))
      _ = (ell.totient : ℝ) * (R.card : ℝ) *
          ∑ b ∈ unitClasses ell, ∑ r ∈ R,
            ‖z b r‖ ^ 2 / ((ell * r).totient : ℝ) ^ 2 := by
        rw [mul_sum]
      _ = _ := by
        congr 1
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        unfold centeredEnergy
        rw [mul_sum, sum_div]
        apply sum_congr rfl
        intro b _
        dsimp only [z]
        rw [norm_mul, mul_pow]
  change (∑ r ∈ R, ∑ s ∈ R,
      (psi q : ℂ) * eta d r * star (eta d s) * (gram ell r s : ℂ) *
        (∑ b ∈ unitClasses ell,
          centeredMass S alpha ell r b * star (centeredMass S alpha ell s b))).re ≤
    psi q * (ell.totient : ℝ) * (R.card : ℝ) *
      ∑ r ∈ R, ‖eta d r‖ ^ 2 * centeredEnergy S alpha ell r /
        ((ell * r).totient : ℝ) ^ 2
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ ≤ psi q * ((ell.totient : ℝ) * (R.card : ℝ) *
        ∑ r ∈ R, ‖eta d r‖ ^ 2 * centeredEnergy S alpha ell r /
          ((ell * r).totient : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hdiag (hpsi q hq)
    _ = _ := by ring

end
end ImbalancedChen.Part3.M001
