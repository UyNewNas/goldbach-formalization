import ImbalancedChen.P3BM001VarianceDiagonal
import Mathlib.Data.Finset.NatDivisors

/-!
# Finite divisor payment for the literal M001 principal variance

The accepted reciprocal-totient diagonal is paid on the original finite
q,d,r carriers.  The q,d fibre injects into the divisors of its actual
product ell.  This contributes one divisor factor after the pointwise
totient and complex-coefficient bounds contribute four.

The only public conclusion retains the original complex eta and the literal
centeredEnergy.  It assumes finite carrier geometry and coefficient bounds,
with no analytic, character, or distribution hypothesis.  In particular the
factor 2 is the explicit carrier-cardinality bound card R <= 2 T.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private abbrev varianceDivisorTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)

private theorem varianceDivisor_tau_nonneg (n : ℕ) : 0 ≤ varianceDivisorTau n :=
  Nat.cast_nonneg _

private theorem varianceDivisor_tau_mul (m n : ℕ) :
    varianceDivisorTau (m * n) ≤ varianceDivisorTau m * varianceDivisorTau n := by
  have h : (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  exact_mod_cast h

private theorem varianceDivisor_tau_le_of_dvd {ell d : ℕ}
    (hell : 0 < ell) (hd : d ∣ ell) :
    varianceDivisorTau d ≤ varianceDivisorTau ell := by
  exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hell.ne' hd)

private theorem varianceDivisor_one_div_totient_le {n : ℕ} (hn : 0 < n) :
    1 / (n.totient : ℝ) ≤ varianceDivisorTau n / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hphi : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr hn
  have h : (n : ℝ) ≤ (n.totient : ℝ) * varianceDivisorTau n := by
    have h := le_totient_mul_fouvryTau_two n
    rw [fouvryTau_two] at h
    exact_mod_cast h
  exact (div_le_div_iff₀ hphi hnR).mpr
    (by simpa only [one_mul, mul_one, mul_comm] using h)

private theorem varianceDivisor_fibre_card_le
    (Q D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) {ell : ℕ} (hell : 0 < ell) :
    ((Q ×ˢ D).filter (fun p => p.1 * p.2 = ell)).card ≤ ell.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2)
  · intro p hp
    obtain ⟨_, hprod⟩ := mem_filter.mp hp
    exact Nat.mem_divisors.mpr ⟨⟨p.1, by rw [← hprod]; ring⟩, hell.ne'⟩
  · intro p hp q hq heq
    change p.2 = q.2 at heq
    obtain ⟨hp, hpEq⟩ := mem_filter.mp hp
    obtain ⟨_, hqEq⟩ := mem_filter.mp hq
    have hdp : 0 < p.2 := hD p.2 (mem_product.mp hp).2
    have hfirst : p.1 = q.1 := by
      apply Nat.eq_of_mul_eq_mul_right hdp
      calc
        p.1 * p.2 = ell := hpEq
        _ = q.1 * q.2 := hqEq.symm
        _ = q.1 * p.2 := by rw [heq]
    exact Prod.ext hfirst heq

private theorem varianceDivisor_qd_sum_le
    (Q D : Finset ℕ) (H : ℕ)
    (hQ : ∀ q ∈ Q, 0 < q) (hD : ∀ d ∈ D, 0 < d)
    (hH : ∀ q ∈ Q, ∀ d ∈ D, q * d ≤ H)
    (F : ℕ → ℝ) (hF : ∀ ell, 0 ≤ F ell) :
    (∑ q ∈ Q, ∑ d ∈ D, F (q * d)) ≤
      ∑ ell ∈ Icc 1 H, varianceDivisorTau ell * F ell := by
  have hmaps : ∀ p ∈ Q ×ˢ D, p.1 * p.2 ∈ Icc 1 H := by
    intro p hp
    obtain ⟨hq, hd⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (hQ p.1 hq) (hD p.2 hd), hH p.1 hq p.2 hd⟩
  have hf := Finset.sum_fiberwise_of_maps_to (s := Q ×ˢ D) (t := Icc 1 H)
    (g := fun p : ℕ × ℕ => p.1 * p.2) hmaps (fun p => F (p.1 * p.2))
  calc
    _ = ∑ p ∈ Q ×ˢ D, F (p.1 * p.2) := by rw [sum_product]
    _ = ∑ ell ∈ Icc 1 H,
        ∑ p ∈ (Q ×ˢ D).filter (fun p => p.1 * p.2 = ell), F (p.1 * p.2) := hf.symm
    _ ≤ _ := by
      apply sum_le_sum
      intro ell hell
      have hsum :
          (∑ p ∈ (Q ×ˢ D).filter (fun p => p.1 * p.2 = ell), F (p.1 * p.2)) =
            (((Q ×ˢ D).filter (fun p => p.1 * p.2 = ell)).card : ℝ) * F ell := by
        calc
          _ = ∑ _p ∈ (Q ×ˢ D).filter (fun p => p.1 * p.2 = ell), F ell := by
            apply sum_congr rfl
            intro p hp
            rw [(mem_filter.mp hp).2]
          _ = _ := by simp
      rw [hsum]
      apply mul_le_mul_of_nonneg_right _ (hF ell)
      exact_mod_cast varianceDivisor_fibre_card_le Q D hD (mem_Icc.mp hell).1

private theorem varianceDivisor_diagonal_le
    (ell d r N : ℕ) (z : ℂ) (Y T : ℝ)
    (hY : 0 < Y) (hT : 0 < T) (hell : 0 < ell) (hr : 0 < r)
    (hd : d ∣ ell) (hYell : Y ≤ (ell : ℝ)) (hTr : T ≤ (r : ℝ))
    (hN : (N : ℝ) ≤ 2 * T)
    (hz : ‖z‖ ≤ varianceDivisorTau d * varianceDivisorTau r) :
    (ell.totient : ℝ) * (N : ℝ) * ‖z‖ ^ 2 / ((ell * r).totient : ℝ) ^ 2 ≤
      2 / (Y * T) * varianceDivisorTau ell ^ 4 * varianceDivisorTau r ^ 4 := by
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnorm : ‖z‖ ≤ varianceDivisorTau ell * varianceDivisorTau r :=
    hz.trans (mul_le_mul_of_nonneg_right
      (varianceDivisor_tau_le_of_dvd hell hd) (varianceDivisor_tau_nonneg r))
  have hinv : 1 / ((ell * r).totient : ℝ) ≤
      varianceDivisorTau ell * varianceDivisorTau r / ((ell : ℝ) * (r : ℝ)) := by
    refine (varianceDivisor_one_div_totient_le (Nat.mul_pos hell hr)).trans ?_
    rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_right (varianceDivisor_tau_mul ell r) (by positivity)
  have hphi : (ell.totient : ℝ) ≤ ell := by exact_mod_cast Nat.totient_le ell
  have hgeom : (N : ℝ) / ((ell : ℝ) * (r : ℝ) ^ 2) ≤ 2 / (Y * T) := by
    apply (div_le_div_iff₀ (mul_pos hellR (pow_pos hrR 2)) (mul_pos hY hT)).mpr
    have hsq : T ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hT.le hTr 2
    have hm : Y * T ^ 2 ≤ (ell : ℝ) * (r : ℝ) ^ 2 :=
      mul_le_mul hYell hsq (sq_nonneg T) hellR.le
    calc
      (N : ℝ) * (Y * T) ≤ (2 * T) * (Y * T) :=
        mul_le_mul_of_nonneg_right hN (mul_pos hY hT).le
      _ = 2 * (Y * T ^ 2) := by ring
      _ ≤ 2 * ((ell : ℝ) * (r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hm (by norm_num)
  have hb : ((ell.totient : ℝ) * (N : ℝ)) * ‖z‖ ^ 2 *
      (1 / ((ell * r).totient : ℝ)) ^ 2 ≤
        ((ell : ℝ) * (N : ℝ)) * (varianceDivisorTau ell * varianceDivisorTau r) ^ 2 *
          (varianceDivisorTau ell * varianceDivisorTau r /
            ((ell : ℝ) * (r : ℝ))) ^ 2 := by
    apply mul_le_mul
    · apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hphi (Nat.cast_nonneg _)
      · exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      · exact sq_nonneg _
      · positivity
    · exact pow_le_pow_left₀ (by positivity) hinv 2
    · exact sq_nonneg _
    · positivity
  calc
    _ = ((ell.totient : ℝ) * (N : ℝ)) * ‖z‖ ^ 2 *
        (1 / ((ell * r).totient : ℝ)) ^ 2 := by rw [div_pow]; ring
    _ ≤ _ := hb
    _ = ((N : ℝ) / ((ell : ℝ) * (r : ℝ) ^ 2)) *
        varianceDivisorTau ell ^ 4 * varianceDivisorTau r ^ 4 := by
      field_simp [hellR.ne', hrR.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hgeom (pow_nonneg (varianceDivisor_tau_nonneg ell) 4))
      (pow_nonneg (varianceDivisor_tau_nonneg r) 4)

/-- Finite q,d divisor and reciprocal-totient payment for the original M001
variance.  The original complex eta is bounded only in norm.  The fifth
ell-divisor power includes the proved q,d fibre multiplicity. -/
theorem varianceBlock_re_le_divisorWeightedCenteredEnergy
    (S Q D R : Finset ℕ) (alpha : ℕ → ℂ) (eta : ℕ → ℕ → ℂ)
    (psi : ℕ → ℝ) (Y T : ℝ) (H : ℕ)
    (hY : 0 < Y) (hT : 0 < T)
    (hQ : ∀ q ∈ Q, 0 < q) (hD : ∀ d ∈ D, 0 < d)
    (hR : ∀ r ∈ R, T ≤ (r : ℝ)) (hcard : (R.card : ℝ) ≤ 2 * T)
    (hlevel : ∀ q ∈ Q, ∀ d ∈ D, Y ≤ ((q * d : ℕ) : ℝ) ∧ q * d ≤ H)
    (hpsi : ∀ q ∈ Q, 0 ≤ psi q ∧ psi q ≤ 1)
    (heta : ∀ d ∈ D, ∀ r ∈ R,
      ‖eta d r‖ ≤ (d.divisors.card : ℝ) * (r.divisors.card : ℝ)) :
    (varianceBlock S Q D R alpha eta psi).re ≤
      2 / (Y * T) * ∑ r ∈ R, (r.divisors.card : ℝ) ^ 4 *
        ∑ ell ∈ Icc 1 H, (ell.divisors.card : ℝ) ^ 5 * centeredEnergy S alpha ell r := by
  change (varianceBlock S Q D R alpha eta psi).re ≤
    2 / (Y * T) * ∑ r ∈ R, varianceDivisorTau r ^ 4 *
      ∑ ell ∈ Icc 1 H, varianceDivisorTau ell ^ 5 * centeredEnergy S alpha ell r
  have hR0 (r : ℕ) (hr : r ∈ R) : 0 < r := by
    have hrR : (0 : ℝ) < r := hT.trans_le (hR r hr)
    exact_mod_cast hrR
  have hE (ell r : ℕ) : 0 ≤ centeredEnergy S alpha ell r := by
    unfold centeredEnergy
    exact sum_nonneg (fun b _ => sq_nonneg _)
  have hc : 0 ≤ 2 / (Y * T) := by positivity
  have hpoint (q : ℕ) (hq : q ∈ Q) (d : ℕ) (hd : d ∈ D) :
      psi q * ((q * d).totient : ℝ) * (R.card : ℝ) *
          ∑ r ∈ R, ‖eta d r‖ ^ 2 * centeredEnergy S alpha (q * d) r /
            ((q * d * r).totient : ℝ) ^ 2 ≤
        2 / (Y * T) * ∑ r ∈ R,
          varianceDivisorTau (q * d) ^ 4 * varianceDivisorTau r ^ 4 *
            centeredEnergy S alpha (q * d) r := by
    have hG : 0 ≤ ∑ r ∈ R, ‖eta d r‖ ^ 2 * centeredEnergy S alpha (q * d) r /
        ((q * d * r).totient : ℝ) ^ 2 :=
      sum_nonneg (fun r _ => div_nonneg (mul_nonneg (sq_nonneg _) (hE _ _)) (sq_nonneg _))
    calc
      _ ≤ ((q * d).totient : ℝ) * (R.card : ℝ) *
          ∑ r ∈ R, ‖eta d r‖ ^ 2 * centeredEnergy S alpha (q * d) r /
            ((q * d * r).totient : ℝ) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (hpsi q hq).2
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg ((q * d).totient))
            (Nat.cast_nonneg R.card)) hG)
        simpa only [one_mul, mul_assoc] using h
      _ = ∑ r ∈ R,
          (((q * d).totient : ℝ) * (R.card : ℝ) * ‖eta d r‖ ^ 2 /
            ((q * d * r).totient : ℝ) ^ 2) * centeredEnergy S alpha (q * d) r := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r _
        ring
      _ ≤ ∑ r ∈ R,
          (2 / (Y * T) * varianceDivisorTau (q * d) ^ 4 * varianceDivisorTau r ^ 4) *
            centeredEnergy S alpha (q * d) r := by
        apply sum_le_sum
        intro r hr
        apply mul_le_mul_of_nonneg_right _ (hE _ _)
        exact varianceDivisor_diagonal_le (q * d) d r R.card (eta d r) Y T hY hT
          (Nat.mul_pos (hQ q hq) (hD d hd)) (hR0 r hr)
          ⟨q, by ring⟩ (hlevel q hq d hd).1 (hR r hr) hcard (heta d hd r hr)
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r _
        ring
  calc
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, 2 / (Y * T) * ∑ r ∈ R,
        varianceDivisorTau (q * d) ^ 4 * varianceDivisorTau r ^ 4 *
          centeredEnergy S alpha (q * d) r :=
      (varianceBlock_re_le_centeredEnergy S Q D R alpha eta psi hQ hD hR0
        (fun q hq => (hpsi q hq).1)).trans
        (sum_le_sum (fun q hq => sum_le_sum (fun d hd => hpoint q hq d hd)))
    _ = 2 / (Y * T) * ∑ r ∈ R, varianceDivisorTau r ^ 4 *
        ∑ q ∈ Q, ∑ d ∈ D,
          varianceDivisorTau (q * d) ^ 4 * centeredEnergy S alpha (q * d) r := by
      simp only [mul_sum]
      calc
        _ = ∑ q ∈ Q, ∑ r ∈ R, ∑ d ∈ D, 2 / (Y * T) *
            (varianceDivisorTau (q * d) ^ 4 * varianceDivisorTau r ^ 4 *
              centeredEnergy S alpha (q * d) r) :=
          sum_congr rfl (fun q _ => sum_comm)
        _ = ∑ r ∈ R, ∑ q ∈ Q, ∑ d ∈ D, 2 / (Y * T) *
            (varianceDivisorTau (q * d) ^ 4 * varianceDivisorTau r ^ 4 *
              centeredEnergy S alpha (q * d) r) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro r _
          apply sum_congr rfl
          intro q _
          apply sum_congr rfl
          intro d _
          ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (varianceDivisor_tau_nonneg r) 4)
      have h := varianceDivisor_qd_sum_le Q D H hQ hD
        (fun q hq d hd => (hlevel q hq d hd).2)
        (fun ell => varianceDivisorTau ell ^ 4 * centeredEnergy S alpha ell r)
        (fun ell => mul_nonneg (pow_nonneg (varianceDivisor_tau_nonneg ell) 4) (hE ell r))
      refine h.trans_eq ?_
      apply sum_congr rfl
      intro ell _
      ring

end
end ImbalancedChen.Part3.M001
