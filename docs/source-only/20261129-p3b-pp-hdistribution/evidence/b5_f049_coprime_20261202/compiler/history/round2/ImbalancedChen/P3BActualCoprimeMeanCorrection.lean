import ImbalancedChen.P3BActualAttachedCoarseCap
import ImbalancedChen.TotientReciprocalBudget
import Mathlib.Tactic

/-!
# F044: the original prime-slot coprime correction for the actual compact coefficient

SOURCE_ONLY / NOT COMPILED. Candidate written against B head
a87d67baf3f2c95b548695870e027da820a7a02f and pinned Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.

Manuscript: argument.tex, eq:current-coprime-correction, frozen blob
90234d94460f1d7d59982635d7bf54c9b19250da, lines 360--407.

The final declaration uses the existing actual compact policy, its literal
attached Q and rho, and arbitrary nonnegative labelled original-prime W
whose nonzero support has the prescribed lower prime cutoff. No coprime
error, distribution estimate, density estimate, or prime-divisor budget
is assumed by that declaration. The active support cap is discharged by
the already proved actual compact support supplier.

No product=N or product>N tuples are removed. The proof keeps the complete
labelled carrier and only bounds the coprimality mask in the mean. It does
not rewrite the moving congruence kernel or discard its diagonal.

The finite estimate is the substantive O(X_W N^(-a_*) log N) part of F044.
The o(H_N) consequence still requires the manuscript mass hypothesis and
the existing singular-normalization transport; it is not claimed here.
-/

namespace ImbalancedChen.P3BActualCoprimeMeanCorrection

noncomputable section
open scoped BigOperators
open Part3 P3BActualAttachedCoarseCap

private theorem reciprocal_totient_prime_multiple_le
    {p q : ℕ} (hp : Nat.Prime p) (hq : 0 < q) (hpq : p ∣ q) :
    1 / (Nat.totient q : ℝ) ≤
      (1 / ((p : ℝ) - 1)) * (1 / (Nat.totient (q / p) : ℝ)) := by
  have hquot : 0 < q / p := Nat.div_pos (Nat.le_of_dvd hq hpq) hp.pos
  have hmul : p * (q / p) = q := Nat.mul_div_cancel' hpq
  have hnat : (p - 1) * Nat.totient (q / p) ≤ Nat.totient q := by
    calc
      _ ≤ Nat.totient (p * (q / p)) := by
        by_cases hdiv : p ∣ q / p
        · rw [Nat.totient_mul_of_prime_of_dvd hp hdiv]
          exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
        · rw [Nat.totient_mul_of_prime_of_not_dvd hp hdiv]
      _ = _ := congrArg Nat.totient hmul
  have hpone : 1 ≤ p := by have := hp.two_le; omega
  have hcast : ((p : ℝ) - 1) * (Nat.totient (q / p) : ℝ) ≤
      (Nat.totient q : ℝ) := by
    have hc : ((p - 1 : ℕ) : ℝ) * (Nat.totient (q / p) : ℝ) ≤
        (Nat.totient q : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_sub hpone, Nat.cast_one] using hc
  have hpR : 0 < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hphi : (0 : ℝ) < Nat.totient (q / p) := by
    exact_mod_cast Nat.totient_pos.mpr hquot
  calc
    _ ≤ 1 / (((p : ℝ) - 1) * (Nat.totient (q / p) : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hpR hphi) hcast
    _ = _ := by simp only [one_div, mul_inv_rev]; ring

/-- The precise prime-divisor reciprocal-totient step used in the manuscript.
The proof even permits nonsquarefree positive moduli; the final actual
application nevertheless retains the original squarefree coefficient. -/
theorem prime_divisor_signed_totient_sum_le
    (Q : Finset ℕ) (rho : ℕ → ℝ) (D : ℕ)
    (hQ : ∀ q ∈ Q, 0 < q ∧ q ≤ D)
    (hrho : ∀ q ∈ Q, |rho q| ≤ 1)
    {p : ℕ} (hp : Nat.Prime p) :
    (∑ q ∈ Q with p ∣ q, |rho q| / (Nat.totient q : ℝ)) ≤
      4 * (1 + Real.log (max 1 (D : ℝ))) / ((p : ℝ) - 1) := by
  classical
  let S := Q.filter (fun q => p ∣ q)
  have himage :
      (∑ n ∈ S.image (fun q => q / p), 1 / (Nat.totient n : ℝ)) =
      ∑ q ∈ S, 1 / (Nat.totient (q / p) : ℝ) := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    have hpa := (Finset.mem_filter.mp ha).2
    have hpb := (Finset.mem_filter.mp hb).2
    calc
      a = p * (a / p) := (Nat.mul_div_cancel' hpa).symm
      _ = p * (b / p) := congrArg (fun n : ℕ => p * n) hab
      _ = b := Nat.mul_div_cancel' hpb
  have hsub : S.image (fun q => q / p) ⊆ Finset.Icc 1 D := by
    intro n hn
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hqQ, hpq⟩ := Finset.mem_filter.mp hqS
    obtain ⟨hqpos, hqD⟩ := hQ q hqQ
    exact Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hqpos hpq) hp.pos,
        (Nat.div_le_self q p).trans hqD⟩
  have hpR : 0 < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  calc
    _ = ∑ q ∈ S, |rho q| / (Nat.totient q : ℝ) := rfl
    _ ≤ ∑ q ∈ S, 1 / (Nat.totient q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact div_le_div_of_nonneg_right (hrho q (Finset.mem_filter.mp hq).1)
        (Nat.cast_nonneg _)
    _ ≤ ∑ q ∈ S,
        (1 / ((p : ℝ) - 1)) * (1 / (Nat.totient (q / p) : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact reciprocal_totient_prime_multiple_le hp
        (hQ q (Finset.mem_filter.mp hq).1).1 (Finset.mem_filter.mp hq).2
    _ = (1 / ((p : ℝ) - 1)) *
        ∑ n ∈ S.image (fun q => q / p), 1 / (Nat.totient n : ℝ) := by
      rw [himage, Finset.mul_sum]
    _ ≤ (1 / ((p : ℝ) - 1)) *
        (4 * (1 + Real.log (max 1 (D : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (sum_reciprocal_totient_subset_le_log _ D hsub) (by positivity)
    _ = _ := by ring

private theorem noncoprime_prime_slots_bound
    {k P : ℕ} (t : Fin k → Fin (P + 1))
    (ht : t ∈ labelledPrimeTuples k P) (q : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (if Nat.Coprime (labelledProduct t) q then 0 else c) ≤
      ∑ i : Fin k, if (t i).val ∣ q then c else 0 := by
  classical
  by_cases hcop : Nat.Coprime (labelledProduct t) q
  · rw [if_pos hcop]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  · rw [if_neg hcop]
    have hex : ∃ i : Fin k, (t i).val ∣ q := by
      by_contra hn
      push Not at hn
      apply hcop
      unfold labelledProduct
      apply Nat.coprime_prod_left_iff.mpr
      intro i _
      exact ((Finset.mem_filter.mp ht).2 i).coprime_iff_not_dvd.mpr (hn i)
    obtain ⟨i, hi⟩ := hex
    have h := Finset.single_le_sum
      (s := Finset.univ) (f := fun i : Fin k => if (t i).val ∣ q then c else 0)
      (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
    simpa only [if_pos hi] using h

private theorem labelled_coprime_correction_le_prime_budget
    (k P : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ) (D : ℕ) (R : ℝ)
    (hQ : ∀ q ∈ Q, 0 < q ∧ q ≤ D)
    (hrho : ∀ q ∈ Q, |rho q| ≤ 1) (hR : 1 < R)
    (W : (Fin k → Fin (P + 1)) → ℝ)
    (hW : ∀ t ∈ labelledPrimeTuples k P, 0 ≤ W t)
    (hrough : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 →
      ∀ i : Fin k, R ≤ ((t i).val : ℝ)) :
    |∑ q ∈ Q, rho q *
      (((∑ t ∈ labelledPrimeTuples k P,
          if Nat.Coprime (labelledProduct t) q then W t else 0) -
        (∑ t ∈ labelledPrimeTuples k P, W t)) / (Nat.totient q : ℝ))| ≤
      (∑ t ∈ labelledPrimeTuples k P, W t) *
        ((k : ℝ) * (4 * (1 + Real.log (max 1 (D : ℝ))) / (R - 1))) := by
  classical
  let T := labelledPrimeTuples k P
  have hmissing (q : ℕ) :
      (∑ t ∈ T, if Nat.Coprime (labelledProduct t) q then W t else 0) -
        (∑ t ∈ T, W t) =
      -(∑ t ∈ T, if Nat.Coprime (labelledProduct t) q then 0 else W t) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    split_ifs <;> ring
  have hmissingNonneg (q : ℕ) :
      0 ≤ ∑ t ∈ T, if Nat.Coprime (labelledProduct t) q then 0 else W t := by
    apply Finset.sum_nonneg
    intro t ht
    split_ifs
    · exact le_rfl
    · exact hW t ht
  have hA : 0 ≤ 4 * (1 + Real.log (max 1 (D : ℝ))) := by
    have hlog := Real.log_nonneg (le_max_left (1 : ℝ) (D : ℝ))
    positivity
  have hrow (t : Fin k → Fin (P + 1)) (ht : t ∈ T) :
      W t * (∑ q ∈ Q, if Nat.Coprime (labelledProduct t) q
        then 0 else |rho q| / (Nat.totient q : ℝ)) ≤
      W t * ((k : ℝ) * (4 * (1 + Real.log (max 1 (D : ℝ))) / (R - 1))) := by
    by_cases hzero : W t = 0
    · simp only [hzero, zero_mul, le_refl]
    apply mul_le_mul_of_nonneg_left _ (hW t ht)
    calc
      _ ≤ ∑ q ∈ Q, ∑ i : Fin k,
          if (t i).val ∣ q then |rho q| / (Nat.totient q : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro q hq
        exact noncoprime_prime_slots_bound t ht q _ (by positivity)
      _ = ∑ i : Fin k,
          ∑ q ∈ Q with (t i).val ∣ q, |rho q| / (Nat.totient q : ℝ) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ ≤ ∑ _i : Fin k, 4 * (1 + Real.log (max 1 (D : ℝ))) / (R - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hp : Nat.Prime (t i).val := (Finset.mem_filter.mp ht).2 i
        exact (prime_divisor_signed_totient_sum_le Q rho D hQ hrho hp).trans
          (div_le_div_of_nonneg_left hA (sub_pos.mpr hR)
            (sub_le_sub_right (hrough t ht hzero i) 1))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ ∑ q ∈ Q, |rho q *
        (((∑ t ∈ T, if Nat.Coprime (labelledProduct t) q then W t else 0) -
          (∑ t ∈ T, W t)) / (Nat.totient q : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q ∈ Q, (|rho q| / (Nat.totient q : ℝ)) *
        (∑ t ∈ T, if Nat.Coprime (labelledProduct t) q then 0 else W t) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [abs_mul, abs_div, hmissing q, abs_neg,
        abs_of_nonneg (hmissingNonneg q),
        abs_of_nonneg (show 0 ≤ (Nat.totient q : ℝ) from Nat.cast_nonneg _)]
      ring
    _ = ∑ t ∈ T, W t *
        (∑ q ∈ Q, if Nat.Coprime (labelledProduct t) q
          then 0 else |rho q| / (Nat.totient q : ℝ)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro q hq
      split_ifs <;> ring
    _ ≤ ∑ t ∈ T, W t *
        ((k : ℝ) * (4 * (1 + Real.log (max 1 (D : ℝ))) / (R - 1))) :=
      Finset.sum_le_sum hrow
    _ = _ := by rw [Finset.sum_mul]

/-- F044's nonzero correction estimate for the current actual compact
coefficient, with an explicit constant and the exact original prime mass.

`P` is only the labelled-prime enumeration cap. The full product need not
be below N, be different from N, or be squarefree. Multiplicities and all
original prime slots survive. The only W assumptions are the manuscript's
nonnegativity and prime lower cutoff; no smoothness premise is needed for
this arithmetic step.

The coefficient is the same attachedUpperCoefficient used by the current
density and retained-mode upper terminal, not a freely supplied rho.
-/
theorem actual_compact_prime_product_coprime_correction_le
    {e h epsilon aStar : ℝ} {m N k P : ℕ} (cap : ℕ → ℕ)
    (hN : 2 ≤ N) (he₀ : 0 ≤ e) (he : e ≤ 1 / 384) (hepsilon : epsilon ≤ e)
    (hpower : 2 ≤ (N : ℝ) ^ aStar)
    (W : (Fin k → Fin (P + 1)) → ℝ)
    (hW : ∀ t ∈ labelledPrimeTuples k P, 0 ≤ W t)
    (hrough : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 →
      ∀ i : Fin k, (N : ℝ) ^ aStar ≤ ((t i).val : ℝ)) :
    let retain := fun M => actualExtendedThirdCompactUpperPolicy e h m M false
    let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap N
    let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
    |∑ q ∈ Q, rho q *
      (((∑ t ∈ labelledPrimeTuples k P,
          if Nat.Coprime (labelledProduct t) q then W t else 0) -
        (∑ t ∈ labelledPrimeTuples k P, W t)) / (Nat.totient q : ℝ))| ≤
      8 * (k : ℝ) * (∑ t ∈ labelledPrimeTuples k P, W t) *
        (N : ℝ) ^ (-aStar) * (1 + Real.log (N : ℝ)) := by
  classical
  intro retain Q rho
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hactive : ∀ q ∈ activeModuli e h epsilon m N cap, 0 < q ∧ q ≤ N := by
    intro q hq
    obtain ⟨hqpos, _, _, _, hqcap⟩ :=
      activeModuli_geometry e h epsilon m N cap hN he₀ he hepsilon hq
    have hpow : (N : ℝ) ^ thirdPrefixTheta ≤ (N : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNreal
        (by norm_num [thirdPrefixTheta] : thirdPrefixTheta ≤ (1 : ℝ))
    exact ⟨hqpos, by exact_mod_cast hqcap.trans hpow⟩
  have hrho : ∀ q ∈ activeModuli e h epsilon m N cap, |rho q| ≤ 1 := by
    intro q hq
    dsimp only [rho, attachedUpperCoefficient]
    exact actualSmallRoughRho_abs_le_one _ _ _ _ _ _ _
  have hsum :
      (∑ q ∈ Q, rho q *
        (((∑ t ∈ labelledPrimeTuples k P,
            if Nat.Coprime (labelledProduct t) q then W t else 0) -
          (∑ t ∈ labelledPrimeTuples k P, W t)) / (Nat.totient q : ℝ))) =
      ∑ q ∈ activeModuli e h epsilon m N cap, rho q *
        (((∑ t ∈ labelledPrimeTuples k P,
            if Nat.Coprime (labelledProduct t) q then W t else 0) -
          (∑ t ∈ labelledPrimeTuples k P, W t)) / (Nat.totient q : ℝ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hz : rho q = 0 := by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨hq, hn⟩)
    simp only [hz, zero_mul]
  rw [hsum]
  have hR : 1 < (N : ℝ) ^ aStar := by linarith
  have hfinite := labelled_coprime_correction_le_prime_budget k P
    (activeModuli e h epsilon m N cap) rho N ((N : ℝ) ^ aStar)
    hactive hrho hR W hW hrough
  rw [max_eq_right hNreal] at hfinite
  have hmass : 0 ≤ ∑ t ∈ labelledPrimeTuples k P, W t :=
    Finset.sum_nonneg hW
  have hlog : 0 ≤ 1 + Real.log (N : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg hNreal)
  have hfrac :
      4 * (1 + Real.log (N : ℝ)) / ((N : ℝ) ^ aStar - 1) ≤
      8 * (1 + Real.log (N : ℝ)) / ((N : ℝ) ^ aStar) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hR) (by linarith : 0 < (N : ℝ) ^ aStar)).mpr
    have := mul_nonneg hlog (sub_nonneg.mpr hpower)
    nlinarith
  calc
    _ ≤ (∑ t ∈ labelledPrimeTuples k P, W t) *
        ((k : ℝ) * (4 * (1 + Real.log (N : ℝ)) / ((N : ℝ) ^ aStar - 1))) := hfinite
    _ ≤ (∑ t ∈ labelledPrimeTuples k P, W t) *
        ((k : ℝ) * (8 * (1 + Real.log (N : ℝ)) / ((N : ℝ) ^ aStar))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg k)) hmass
    _ = _ := by
      rw [Real.rpow_neg (Nat.cast_nonneg N)]
      simp only [div_eq_mul_inv]
      ring

end
end ImbalancedChen.P3BActualCoprimeMeanCorrection
