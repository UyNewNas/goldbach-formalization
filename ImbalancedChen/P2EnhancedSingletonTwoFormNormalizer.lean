import ImbalancedChen.P2EnhancedSingletonTwoFormSelberg

/-!
The finite Selberg normalizer retains half its Euler mass at a level
fixed by the first logarithmic moment. The consequence below applies
this to the original simultaneous quotient conditions.
-/

namespace ImbalancedChen

noncomputable section

open Finset MathlibNt.SieveTheory.LinearSieve
open scoped Classical

private theorem powerset_weighted_log_sum (P : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) :
    (∑ s ∈ P.powerset, (∏ p ∈ s, g p) * ∑ p ∈ s, Real.log (p : ℝ)) =
      (∏ p ∈ P, (1 + g p)) * ∑ p ∈ P, g p / (1 + g p) * Real.log (p : ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hgP : ∀ a ∈ P, 0 ≤ g a := fun a ha => hg a (mem_insert_of_mem ha)
    have hpos : 0 < 1 + g p := by linarith [hg p (mem_insert_self p P)]
    have hinsert :
        (∑ s ∈ P.powerset, (∏ a ∈ insert p s, g a) * ∑ a ∈ insert p s, Real.log (a : ℝ)) =
          g p * (Real.log (p : ℝ) * (∏ a ∈ P, (1 + g a)) +
            ∑ s ∈ P.powerset, (∏ a ∈ s, g a) * ∑ a ∈ s, Real.log (a : ℝ)) := by
      rw [prod_one_add, mul_sum, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro s hs
      have hn : p ∉ s := fun h => hp (mem_powerset.mp hs h)
      rw [prod_insert hn, sum_insert hn]
      ring
    rw [sum_powerset_insert hp, hinsert, prod_insert hp, sum_insert hp, ih hgP]
    field_simp [hpos.ne']
    ring

/-- The true Selberg normalizer retains at least half the complete
Euler mass when the sum of local log moments fits twice into log L. -/
theorem finiteSelbergNormalizer_ge_half_euler_of_logMoment (s : BoundingSieve) {L : ℕ} (hL : 1 < L)
    (hmoment : 2 * (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log (p : ℝ)) ≤
      Real.log (L : ℝ)) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) / 2 ≤ finiteSelbergNormalizer s L := by
  let P := s.prodPrimes.primeFactors
  let g := fun p => s.nu p / (1 - s.nu p)
  let G := ∏ p ∈ P, (1 - s.nu p)⁻¹
  have hdens (p : ℕ) (hp : p ∈ P) : 0 < s.nu p ∧ s.nu p < 1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact ⟨s.nu_pos_of_prime p hprime hdvd, s.nu_lt_one_of_prime p hprime hdvd⟩
  have hg (p : ℕ) (hp : p ∈ P) : 0 ≤ g p := div_nonneg (hdens p hp).1.le (sub_pos.mpr (hdens p hp).2).le
  have hfactor (p : ℕ) (hp : p ∈ P) : 1 + g p = (1 - s.nu p)⁻¹ := by
    dsimp only [g]
    field_simp [(sub_pos.mpr (hdens p hp).2).ne']
    ring
  have hratio (p : ℕ) (hp : p ∈ P) : g p / (1 + g p) = s.nu p := by
    rw [hfactor p hp]
    dsimp only [g]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (sub_pos.mpr (hdens p hp).2).ne']
  have hweights (S : Finset ℕ) (hS : S ⊆ P) : s.selbergTerms (S.prod id) = ∏ p ∈ S, g p := by
    have hp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
    have hpf : (S.prod id).primeFactors = S := Nat.primeFactors_prod hp
    have hdvd : S.prod id ∣ s.prodPrimes := by
      rw [← Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree]
      exact prod_dvd_prod_of_subset _ _ _ hS
    have hnu := s.prod_primeFactors_nu hdvd
    rw [BoundingSieve.selbergTerms_apply, ← hnu, hpf, ← prod_mul_distrib]
    simp only [g, div_eq_mul_inv]
  have hlog (S : Finset ℕ) (hS : S ⊆ P) :
      Real.log (S.prod id : ℕ) = ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [Nat.cast_prod]
    exact Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero)
  have hfull : (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d) = G := by
    rw [Internal.sum_divisors_eq_sum_primeFactors_powerset s.prodPrimes_squarefree]
    calc
      _ = ∑ S ∈ P.powerset, ∏ p ∈ S, g p :=
        sum_congr rfl fun S hS => hweights S (mem_powerset.mp hS)
      _ = ∏ p ∈ P, (1 + g p) := (prod_one_add P).symm
      _ = _ := prod_congr rfl hfactor
  have hweighted :
      (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log (d : ℝ)) =
        G * ∑ p ∈ P, s.nu p * Real.log (p : ℝ) := by
    rw [Internal.sum_divisors_eq_sum_primeFactors_powerset s.prodPrimes_squarefree]
    calc
      _ = ∑ S ∈ P.powerset, (∏ p ∈ S, g p) * ∑ p ∈ S, Real.log (p : ℝ) := by
        exact sum_congr rfl fun S hS => by rw [hweights S (mem_powerset.mp hS), hlog S (mem_powerset.mp hS)]
      _ = _ := by
        rw [powerset_weighted_log_sum P g hg]
        congr 1
        · exact prod_congr rfl hfactor
        · exact sum_congr rfl fun p hp => by rw [hratio p hp]
  have hG : 0 ≤ G := prod_nonneg (fun p hp => inv_nonneg.mpr (sub_pos.mpr (hdens p hp).2).le)
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
  let T := s.prodPrimes.divisors.filter (fun d => ¬d ≤ L)
  have hsplit : finiteSelbergNormalizer s L + ∑ d ∈ T, s.selbergTerms d = G := by
    rw [← hfull]
    exact sum_filter_add_sum_filter_not _ _ _
  have htail : (∑ d ∈ T, s.selbergTerms d) * Real.log (L : ℝ) ≤
      G * ∑ p ∈ P, s.nu p * Real.log (p : ℝ) := by
    rw [sum_mul, ← hweighted]
    calc
      _ ≤ ∑ d ∈ T, s.selbergTerms d * Real.log (d : ℝ) :=
        sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast (show 0 < L by omega))
            (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hd).2))))
          (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro d hd _
        exact mul_nonneg (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
          (Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hd))
  have htail' :
      (∑ d ∈ T, s.selbergTerms d) * Real.log (L : ℝ) ≤ (G / 2) * Real.log (L : ℝ) :=
    htail.trans (by nlinarith only [mul_le_mul_of_nonneg_left hmoment hG])
  have htail'' := (mul_le_mul_iff_left₀ hlogL).mp htail'
  change G / 2 ≤ _
  linarith

open P2EnhancedSingletonSignedAP in
/-- The positive F084 count has the complete Euler-product upper bound
whenever the finite level pays the displayed local log moment. The
arithmetic limits on the two products can now be handled separately. -/
theorem P2EnhancedSingletonSignedAP.singletonSiftedPrimeCount_le_jointEuler
    (N M z : ℕ) (P : Finset ℕ) (hm : 0 < M) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) (hcop : ∀ p ∈ P, p.Coprime M)
    {L : ℕ} (hL : 1 < L)
    (hmoment : 2 * (∑ p ∈ singletonJointPrimes M z,
      (singletonJointSieve N M z P hEven hP).nu p * Real.log (p : ℝ)) ≤ Real.log (L : ℝ)) :
    singletonSiftedPrimeCount N M P ≤
      2 * ((N / M + 1 : ℕ) : ℝ) *
        ((∏ p ∈ singletonJointPrimes M z, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ (singletonJointPrimes M z).filter (· ∈ P), (1 - 1 / ((p : ℝ) - 1)))) +
        (L : ℝ) ^ 8 + z := by
  let s := singletonJointSieve N M z P hEven hP
  let S := singletonJointPrimes M z
  let V := ∏ p ∈ S, (1 - s.nu p)
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (mem_filter.mp hp).2.1
  have hS : s.prodPrimes.primeFactors = S := Nat.primeFactors_prod hprime
  have hpos : 0 < V := prod_pos fun p hp =>
    sub_pos.mpr (s.nu_lt_one_of_prime p (hprime p hp) (Nat.dvd_of_mem_primeFactors (hS.symm ▸ hp)))
  have hG := finiteSelbergNormalizer_ge_half_euler_of_logMoment s hL
    (by rwa [hS])
  rw [hS, prod_inv_distrib] at hG
  have hinv : ((N / M + 1 : ℕ) : ℝ) / finiteSelbergNormalizer s L ≤
      2 * ((N / M + 1 : ℕ) : ℝ) * V := by
    calc
      _ ≤ ((N / M + 1 : ℕ) : ℝ) / (V⁻¹ / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (div_pos (inv_pos.mpr hpos) (by norm_num)) hG
      _ = _ := by rw [div_div_eq_mul_div, div_inv_eq_mul]; ring
  have hu := singletonSiftedPrimeCount_le_jointSelberg N M z P hm hEven hP hcop hL.le
  have hV := singletonJointSieve_euler_eq N M z P hEven hP
  change V = _ at hV
  rw [hV] at hinv
  exact hu.trans (add_le_add (add_le_add hinv le_rfl) le_rfl)

end
end ImbalancedChen
