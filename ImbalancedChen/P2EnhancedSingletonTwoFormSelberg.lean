import ImbalancedChen.P2EnhancedSingletonTwoFormCRT
import ImbalancedChen.ActualSelbergMain

/-!
The finite Selberg upper bound on the two simultaneous conditions from
the positive F084 boundary counts. The total mass, divisor errors and
coefficients all use the same quotient interval and its actual forbidden
residue classes. The remaining logarithmic saving is a normalizer estimate.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset
open scoped Classical

/-- The receiver is sifted at primes below z that do not divide its
linear coefficient. The extra quotient mask is inherited separately. -/
def singletonJointPrimes (M z : ℕ) : Finset ℕ :=
  (range z).filter (fun p => p.Prime ∧ ¬p ∣ M)

private theorem jointPrime {M z p : ℕ} (hp : p ∈ singletonJointPrimes M z) : p.Prime :=
  (mem_filter.mp hp).2.1

private def jointBadProduct (N M : ℕ) (P S : Finset ℕ) (k : ℕ) : ℕ :=
  (S.filter (fun p => singletonForbidden N M P p (k : ZMod p))).prod id

private def jointLocalDensity (P : Finset ℕ) (p : ℕ) : ℝ :=
  (singletonRootCount P p : ℝ) / (p : ℝ)

private def jointDensity (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (jointLocalDensity P)

private theorem jointDensity_prime (P : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    jointDensity P p = jointLocalDensity P p := by
  simp only [jointDensity, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    hp.primeFactors, prod_singleton]

/-- The exact finite Selberg sieve of the original quotient interval.
Weights count the fibres of the actual product of forbidden primes. -/
def singletonJointSieve (N M z : ℕ) (P : Finset ℕ) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) : BoundingSieve :=
  let S := singletonJointPrimes M z
  let X := N / M + 1
  { support := (S.prod id).divisors
    prodPrimes := S.prod id
    prodPrimes_squarefree :=
      MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.primeProduct_squarefree _ (fun _ hp => jointPrime hp)
    weights := fun e => ((range X).filter (fun k => jointBadProduct N M P S k = e)).card
    weights_nonneg := fun _ => Nat.cast_nonneg _
    totalMass := (X : ℝ)
    nu := jointDensity P
    nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
    nu_pos_of_prime := by
      intro p hp _
      rw [jointDensity_prime P hp, jointLocalDensity]
      apply div_pos _ (Nat.cast_pos.mpr hp.pos)
      unfold singletonRootCount
      split_ifs <;> norm_num
    nu_lt_one_of_prime := by
      intro p hp _
      rw [jointDensity_prime P hp, jointLocalDensity, div_lt_one (Nat.cast_pos.mpr hp.pos)]
      by_cases hm : p ∈ P
      · have htwo : 2 ∣ N := even_iff_two_dvd.mp hEven
        have hp' : 2 < p := lt_of_le_of_ne hp.two_le (fun e => hP p hm (e ▸ htwo))
        simpa only [singletonRootCount, if_pos hm, Nat.cast_lt] using hp'
      · simpa only [singletonRootCount, if_neg hm, Nat.cast_lt] using hp.one_lt }

/-- The exact local density of the finite joint sieve. -/
theorem singletonJointSieve_nu_prime (N M z : ℕ) (P : Finset ℕ) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) {p : ℕ} (hp : p.Prime) :
    (singletonJointSieve N M z P hEven hP).nu p =
      (singletonRootCount P p : ℝ) / (p : ℝ) :=
  jointDensity_prime P hp

private theorem jointBadProduct_dvd (N M : ℕ) (P S : Finset ℕ) (k : ℕ) :
    jointBadProduct N M P S k ∣ S.prod id :=
  prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

private theorem jointBadProduct_primeFactors (N M : ℕ) (P S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (k : ℕ) :
    (jointBadProduct N M P S k).primeFactors =
      S.filter (fun p => singletonForbidden N M P p (k : ZMod p)) := by
  unfold jointBadProduct
  exact Nat.primeFactors_prod (fun p hp => hS p (mem_filter.mp hp).1)

private theorem dvd_jointBadProduct_iff {N M k e : ℕ} {P S : Finset ℕ}
    (hSq : Squarefree (S.prod id)) (hS : ∀ p ∈ S, p.Prime) (he : e ∣ S.prod id) :
    e ∣ jointBadProduct N M P S k ↔
      ∀ p ∈ e.primeFactors, singletonForbidden N M P p (k : ZMod p) := by
  have hpf := jointBadProduct_primeFactors N M P S hS k
  have hBad := hSq.squarefree_of_dvd (jointBadProduct_dvd N M P S k)
  constructor
  · intro h p hp
    have h' := Nat.primeFactors_mono h hBad.ne_zero hp
    rw [hpf] at h'
    exact (mem_filter.mp h').2
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree (hSq.squarefree_of_dvd he),
      ← Nat.prod_primeFactors_of_squarefree hBad]
    apply prod_dvd_prod_of_subset
    intro p hp
    have hs := Nat.primeFactors_mono he hSq.ne_zero hp
    have hsf : (S.prod id).primeFactors = S := Nat.primeFactors_prod hS
    rw [hsf] at hs
    rw [hpf]
    exact mem_filter.mpr ⟨hs, h p hp⟩

private theorem jointSieve_multSum_count (N M z : ℕ) (P : Finset ℕ) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) {e : ℕ} (he : e ∣ (singletonJointSieve N M z P hEven hP).prodPrimes) :
    (singletonJointSieve N M z P hEven hP).multSum e =
      (singletonJointDivisorCount N M P (N / M + 1) e : ℝ) := by
  let S := singletonJointPrimes M z
  let f := jointBadProduct N M P S
  let X := N / M + 1
  let J := S.prod id
  let T := (range X).filter (fun k => e ∣ f k)
  have hSq : Squarefree J := (singletonJointSieve N M z P hEven hP).prodPrimes_squarefree
  have hmaps (k : ℕ) (hk : k ∈ T) : f k ∈ J.divisors :=
    Nat.mem_divisors.mpr ⟨jointBadProduct_dvd N M P S k, hSq.ne_zero⟩
  have hcount : T.card = singletonJointDivisorCount N M P X e := by
    unfold singletonJointDivisorCount
    congr 1
    ext k
    simp only [T, mem_filter]
    exact and_congr Iff.rfl (dvd_jointBadProduct_iff hSq (fun _ hp => jointPrime hp) he)
  have hsum := card_eq_sum_card_fiberwise hmaps
  change (∑ d ∈ J.divisors, if e ∣ d then
    (((range X).filter (fun k => f k = d)).card : ℝ) else 0) = _
  rw [← hcount]
  simp only [hsum]
  push_cast
  apply sum_congr rfl
  intro d _
  by_cases hd : e ∣ d
  · have hdf : T.filter (fun k => f k = d) = (range X).filter (fun k => f k = d) := by
      ext k
      simp only [T, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hd⟩, h.2⟩⟩
    rw [if_pos hd, hdf]
  · rw [if_neg hd]
    have hempty : T.filter (fun k => f k = d) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨ht, heq⟩ := mem_filter.mp hk
      exact hd (heq ▸ (mem_filter.mp ht).2)
    rw [hempty, card_empty, Nat.cast_zero]

private theorem jointSieve_remainder_le (N M z : ℕ) (P : Finset ℕ) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) {e : ℕ} (he : e ∈ (singletonJointSieve N M z P hEven hP).prodPrimes.divisors) :
    |(singletonJointSieve N M z P hEven hP).rem e| ≤ (e : ℝ) := by
  let s := singletonJointSieve N M z P hEven hP
  let S := singletonJointPrimes M z
  have hdiv : e ∣ s.prodPrimes := Nat.dvd_of_mem_divisors he
  have hSq := s.squarefree_of_dvd_prodPrimes hdiv
  have hsubset : e.primeFactors ⊆ S := by
    have h := Nat.primeFactors_mono hdiv s.prodPrimes_ne_zero
    change e.primeFactors ⊆ (S.prod id).primeFactors at h
    have hsf : (S.prod id).primeFactors = S := Nat.primeFactors_prod (fun _ hp => jointPrime hp)
    rw [hsf] at h
    exact h
  have hmod (p : ℕ) (hp : p ∈ e.primeFactors) : ¬p ∣ M :=
    (mem_filter.mp (hsubset hp)).2.2
  have hprod : (∏ p ∈ e.primeFactors, singletonRootCount P p) ≤ e := by
    calc
      _ ≤ e.primeFactors.prod id := prod_le_prod' fun p hp => by
        have hprime := Nat.prime_of_mem_primeFactors hp
        unfold singletonRootCount
        split_ifs
        · exact hprime.two_le
        · exact hprime.one_lt.le
      _ = _ := Nat.prod_primeFactors_of_squarefree hSq
  change |s.rem e| ≤ _
  rw [BoundingSieve.rem, jointSieve_multSum_count _ _ _ _ hEven hP hdiv]
  have hnu : s.nu e = ((∏ p ∈ e.primeFactors, singletonRootCount P p : ℕ) : ℝ) / e := by
    change jointDensity P e = _
    rw [jointDensity, ArithmeticFunction.prodPrimeFactors_apply hSq.ne_zero]
    simp only [jointLocalDensity, prod_div_distrib, ← Nat.cast_prod]
    have hpf : (∏ p ∈ e.primeFactors, (p : ℝ)) = e := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.prod_primeFactors_of_squarefree hSq
    rw [hpf]
  rw [hnu]
  change |(singletonJointDivisorCount N M P (N / M + 1) e : ℝ) -
     (_ / (e : ℝ)) * (↑(N / M + 1) : ℝ)| ≤ _
  rw [div_mul_eq_mul_div]
  exact (singletonJointDivisorCount_error N M P (N / M + 1) hSq hmod
    (fun p _ => hP p)).trans (by exact_mod_cast hprod)

private theorem jointSieve_sifted_count (N M z : ℕ) (P : Finset ℕ) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) :
    (singletonJointSieve N M z P hEven hP).siftedSum =
      (((range (N / M + 1)).filter (fun k => ∀ p ∈ singletonJointPrimes M z,
        ¬singletonForbidden N M P p (k : ZMod p))).card : ℝ) := by
  let s := singletonJointSieve N M z P hEven hP
  let S := singletonJointPrimes M z
  let f := jointBadProduct N M P S
  let X := N / M + 1
  let J := S.prod id
  change (∑ d ∈ J.divisors, if J.Coprime d then (((range X).filter (fun k => f k = d)).card : ℝ)
    else 0) = _
  rw [sum_eq_single 1]
  · rw [if_pos (Nat.coprime_one_right J)]
    congr 2
    ext k
    simp only [mem_filter]
    apply and_congr Iff.rfl
    constructor
    · intro h p hp hbad
      have hmem : p ∈ (f k).primeFactors := by
        rw [jointBadProduct_primeFactors _ _ _ _ (fun _ hp => jointPrime hp)]
        exact mem_filter.mpr ⟨hp, hbad⟩
      simp only [h, Nat.primeFactors_one, notMem_empty] at hmem
    · intro hz'
      have hEmpty : S.filter (fun p => singletonForbidden N M P p (k : ZMod p)) = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun p hp => hz' p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
      change (S.filter _).prod id = 1
      rw [hEmpty, prod_empty]
  · intro d hd hne
    rw [if_neg (fun hc => hne (by
      have hd' := hc.of_dvd_left (Nat.dvd_of_mem_divisors hd)
      simpa using hd'))]
  · intro h
    exact (h (Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩)).elim

private theorem jointSieve_count_le (N M z : ℕ) (P : Finset ℕ) (hm : 0 < M)
    (hEven : Even N) (hP : ∀ p ∈ P, ¬p ∣ N) (hcop : ∀ p ∈ P, p.Coprime M) :
    singletonSiftedPrimeCount N M P ≤ (singletonJointSieve N M z P hEven hP).siftedSum + z := by
  rw [singletonSiftedPrimeCount_eq_quotient N M P hm hcop, jointSieve_sifted_count]
  let X := N / M + 1
  let T := (range X).filter (fun k => (N - M * k).Prime ∧ ∀ p ∈ P, ¬p ∣ k)
  let B := (range X).filter (fun k => ∀ p ∈ singletonJointPrimes M z,
    ¬singletonForbidden N M P p (k : ZMod p))
  have hmN (k : ℕ) (hk : k ∈ T) : M * k ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))
  have hlarge : T.filter (fun k => z ≤ N - M * k) ⊆ B := by
    intro k hk
    obtain ⟨ht, hlarge⟩ := mem_filter.mp hk
    obtain ⟨hrange, hprime, hmask⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hrange, ?_⟩
    intro p hp hbad
    have hpz := mem_range.mp (mem_filter.mp hp).1
    rcases (singletonForbidden_natCast_iff N M k p P (hmN k ht)).mp hbad with hd | ⟨hP', hd⟩
    · have he : p = N - M * k := ((Nat.dvd_prime hprime).mp hd).resolve_left (jointPrime hp).ne_one
      omega
    · exact hmask p hP' hd
  have hsmall : (T.filter (fun k => ¬z ≤ N - M * k)).card ≤ z := by
    calc
      _ ≤ (range z).card := by
        apply card_le_card_of_injOn (fun k => N - M * k)
        · intro k hk
          exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hk).2)
        · intro k hk l hl he
          have h1 := hmN k (mem_filter.mp hk).1
          have h2 := hmN l (mem_filter.mp hl).1
          change N - M * k = N - M * l at he
          exact Nat.eq_of_mul_eq_mul_left hm (by omega)
      _ = z := card_range z
  have hsplit := card_filter_add_card_filter_not (s := T) (fun k => z ≤ N - M * k)
  have hcard : T.card ≤ B.card + z := by
    have hL := card_le_card hlarge
    omega
  exact_mod_cast hcard

private theorem lambdaSquared_zero_after_square (s : BoundingSieve) (L e : ℕ) (he : L * L < e) :
    BoundingSieve.lambdaSquared (finiteSelbergWeight s L) e = 0 := by
  unfold BoundingSieve.lambdaSquared
  refine sum_eq_zero (fun a haDiv => sum_eq_zero (fun b hbDiv => ?_))
  by_cases h : e = Nat.lcm a b
  · rw [if_pos h]
    by_cases ha : L < a
    · rw [finiteSelbergWeight_eq_zero_of_level s L a ha, zero_mul]
    · have hb : L < b := by
        by_contra! hb
        have hle : e ≤ L * L := h ▸ (Nat.lcm_le_mul (Nat.pos_of_mem_divisors haDiv) (Nat.pos_of_mem_divisors hbDiv)).trans (Nat.mul_le_mul (by omega) hb)
        omega
      rw [finiteSelbergWeight_eq_zero_of_level s L b hb, mul_zero]
  · rw [if_neg h]

private theorem lambdaSquared_abs_le_divisor_square (s : BoundingSieve) {L : ℕ} (hL : 1 ≤ L) (e : ℕ) :
    |BoundingSieve.lambdaSquared (finiteSelbergWeight s L) e| ≤ (e : ℝ) ^ 2 := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ e.divisors, ∑ b ∈ e.divisors, |if e = Nat.lcm a b then
        finiteSelbergWeight s L a * finiteSelbergWeight s L b else 0| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a ∈ e.divisors, ∑ _b ∈ e.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      split_ifs
      · rw [abs_mul]
        exact mul_le_one₀ (abs_finiteSelbergWeight_le_one s hL a) (abs_nonneg _)
          (abs_finiteSelbergWeight_le_one s hL b)
      · norm_num
    _ = (e.divisors.card : ℝ) ^ 2 := by simp [pow_two, nsmul_eq_mul]
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.card_divisors_le_self e) 2

private theorem jointSieve_errSum_le (N M z : ℕ) (P : Finset ℕ) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) {L : ℕ} (hL : 1 ≤ L) :
    let s := singletonJointSieve N M z P hEven hP
    s.errSum (BoundingSieve.lambdaSquared (finiteSelbergWeight s L)) ≤ (L : ℝ) ^ 8 := by
  dsimp only
  let s := singletonJointSieve N M z P hEven hP
  let w := BoundingSieve.lambdaSquared (finiteSelbergWeight s L)
  let E := s.prodPrimes.divisors
  let T := E.filter (fun e => e ≤ L * L)
  have hsub : T ⊆ Icc 1 (L * L) := fun e he =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have heq : ∑ e ∈ E, |w e| * |s.rem e| = ∑ e ∈ T, |w e| * |s.rem e| := by
    symm
    refine sum_subset (filter_subset _ _) (fun e he hnot => ?_)
    have hgt : L * L < e := lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨he, h⟩))
    rw [show w e = 0 from lambdaSquared_zero_after_square s L e hgt, abs_zero, zero_mul]
  unfold BoundingSieve.errSum
  change (∑ e ∈ E, |w e| * |s.rem e|) ≤ _
  rw [heq]
  calc
    _ ≤ ∑ _e ∈ T, (L : ℝ) ^ 6 := by
      apply sum_le_sum
      intro e he
      have hel : (e : ℝ) ≤ (L : ℝ) ^ 2 := by
        rw [pow_two, ← Nat.cast_mul]
        exact_mod_cast (mem_filter.mp he).2
      calc
        _ ≤ (e : ℝ) ^ 2 * (e : ℝ) :=
          mul_le_mul (lambdaSquared_abs_le_divisor_square s hL e)
            (jointSieve_remainder_le N M z P hEven hP (mem_filter.mp he).1) (abs_nonneg _) (sq_nonneg _)
        _ = (e : ℝ) ^ 3 := by ring
        _ ≤ ((L : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hel 3
        _ = _ := by ring
    _ ≤ ∑ _e ∈ Icc 1 (L * L), (L : ℝ) ^ 6 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_mul]; ring

/-- A finite upper bound for the genuine positive F084 sifted prime AP
count. No prime distribution hypothesis occurs. The additive error is
a coarse polynomial in the Selberg level and the small prime cap. -/
theorem singletonSiftedPrimeCount_le_jointSelberg (N M z : ℕ) (P : Finset ℕ)
    (hm : 0 < M) (hEven : Even N) (hP : ∀ p ∈ P, ¬p ∣ N)
    (hcop : ∀ p ∈ P, p.Coprime M) {L : ℕ} (hL : 1 ≤ L) :
    singletonSiftedPrimeCount N M P ≤
      ((N / M + 1 : ℕ) : ℝ) / finiteSelbergNormalizer (singletonJointSieve N M z P hEven hP) L +
        (L : ℝ) ^ 8 + z := by
  have h := siftedSum_le_finiteSelbergNormalizer_add_errSum (singletonJointSieve N M z P hEven hP) hL
  have hr := jointSieve_errSum_le N M z P hEven hP hL
  exact (jointSieve_count_le N M z P hm hEven hP hcop).trans
    (add_le_add (h.trans (add_le_add le_rfl hr)) le_rfl)

/-- The exact Euler factor of this finite sieve splits into the
progression factor and the extra factors from its original quotient
mask. This identifies the scale required for the truncated normalizer. -/
theorem singletonJointSieve_euler_eq (N M z : ℕ) (P : Finset ℕ) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) :
    let s := singletonJointSieve N M z P hEven hP
    let S := singletonJointPrimes M z
    (∏ p ∈ S, (1 - s.nu p)) =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ S.filter (· ∈ P), (1 - 1 / ((p : ℝ) - 1))) := by
  dsimp only
  let s := singletonJointSieve N M z P hEven hP
  let S := singletonJointPrimes M z
  calc
    _ = ∏ p ∈ S, (1 - 1 / (p : ℝ)) *
        (if p ∈ P then 1 - 1 / ((p : ℝ) - 1) else 1) := by
      apply prod_congr rfl
      intro p hp
      have hprime := jointPrime hp
      change 1 - jointDensity P p = _
      rw [jointDensity_prime P hprime, jointLocalDensity, singletonRootCount]
      by_cases hpP : p ∈ P
      · simp only [if_pos hpP, Nat.cast_ofNat]
        have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
        field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
        ring
      · simp only [if_neg hpP, Nat.cast_one, mul_one]
    _ = _ := by rw [prod_mul_distrib, ← prod_filter]

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
