import ImbalancedChen.P3BActualAttachedCoarseCap
import ImbalancedChen.ActualExtendedThirdDyadicCoverage

/-! The physical rough-rank-two part of the compact upper coefficient.
The first stop is downward closed on the original rough prime universe,
so the two prime slots admit the same set. The squarefree restriction and
the factor 1/2 retain exactly the original signed attachment. -/

namespace ImbalancedChen.P5Z.ActualCompactRankTwo

noncomputable section
open Classical Finset
open scoped BigOperators

/-- Primes passing the original first-test decision of the compact policy. -/
def admittedPrimes (e : ℝ) (m N cap : ℕ) (w z : ℝ) : Finset ℕ :=
  (roughPrimeUniverse N cap w z).toFinset.filter
    (fun p => actualExtendedThirdCompactInitialPolicy e m N false [p] = true)

private theorem admitted_spec {e : ℝ} {m N cap p : ℕ} {w z : ℝ}
    (hp : p ∈ admittedPrimes e m N cap w z) :
    p ∈ roughPrimeUniverse N cap w z ∧
      actualExtendedThirdCompactInitialPolicy e m N false [p] = true := by
  simpa only [admittedPrimes, mem_filter, List.mem_toFinset] using hp

private theorem admitted_of_spec {e : ℝ} {m N cap p : ℕ} {w z : ℝ}
    (hp : p ∈ roughPrimeUniverse N cap w z)
    (ht : actualExtendedThirdCompactInitialPolicy e m N false [p] = true) :
    p ∈ admittedPrimes e m N cap w z := by
  simp only [admittedPrimes, mem_filter, List.mem_toFinset]
  exact ⟨hp, ht⟩

private theorem first_test_of_le {e : ℝ} (he : 0 ≤ e) {m N cap p q : ℕ}
    (hN : 1 < N) {w z : ℝ} (hp : p ∈ admittedPrimes e m N cap w z)
    (hq : q ∈ roughPrimeUniverse N cap w z) (hle : q ≤ p) :
    q ∈ admittedPrimes e m N cap w z := by
  obtain ⟨hpU, hpTest⟩ := admitted_spec hp
  have hp0 := (mem_roughPrimeUniverse_prime hpU).pos
  have hq0 := (mem_roughPrimeUniverse_prime hq).pos
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hcube, i, hlo, hhi, hwall⟩ :=
    (actualExtendedThirdCompactInitialPolicy_first_iff e m N p hp0).mp hpTest
  let x := primeHistoryLogCoordinates (N : ℝ) 1 [q] 0
  let y := primeHistoryLogCoordinates (N : ℝ) 1 [p] 0
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN'
  have hxy : x ≤ y := by
    change Real.log (q : ℝ) / Real.log (N : ℝ) ≤ Real.log (p : ℝ) / Real.log (N : ℝ)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hq0) (Nat.cast_le.mpr hle)) hlog.le
  have hx0 : 0 ≤ x := by
    change 0 ≤ Real.log (q : ℝ) / Real.log (N : ℝ)
    exact div_nonneg (Real.log_natCast_nonneg q) hlog.le
  have hxR : x < thirdPrefixRho := hxy.trans_lt
    (hhi.trans_le (hwall.trans (by linarith)))
  have hconst : (fun _ : Fin 3 => x) ∈ actualExtendedThirdClosedOrder :=
    ⟨hx0, le_rfl, le_rfl⟩
  obtain ⟨j, hj⟩ := exists_actualExtendedThirdOwnedCell (m := m) hconst hxR
  obtain ⟨hjlo, hjhi⟩ := hj.1 0 (Set.mem_univ _)
  have hji : j 0 ≤ i := by
    by_contra hn
    have hsucc : i.val + 1 ≤ (j 0).val := Nat.succ_le_of_lt (lt_of_not_ge hn)
    have hbound : actualExtendedThirdDyadicHi m (fun _ => i) 0 ≤
        actualExtendedThirdDyadicLo m j 0 := by
      unfold actualExtendedThirdDyadicHi actualExtendedThirdDyadicLo
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hsucc) (by norm_num [thirdPrefixRho]))
        (by positivity)
    exact (not_lt_of_ge (hjlo.trans hxy)) (hhi.trans_le hbound)
  have hUpper : actualExtendedThirdDyadicHi m j 0 ≤
      actualExtendedThirdDyadicHi m (fun _ => i) 0 := by
    unfold actualExtendedThirdDyadicHi
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hji) (by norm_num [thirdPrefixRho]))
      (by positivity)
  apply admitted_of_spec hq
  apply (actualExtendedThirdCompactInitialPolicy_first_iff e m N q hq0).mpr
  refine ⟨(pow_le_pow_left₀ (Nat.cast_nonneg q) (Nat.cast_le.mpr hle) 3).trans_lt hcube,
    j 0, ?_, ?_, ?_⟩
  · exact hjlo
  · exact hjhi
  · exact hUpper.trans hwall

private theorem compact_support_iff (e h : ℝ) (m N cap : ℕ) (w z : ℝ) (d : ℕ) :
    d ∈ fixedRoughSupport (actualExtendedThirdCompactUpperPolicy e h m N false)
      N cap w z ↔
    ∃ chosen : List ℕ, List.Sublist chosen (roughPrimeUniverse N cap w z) ∧
      FirstExitValidSelection (actualExtendedThirdCompactUpperPolicy e h m N) [] true chosen ∧
      chosen.prod = d := by
  have heq : oddFirstExitPolicy (actualExtendedThirdCompactUpperPolicy e h m N false) =
      actualExtendedThirdCompactUpperPolicy e h m N := by
    funext parity pre
    cases parity
    · rfl
    · simp [oddFirstExitPolicy, actualExtendedThirdCompactUpperPolicy_even]
  unfold fixedRoughSupport oddFirstExitRetainedModuli oddFirstExitRetainedLeaves
  rw [heq]
  exact mem_firstExitRetainedModuli_iff_validSelection _ _ _

private theorem valid_pair_iff (e h : ℝ) (m N p q : ℕ) :
    FirstExitValidSelection (actualExtendedThirdCompactUpperPolicy e h m N) [] true [p, q] ↔
      actualExtendedThirdCompactInitialPolicy e m N false [p] = true := by
  simp only [FirstExitValidSelection, Bool.not_true, Bool.not_false,
    actualExtendedThirdCompactUpperPolicy_even, and_true]
  rw [actualExtendedThirdCompactUpperPolicy_through_two e h m N false [p] (by simp)]

private def roughSupportTwo (e h : ℝ) (m N cap : ℕ) (w z : ℝ) : Finset ℕ :=
  (fixedRoughSupport (actualExtendedThirdCompactUpperPolicy e h m N false) N cap w z).filter
    (fun d => d.primeFactorsList.length = 2)

private def orderedPairs (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ P).filter (fun p => p.2 < p.1)

private theorem pair_factors (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactorsList.Perm [p, q] := by
  simpa only [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq, List.cons_append,
    List.nil_append] using Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero

private theorem roughSupportTwo_eq_image {e h : ℝ} (he : 0 ≤ e)
    {m N cap : ℕ} (hN : 1 < N) {w z : ℝ} :
    roughSupportTwo e h m N cap w z =
      (orderedPairs (admittedPrimes e m N cap w z)).image (fun p => p.1 * p.2) := by
  ext d
  constructor
  · intro hd
    obtain ⟨hr, hn⟩ := mem_filter.mp hd
    obtain ⟨chosen, hsub, hvalid, hprod⟩ := (compact_support_iff e h m N cap w z d).mp hr
    have hp (p : ℕ) (hp : p ∈ chosen) : p.Prime :=
      mem_roughPrimeUniverse_prime (hsub.subset hp)
    have hlen : chosen.length = 2 := (Nat.primeFactorsList_unique hprod hp).length_eq.trans hn
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp hlen
    have hsort := (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsub
    have hqp : q < p := (List.pairwise_cons.mp hsort).1 q (by simp)
    have hpTest := admitted_of_spec (hsub.subset (by simp))
      ((valid_pair_iff e h m N p q).mp hvalid)
    have hqTest := first_test_of_le he hN hpTest (hsub.subset (by simp)) hqp.le
    exact mem_image.mpr ⟨(p,q), mem_filter.mpr ⟨mem_product.mpr ⟨hpTest,hqTest⟩, hqp⟩,
      by simpa using hprod⟩
  · rintro hd
    obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp hd
    obtain ⟨hBoth, hqp⟩ := mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := mem_product.mp hBoth
    obtain ⟨hpU, hpTest⟩ := admitted_spec hp
    obtain ⟨hqU, _⟩ := admitted_spec hq
    have hs : [p,q].Pairwise (· > ·) := List.pairwise_pair.mpr hqp
    have hsub : List.Sublist [p,q] (roughPrimeUniverse N cap w z) := by
      apply List.sublist_of_subperm_of_pairwise
        (List.subperm_of_subset hs.nodup (by simpa using And.intro hpU hqU))
        hs (roughPrimeUniverse_pairwise_gt N cap w z)
    refine mem_filter.mpr ⟨(compact_support_iff e h m N cap w z (p*q)).mpr
      ⟨[p,q], hsub, (valid_pair_iff e h m N p q).mpr hpTest, by simp⟩, ?_⟩
    simpa only [List.length_cons, List.length_nil] using (pair_factors p q
      (mem_roughPrimeUniverse_prime hpU) (mem_roughPrimeUniverse_prime hqU)).length_eq

private theorem admitted_prime {e : ℝ} {m N cap p : ℕ} {w z : ℝ}
    (hp : p ∈ admittedPrimes e m N cap w z) : p.Prime :=
  mem_roughPrimeUniverse_prime (admitted_spec hp).1

private theorem admitted_rough {e : ℝ} {m N cap p : ℕ} {w z : ℝ}
    (hp : p ∈ admittedPrimes e m N cap w z) : RoughPrimeSupportedAt w p := by
  refine ⟨(admitted_prime hp).ne_zero, ?_⟩
  intro l hl
  have heq : l = p := by simpa only [(admitted_prime hp).primeFactors, mem_singleton] using hl
  subst l
  exact mem_roughPrimeUniverse_lower (admitted_spec hp).1

private theorem ordered_product_inj {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (orderedPairs P) := by
  intro p hp q hq hprod
  obtain ⟨hpMem, hpOrd⟩ := mem_filter.mp hp
  obtain ⟨hp1, hp2⟩ := mem_product.mp hpMem
  obtain ⟨hqMem, hqOrd⟩ := mem_filter.mp hq
  obtain ⟨hq1, hq2⟩ := mem_product.mp hqMem
  change p.1 * p.2 = q.1 * q.2 at hprod
  have hperm : [p.1,p.2].Perm [q.1,q.2] := by
    refine (pair_factors _ _ (hP _ hp1) (hP _ hp2)).symm.trans ?_
    rw [hprod]
    exact pair_factors _ _ (hP _ hq1) (hP _ hq2)
  have hlist := hperm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hba hab)
    (List.pairwise_pair.mpr hpOrd.le) (List.pairwise_pair.mpr hqOrd.le)
  exact Prod.ext (List.cons.inj hlist).1 (List.cons.inj (List.cons.inj hlist).2).1

private theorem squarefree_pair_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Squarefree (p*q) ↔ p ≠ q := by
  constructor
  · intro hs heq
    subst q
    have hn := hs.nodup_primeFactorsList
    exact (by simpa using (pair_factors p p hp hp).nodup_iff.mp hn : False)
  · intro hne
    exact (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hne)).mpr
      ⟨hp.squarefree, hq.squarefree⟩

private theorem ordered_eq_half_squarefree (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) :
    (∑ p ∈ orderedPairs P, F (p.1 * p.2)) =
      (1 / 2 : ℂ) * ∑ p ∈ P, ∑ q ∈ P, if Squarefree (p*q) then F (p*q) else 0 := by
  have hSplit (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      (if Squarefree (p*q) then F (p*q) else 0) =
        (if q < p then F (p*q) else 0) + (if p < q then F (p*q) else 0) := by
    simp only [squarefree_pair_iff (hP p hp) (hP q hq)]
    rcases lt_trichotomy p q with hpq | h | hqp
    · simp [hpq, hpq.ne, not_lt_of_ge hpq.le]
    · simp [h]
    · simp [hqp, hqp.ne', not_lt_of_ge hqp.le]
  have hSwap :
      (∑ p ∈ P, ∑ q ∈ P, if p < q then F (p*q) else 0) =
        ∑ p ∈ P, ∑ q ∈ P, if q < p then F (p*q) else 0 := by
    rw [sum_comm]
    simp only [mul_comm]
  rw [orderedPairs, sum_filter, sum_product]
  have heq : (∑ p ∈ P, ∑ q ∈ P, if Squarefree (p*q) then F (p*q) else 0) =
      2 * ∑ p ∈ P, ∑ q ∈ P, if q < p then F (p*q) else 0 := by
    calc
      _ = ∑ p ∈ P, ∑ q ∈ P,
        ((if q < p then F (p*q) else 0) + (if p < q then F (p*q) else 0)) :=
        sum_congr rfl fun p hp => sum_congr rfl fun q hq => hSplit p q hp hq
      _ = 2 * ∑ p ∈ P, ∑ q ∈ P, if q < p then F (p*q) else 0 := by
        simp only [sum_add_distrib, hSwap, two_mul]
  rw [heq]
  ring

/-- The physical rough-rank-two carrier of the original compact coefficient. -/
def rankTwoModuli (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  smallRoughModuli
    (actualSmallRosserSupport N (cap N) ((N : ℝ)^(epsilon^2)))
    (roughSupportTwo e h m N (cap N) ((N : ℝ)^(epsilon^2)) ((N : ℝ)^thirdPrefixRho))

theorem rankTwoModuli_subset (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) :
    rankTwoModuli e h epsilon m N cap ⊆
      attachedUpperModuli 1 thirdPrefixRho epsilon
        (fun T => actualExtendedThirdCompactUpperPolicy e h m T false) cap N := by
  simpa only [attachedUpperModuli, actualSmallRoughModuli, one_mul, rankTwoModuli, roughSupportTwo]
    using smallRoughModuli_subset_of_rough_subset
      (actualSmallRosserSupport N (cap N) ((N : ℝ)^(epsilon^2))) (filter_subset _ _)

/-- The positive small beta attachment to one allowed rough prime. -/
def attachedPrimeModuli (e : ℝ) (m N cap : ℕ) (w z : ℝ) : Finset ℕ :=
  smallRoughModuli (actualSmallRosserSupport N cap w) (admittedPrimes e m N cap w z)

def attachedPrimeCoefficient (e : ℝ) (m N cap : ℕ) (w z L : ℝ) : ℕ → ℝ :=
  smallRoughRho (actualSmallRosserSupport N cap w) (admittedPrimes e m N cap w z)
    (fun _ => 1) (actualSmallRosserMinus N cap w L) (actualSmallRosserPlus N cap w L)

private theorem attachedPrime_value (e : ℝ) (m N cap : ℕ) (w z L : ℝ)
    {a p : ℕ} (ha : a ∈ actualSmallRosserSupport N cap w)
    (hp : p ∈ admittedPrimes e m N cap w z) :
    attachedPrimeCoefficient e m N cap w z L (a*p) = actualSmallRosserPlus N cap w L a := by
  unfold attachedPrimeCoefficient
  rw [smallRoughRho_mul (fun _ h => actualSmallRosserSupport_smallPrimeSupportedAt N cap w h)
    (fun _ hp => admitted_rough hp) _ _ _ ha hp]
  norm_num [smallRoughPairCoefficient, signAttachedCoefficient]

/-- Exact nonzero support, size and joint coprimality of the single-prime
factor with the original positive beta attachment. -/
theorem attachedPrime_active {e : ℝ} {m N cap : ℕ} {w z L : ℝ} {b : ℕ}
    (hb : attachedPrimeCoefficient e m N cap w z L b ≠ 0) :
    b ∈ attachedPrimeModuli e m N cap w z ∧ |attachedPrimeCoefficient e m N cap w z L b| ≤ 1 ∧
      ∃ a p : ℕ, b = a*p ∧ a ∈ actualSmallRosserSupport N cap w ∧ (a : ℝ) < L ∧
        p ∈ admittedPrimes e m N cap w z ∧ b.Coprime N := by
  have hbM : b ∈ attachedPrimeModuli e m N cap w z := by
    by_contra hn
    exact hb (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hn)
  obtain ⟨⟨a,p⟩, hpair, rfl⟩ := mem_image.mp hbM
  obtain ⟨ha, hp⟩ := mem_product.mp hpair
  rw [attachedPrime_value e m N cap w z L ha hp] at hb ⊢
  have hpInfo := (admitted_spec hp).1
  refine ⟨hbM, actualSmallRosserPlus_abs_le_one _ _ _ _ _, a, p, rfl, ha,
    (actualSmallRosserPlus_active hb).2.1, hp, ?_⟩
  exact (actualSmallRosserSupport_coprime_target N cap w ha).mul_left
    ((mem_roughPrimeUniverse_prime hpInfo).coprime_iff_not_dvd.mpr
      (mem_roughPrimeUniverse_not_dvd hpInfo))

/-- The signed rough-rank-two part of the same physical upper coefficient
is a symmetric prime tensor with the positive sign-selected attachment.
The scalar compensates for the two slot orders and the squarefree cut
preserves the original exclusion of equal primes. -/
theorem rankTwo_signed_eq_squarefree_tensor
    {e h epsilon : ℝ} (he : 0 ≤ e) {m N : ℕ} (hN : 1 < N)
    (cap : ℕ → ℕ) (F : ℕ → ℂ) :
    let w := (N : ℝ)^(epsilon^2)
    let z := (N : ℝ)^thirdPrefixRho
    let L := (N : ℝ)^epsilon
    let P := admittedPrimes e m N (cap N) w z
    let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
      (fun T => actualExtendedThirdCompactUpperPolicy e h m T false) cap N
    (∑ q ∈ rankTwoModuli e h epsilon m N cap, (ρ q : ℂ) * F q) =
      (1 / 2 : ℂ) * ∑ p ∈ P, ∑ b ∈ attachedPrimeModuli e m N (cap N) w z,
        if Squarefree (p*b) then (attachedPrimeCoefficient e m N (cap N) w z L b : ℂ) * F (p*b)
        else 0 := by
  intro w z L P ρ
  let S := actualSmallRosserSupport N (cap N) w
  let R := roughSupportTwo e h m N (cap N) w z
  let policy := actualExtendedThirdCompactUpperPolicy e h m N false
  let β := actualSmallRosserPlus N (cap N) w L
  have hSmall (a : ℕ) (ha : a ∈ S) := actualSmallRosserSupport_smallPrimeSupportedAt N (cap N) w ha
  have hRough (r : ℕ) (hr : r ∈ R) :=
    fixedRoughSupport_roughPrimeSupportedAt policy N (cap N) w z (mem_filter.mp hr).1
  have hReach : R = (orderedPairs P).image (fun p => p.1*p.2) := roughSupportTwo_eq_image he hN
  have hPrime (p : ℕ) (hp : p ∈ P) := admitted_prime hp
  have hCoeff (a p q : ℕ) (ha : a ∈ S) (hpq : (p,q) ∈ orderedPairs P) :
      ρ (a*(p*q)) = β a := by
    obtain ⟨hMem, hqp⟩ := mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := mem_product.mp hMem
    have hd : p*q ∈ R := hReach.symm ▸ mem_image.mpr ⟨(p,q), hpq, rfl⟩
    have hr := (mem_filter.mp hd).1
    have hprime (t : ℕ) (ht : t ∈ [p,q]) : t.Prime := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · exact hPrime _ hp
      · exact hPrime _ hq
    have hmu : ArithmeticFunction.moebius (p*q) = (1 : ℤ) := by
      simpa using moebius_list_prod_eq_negOnePow_length [p,q] (by simp [hqp.ne']) hprime
    have hrho : fixedRoughCoefficient policy N (cap N) w z (p*q) = 1 := by
      simp only [fixedRoughCoefficient, oddFirstExitRetainedCoefficient,
        show p*q ∈ oddFirstExitRetainedModuli policy (fun _ => 1)
          (roughPrimeUniverse N (cap N) w z) from hr,
        if_pos, hmu, Int.cast_one]
    simp only [ρ, attachedUpperCoefficient, actualSmallRoughRho, one_mul]
    change smallRoughRho S (fixedRoughSupport policy N (cap N) w z)
      (fixedRoughCoefficient policy N (cap N) w z)
      (actualSmallRosserMinus N (cap N) w L) β (a*(p*q)) = _
    rw [smallRoughRho_mul hSmall (fun _ hd => fixedRoughSupport_roughPrimeSupportedAt policy N (cap N) w z hd)
      _ _ _ ha hr]
    norm_num [smallRoughPairCoefficient, signAttachedCoefficient, hrho]
  have hfiber (p : ℕ) (hp : p ∈ P) :
      (∑ b ∈ attachedPrimeModuli e m N (cap N) w z,
        if Squarefree (p*b) then (attachedPrimeCoefficient e m N (cap N) w z L b : ℂ) * F (p*b)
        else 0) =
      ∑ a ∈ S, ∑ q ∈ P, if Squarefree (p*q) then (β a : ℂ) * F (a*(p*q)) else 0 := by
    unfold attachedPrimeModuli smallRoughModuli
    rw [sum_image (smallRough_mul_injOn hSmall (fun _ hp => admitted_rough hp)), smallRoughPairs,
      sum_product]
    refine sum_congr rfl fun a ha => sum_congr rfl fun q hq => ?_
    simp only [attachedPrime_value e m N (cap N) w z L ha hq]
    rw [show p*(a*q) = a*(p*q) by ac_rfl]
    by_cases hsf : Squarefree (p*q)
    · have hr : RoughPrimeSupportedAt w (p*q) := by
        have hnz := mul_ne_zero (hPrime _ hp).ne_zero (hPrime _ hq).ne_zero
        refine ⟨hnz, fun l hl => ?_⟩
        have hmem := Nat.mem_primeFactors.mp hl
        rcases (hmem.1.dvd_mul.mp hmem.2.1) with hdp | hdq
        · exact (admitted_rough hp).2 l (Nat.mem_primeFactors.mpr ⟨hmem.1, hdp, (hPrime _ hp).ne_zero⟩)
        · exact (admitted_rough hq).2 l (Nat.mem_primeFactors.mpr ⟨hmem.1, hdq, (hPrime _ hq).ne_zero⟩)
      have hsf' : Squarefree (a*(p*q)) := (Nat.squarefree_mul
        (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt (hSmall a ha) hr)).mpr
        ⟨actualSmallRosserSupport_squarefree N (cap N) w ha, hsf⟩
      simp [hsf, hsf', β]
    · have hnot : ¬Squarefree (a*(p*q)) := fun h => hsf (h.squarefree_of_dvd (dvd_mul_left _ _))
      simp [hsf, hnot]
  change (∑ q ∈ smallRoughModuli S R, (ρ q : ℂ) * F q) = _
  rw [smallRoughModuli, sum_image (smallRough_mul_injOn hSmall hRough), smallRoughPairs,
    sum_product]
  calc
    _ = ∑ a ∈ S, ∑ p ∈ orderedPairs P, (β a : ℂ) * F (a*(p.1*p.2)) := by
      refine sum_congr rfl fun a ha => ?_
      rw [hReach, sum_image (ordered_product_inj hPrime)]
      exact sum_congr rfl fun p hp => by rw [hCoeff a p.1 p.2 ha hp]
    _ = ∑ a ∈ S, (1 / 2 : ℂ) *
        ∑ p ∈ P, ∑ q ∈ P, if Squarefree (p*q) then (β a : ℂ) * F (a*(p*q)) else 0 :=
      sum_congr rfl fun a _ => ordered_eq_half_squarefree P hPrime (fun d => (β a : ℂ) * F (a*d))
    _ = _ := by
      rw [← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun p hp => (hfiber p hp).symm

end
end ImbalancedChen.P5Z.ActualCompactRankTwo
