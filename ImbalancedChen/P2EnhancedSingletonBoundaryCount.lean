import ImbalancedChen.P2EnhancedSingletonCrossingShort
import ImbalancedChen.ActualLowerRosserBoundaryExpansion

/-!
The signed small-prime count in the native singleton crossing remainder
is an actual sifted prime count plus or minus nonnegative Rosser boundary
counts. Each boundary term has the exact new modulus and the untouched
small-prime mask below its least selected prime.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Wu2008DoubleSieve
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical

private def boundarySet (rank D q : ℕ) (s : Finset ℕ) : Prop :=
  if Even rank then LowerRosserBoundarySet D q s else UpperRosserBoundarySet D q s

private def setDensity (rank D : ℕ) (nu : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  if Even rank then lowerRosserSetDensitySum nu D P else upperRosserSetDensitySum nu D P

private def boundarySign (rank : ℕ) : ℝ := if Even rank then -1 else 1

private def boundaryTerms (rank D : ℕ) (P : Finset ℕ) (q : ℕ) : Finset (Finset ℕ) :=
  ((P.filter (q < ·)).powerset).filter (fun s => boundarySet rank D q s)

private theorem setDensity_eq_euler_add_boundaries
    (rank D : ℕ) (nu : ℕ → ℝ) (P : Finset ℕ) (hD : 1 < D)
    (hP : ∀ p ∈ P, p.Prime) (hPD : ∀ p ∈ P, p < D) :
    setDensity rank D nu P = (∏ p ∈ P, (1 - nu p)) +
      boundarySign rank * ∑ q ∈ P,
        (∏ p ∈ P.filter (· < q), (1 - nu p)) * nu q *
          ∑ s ∈ boundaryTerms rank D P q, ∏ p ∈ s, nu p := by
  induction P using Finset.induction_on_min with
  | empty =>
    by_cases hr : Even rank <;>
      simp [setDensity, hr, lowerRosserSetDensitySum, upperRosserSetDensitySum,
        lowerRosserSetWeight, upperRosserSetWeight, LowerRosserAdmissibleSet,
        UpperRosserAdmissibleSet, hD]
  | @insert q P hmin ih =>
    have hq : q ∉ P := fun h => (lt_irrefl q) (hmin q h)
    have hqP : q ∈ insert q P := mem_insert_self q P
    have hlarge : (insert q P).filter (q < ·) = P := by
      ext p
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hm, hp⟩ => hm.resolve_left (fun he => (lt_irrefl q) (he ▸ hp)),
        fun hp => ⟨Or.inr hp, hmin p hp⟩⟩
    have hsmall : (insert q P).filter (· < q) = ∅ := by
      ext p
      simp only [mem_filter, mem_insert, notMem_empty, iff_false]
      rintro ⟨rfl | hp, ht⟩
      · exact (lt_irrefl _) ht
      · exact (not_lt_of_ge (hmin p hp).le) ht
    have hgt (p : ℕ) (hp : p ∈ P) :
        (insert q P).filter (p < ·) = P.filter (p < ·) := by
      simp [filter_insert, not_lt_of_ge (hmin p hp).le]
    have hlt (p : ℕ) (hp : p ∈ P) :
        (insert q P).filter (· < p) = insert q (P.filter (· < p)) := by
      simp [filter_insert, hmin p hp]
    have hstep : setDensity rank D nu (insert q P) =
        (1 - nu q) * setDensity rank D nu P +
          boundarySign rank * (nu q * ∑ s ∈ boundaryTerms rank D (insert q P) q,
            ∏ p ∈ s, nu p) := by
      have hle : ∀ p ∈ P, q ≤ p := fun p hp => (hmin p hp).le
      by_cases hr : Even rank
      · simp only [setDensity, boundarySign, boundaryTerms, boundarySet, hlarge, hr, if_true]
        rw [lowerRosserSetDensitySum_insert_min nu hq (hP q hqP) (hPD q hqP) hle]
        ring
      · simp only [setDensity, boundarySign, boundaryTerms, boundarySet, hlarge, hr, if_false,
          one_mul]
        exact upperRosserSetDensitySum_insert_eq_euler_add_boundary nu hq (hP q hqP)
          (hPD q hqP) hle
    have hsum :
        (∑ p ∈ P, (∏ a ∈ (insert q P).filter (· < p), (1 - nu a)) * nu p *
          ∑ s ∈ boundaryTerms rank D (insert q P) p, ∏ a ∈ s, nu a) =
        (1 - nu q) * ∑ p ∈ P, (∏ a ∈ P.filter (· < p), (1 - nu a)) * nu p *
          ∑ s ∈ boundaryTerms rank D P p, ∏ a ∈ s, nu a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have hnot : q ∉ P.filter (· < p) := fun h => hq (mem_filter.mp h).1
      rw [hlt p hp, prod_insert hnot]
      simp only [boundaryTerms, hgt p hp, mul_assoc]
    rw [hstep, ih (fun p hp => hP p (mem_insert_of_mem hp)) (fun p hp => hPD p (mem_insert_of_mem hp)),
      prod_insert hq, sum_insert hq, hsmall, prod_empty, one_mul, hsum]
    ring

private theorem prime_prod_dvd_iff {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime) :
    P.prod id ∣ a ↔ ∀ p ∈ P, p ∣ a := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem id hp).trans h
  · intro h
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      have hp' := hP p (mem_insert_self p S)
      have hS := fun q hq => hP q (mem_insert_of_mem hq)
      have hcop : p.Coprime (S.prod id) := by
        rw [Nat.coprime_prod_right_iff]
        exact fun q hq => (Nat.coprime_primes hp' (hS q hq)).mpr (fun e => hp (e ▸ hq))
      rw [prod_insert hp]
      exact hcop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self p S))
        (ih hS (fun q hq => h q (mem_insert_of_mem hq)))

private def dividesMass (a p : ℕ) : ℝ := if p ∣ a then 1 else 0

private theorem prod_dividesMass (a : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, dividesMass a p) = if S.prod id ∣ a then 1 else 0 := by
  by_cases h : S.prod id ∣ a
  · rw [if_pos h]
    exact prod_eq_one fun p hp => if_pos ((prime_prod_dvd_iff hS).mp h p hp)
  · rw [if_neg h]
    obtain ⟨p, hp, hd⟩ : ∃ p ∈ S, ¬p ∣ a := by
      by_contra! h'
      exact h ((prime_prod_dvd_iff hS).mpr h')
    exact prod_eq_zero hp (if_neg hd)

private theorem prod_not_dividesMass (a : ℕ) (P : Finset ℕ) :
    (∏ p ∈ P, (1 - dividesMass a p)) = if ∀ p ∈ P, ¬p ∣ a then 1 else 0 := by
  by_cases h : ∀ p ∈ P, ¬p ∣ a
  · rw [if_pos h]
    exact prod_eq_one fun p hp => by simp only [dividesMass, if_neg (h p hp), sub_zero]
  · rw [if_neg h]
    obtain ⟨p, hp, hd⟩ : ∃ p ∈ P, p ∣ a := by
      by_contra! h'
      exact h h'
    exact prod_eq_zero hp (by simp only [dividesMass, if_pos hd, sub_self])

/-- The small-prime boundaries selected by the native parity and the
strict real level. The first slot is the least selected prime. -/
def singletonRosserBoundaryTerms (N cap rank : ℕ) (w R : ℝ) (q : ℕ) : Finset (Finset ℕ) :=
  boundaryTerms rank (Nat.ceil R) (actualSmallPrimeFinset N cap w) q

/-- A prime AP count with the original target-deleted small-prime mask. -/
def singletonSiftedPrimeCount (N m : ℕ) (P : Finset ℕ) : ℝ :=
  ((goldbachDivisible N m).filter (fun p => ∀ q ∈ P, ¬q ∣ N - p)).card

private theorem singletonSiftedPrimeCount_eq_sum (N m : ℕ) (P : Finset ℕ) :
    singletonSiftedPrimeCount N m P =
      ∑ p ∈ goldbachDivisible N m, if ∀ q ∈ P, ¬q ∣ N - p then 1 else 0 := by
  simp [singletonSiftedPrimeCount]

private def smallBeta (N cap rank : ℕ) (w R : ℝ) (e : ℕ) : ℝ :=
  if Even rank then actualSmallRosserMinus N cap w R e else actualSmallRosserPlus N cap w R e

private theorem smallBeta_prod_eq_setWeight
    (N cap rank : ℕ) (w R : ℝ) (s : Finset ℕ) (hs : s ⊆ actualSmallPrimeFinset N cap w) :
    smallBeta N cap rank w R (s.prod id) =
      if Even rank then lowerRosserSetWeight (Nat.ceil R) s else upperRosserSetWeight (Nat.ceil R) s := by
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod
      (fun p hp => actualSmallPrimeFinset_prime N cap w p (hs hp))
  have hdiv : s.prod id ∈ (actualSmallPrimeProduct N cap w).divisors :=
    Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ hs, actualSmallPrimeProduct_ne_zero N cap w⟩
  by_cases hr : Even rank
  · simp only [smallBeta, hr, if_true, actualSmallRosserMinus, ActualSmallRosserProvider.lowerWeight,
      SmallRosser.lowerWeight_eq_producer, lowerRosserWeight, LowerRosserAdmissible, hpf, hdiv,
      true_and, lowerRosserSetWeight]
  · simp only [smallBeta, hr, if_false, actualSmallRosserPlus, ActualSmallRosserProvider.upperWeight,
      SmallRosser.upperWeight_eq_producer, upperRosserWeight, UpperRosserAdmissible, hpf, hdiv,
      true_and, upperRosserSetWeight]

private theorem smallBeta_divisor_sum_eq_setDensity
    (N cap rank a : ℕ) (w R : ℝ) :
    (∑ e ∈ actualSmallRosserSupport N cap w, smallBeta N cap rank w R e * dividesMass a e) =
      setDensity rank (Nat.ceil R) (dividesMass a) (actualSmallPrimeFinset N cap w) := by
  rw [actualSmallRosserSupport,
    Internal.sum_divisors_eq_sum_primeFactors_powerset (actualSmallPrimeProduct_squarefree N cap w),
    actualSmallPrimeProduct_primeFactors]
  by_cases hr : Even rank
  · simp only [setDensity, hr, if_true, lowerRosserSetDensitySum]
    apply sum_congr rfl
    intro s hs
    have hsub := mem_powerset.mp hs
    rw [smallBeta_prod_eq_setWeight _ _ _ _ _ _ hsub, if_pos hr,
      prod_dividesMass a s (fun p hp => actualSmallPrimeFinset_prime N cap w p (hsub hp)), dividesMass]
  · simp only [setDensity, hr, if_false, upperRosserSetDensitySum]
    apply sum_congr rfl
    intro s hs
    have hsub := mem_powerset.mp hs
    rw [smallBeta_prod_eq_setWeight _ _ _ _ _ _ hsub, if_neg hr,
      prod_dividesMass a s (fun p hp => actualSmallPrimeFinset_prime N cap w p (hsub hp)), dividesMass]

private theorem coprime_boundary {N cap m q : ℕ} {w : ℝ} {s : Finset ℕ}
    (hm : RoughPrimeSupportedAt w m) (hq : q ∈ actualSmallPrimeFinset N cap w)
    (hs : s ⊆ (actualSmallPrimeFinset N cap w).filter (q < ·)) :
    m.Coprime (q * s.prod id) ∧ q.Coprime (s.prod id) := by
  have hqP := mem_actualSmallPrimeFinset.mp hq
  refine ⟨Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (hqP.2.1.coprime_iff_not_dvd.mpr (fun hd =>
      (not_lt_of_ge (hm.2 q (Nat.mem_primeFactors.mpr ⟨hqP.2.1, hd, hm.1⟩))) hqP.2.2.2)).symm
  · rw [Nat.coprime_prod_right_iff]
    intro p hp
    have hp' := mem_actualSmallPrimeFinset.mp (mem_filter.mp (hs hp)).1
    exact (hp'.2.1.coprime_iff_not_dvd.mpr (fun hd =>
      (not_lt_of_ge (hm.2 p (Nat.mem_primeFactors.mpr ⟨hp'.2.1, hd, hm.1⟩))) hp'.2.2.2)).symm
  · rw [Nat.coprime_prod_right_iff]
    intro p hp
    have hp' := mem_filter.mp (hs hp)
    exact (Nat.coprime_primes hqP.2.1 (actualSmallPrimeFinset_prime N cap w p hp'.1)).mpr hp'.2.ne

private theorem boundary_prime_count_eq_sum {N cap rank m q : ℕ} {w R : ℝ}
    (hm : RoughPrimeSupportedAt w m) (hq : q ∈ actualSmallPrimeFinset N cap w)
    {s : Finset ℕ} (hs : s ∈ singletonRosserBoundaryTerms N cap rank w R q) :
    singletonSiftedPrimeCount N (m * (q * s.prod id)) ((actualSmallPrimeFinset N cap w).filter (· < q)) =
      ∑ p ∈ goldbachDivisible N m,
        (∏ a ∈ (actualSmallPrimeFinset N cap w).filter (· < q), (1 - dividesMass (N - p) a)) *
          dividesMass (N - p) q * (∏ a ∈ s, dividesMass (N - p) a) := by
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  obtain ⟨hcop, hqcop⟩ := coprime_boundary hm hq hsub
  have hAP : goldbachDivisible N (m * (q * s.prod id)) =
      (goldbachDivisible N m).filter (fun p => q * s.prod id ∣ N - p) := by
    ext p
    simp only [goldbachDivisible, mem_filter]
    constructor
    · rintro ⟨hp, hprime, hdiv⟩
      exact ⟨⟨hp, hprime, (dvd_mul_right _ _).trans hdiv⟩, (dvd_mul_left _ _).trans hdiv⟩
    · rintro ⟨⟨hp, hprime, hd⟩, hs'⟩
      exact ⟨hp, hprime, hcop.mul_dvd_of_dvd_of_dvd hd hs'⟩
  rw [singletonSiftedPrimeCount_eq_sum, hAP, sum_filter]
  apply sum_congr rfl
  intro p _
  have hdiv : q * s.prod id ∣ N - p ↔ q ∣ N - p ∧ s.prod id ∣ N - p :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => hqcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [prod_not_dividesMass, prod_dividesMass _ _ (fun a ha =>
    actualSmallPrimeFinset_prime N cap w a (mem_filter.mp (hsub ha)).1)]
  simp only [hdiv, dividesMass]
  by_cases hq' : q ∣ N - p
  · simp [hq', mul_ite]
  · simp [hq']

/-- On the exact native small mask, the full signed prime count is the
sifted count plus the positive boundary counts for the upper small sign,
or minus them for the lower small sign. The signs, level and physical
moduli are those of the original crossing remainder. -/
theorem singletonCellSignedCount_eq_sifted_add_boundaries
    (N cap rank m : ℕ) (Q w : ℝ) (hm : RoughPrimeSupportedAt w m)
    (hR : 1 < Q / (m : ℝ)) (hw : w ≤ Q / (m : ℝ)) :
    let P := actualSmallPrimeFinset N cap w
    singletonCellSignedCount N cap rank Q w m =
      singletonSiftedPrimeCount N m P +
        (if Even rank then -1 else (1 : ℝ)) *
          ∑ q ∈ P, ∑ s ∈ singletonRosserBoundaryTerms N cap rank w (Q / (m : ℝ)) q,
            singletonSiftedPrimeCount N (m * (q * s.prod id)) (P.filter (· < q)) := by
  dsimp only
  let P := actualSmallPrimeFinset N cap w
  let R := Q / (m : ℝ)
  let A := goldbachDivisible N m
  let B := fun q => singletonRosserBoundaryTerms N cap rank w R q
  let beta := smallBeta N cap rank w R
  have hD : 1 < Nat.ceil R := Nat.lt_ceil.mpr (by simpa only [Nat.cast_one, R] using hR)
  have hpD (p : ℕ) (hp : p ∈ P) : p < Nat.ceil R :=
    Nat.lt_ceil.mpr ((mem_actualSmallPrimeFinset.mp hp).2.2.2.trans_le hw)
  let T := fun p q s => (∏ a ∈ P.filter (· < q), (1 - dividesMass (N - p) a)) *
    dividesMass (N - p) q * ∏ a ∈ s, dividesMass (N - p) a
  have hAP (e : ℕ) (he : e ∈ actualSmallRosserSupport N cap w) :
      (∑ p ∈ A, dividesMass (N - p) e) =
        (MathlibNt.SieveTheory.BombieriVinogradov.primesInAP N (m * e) N : ℝ) := by
    have hcop := (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w he) hm).symm
    rw [← sourceSequenceCount_eq_AP N hcop]
    simp [A, dividesMass, sourceSequenceCount]
  calc
    _ = ∑ p ∈ A, ∑ e ∈ actualSmallRosserSupport N cap w, beta e * dividesMass (N - p) e := by
      rw [sum_comm]
      unfold singletonCellSignedCount
      apply sum_congr rfl
      intro e he
      rw [← mul_sum, hAP e he]
      rfl
    _ = ∑ p ∈ A, ((∏ q ∈ P, (1 - dividesMass (N - p) q)) +
          boundarySign rank * ∑ q ∈ P, ∑ s ∈ B q, T p q s) := by
      apply sum_congr rfl
      intro p _
      rw [smallBeta_divisor_sum_eq_setDensity]
      change setDensity rank (Nat.ceil R) (dividesMass (N - p)) P = _
      rw [setDensity_eq_euler_add_boundaries rank (Nat.ceil R) _ P hD
        (actualSmallPrimeFinset_prime N cap w) hpD]
      apply congrArg (fun x => (∏ q ∈ P, (1 - dividesMass (N - p) q)) + boundarySign rank * x)
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      rfl
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum]
      have hbase :
          (∑ p ∈ A, ∏ q ∈ P, (1 - dividesMass (N - p) q)) = singletonSiftedPrimeCount N m P := by
        rw [singletonSiftedPrimeCount_eq_sum]
        exact sum_congr rfl (fun p _ => prod_not_dividesMass (N - p) P)
      have hs :
          (∑ p ∈ A, ∑ q ∈ P, ∑ s ∈ B q, T p q s) =
            ∑ q ∈ P, ∑ s ∈ B q, singletonSiftedPrimeCount N (m * (q * s.prod id)) (P.filter (· < q)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro q hq
        rw [sum_comm]
        exact sum_congr rfl (fun s hs => (boundary_prime_count_eq_sum hm hq hs).symm)
      rw [hbase, hs]
      rfl

private theorem boundary_prod_lt_of_previous_cube {D q : ℕ} {s : Finset ℕ}
    (hs : 1 < s.card) (hq : ∀ p ∈ s, q < p)
    (test : ℕ → Prop) (htest : test (s.card - 1))
    (hcube : ∀ p ∈ s, test ((s.filter (p ≤ ·)).card) →
      (s.filter (p ≤ ·)).prod id * p ^ 2 < D) :
    q * s.prod id < D := by
  have hne : s.Nonempty := card_pos.mp (zero_lt_one.trans hs)
  let p := s.min' hne
  have hp : p ∈ s := min'_mem s hne
  let tail := s.erase p
  have htail : tail.card = s.card - 1 := card_erase_of_mem hp
  have hnt : tail.Nonempty := card_pos.mp (by rw [htail]; omega)
  let r := tail.min' hnt
  have hr : r ∈ tail := min'_mem tail hnt
  have hrs : r ∈ s := (mem_erase.mp hr).2
  have hpr : p < r := lt_of_le_of_ne (min'_le s r hrs) (mem_erase.mp hr).1.symm
  have hfilter : s.filter (r ≤ ·) = tail := by
    ext a
    simp only [tail, mem_filter, mem_erase]
    refine ⟨fun h => ⟨fun ha => (not_le_of_gt hpr) (ha ▸ h.2), h.1⟩, ?_⟩
    exact fun h => ⟨h.2, min'_le tail a (mem_erase.mpr h)⟩
  have h := hcube r hrs (by rwa [hfilter, htail])
  rw [hfilter] at h
  have hprod : s.prod id = p * tail.prod id := by
    conv_lhs => rw [← insert_erase hp]
    exact prod_insert (notMem_erase p s)
  have hbound : q * p ≤ r ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ((hq p hp).le.trans hpr.le) hpr.le
  rw [hprod]
  calc
    q * (p * tail.prod id) = tail.prod id * (q * p) := by ring
    _ ≤ tail.prod id * r ^ 2 := Nat.mul_le_mul_left _ hbound
    _ < D := h

/-- Every positive boundary count remains at a modulus below the original
level. At the first possible lower failure the native (w^2) margin
pays for both primes. All later failures are paid by the previously
admitted cube, without changing the smaller-prime mask. -/
theorem singletonRosserBoundary_modulus_lt {N cap rank m q : ℕ} {Q w : ℝ}
    (hm : 0 < m) (hw0 : 0 < w)
    (hw : (if Even rank then w ^ 2 else w) ≤ Q / (m : ℝ))
    (hq : q ∈ actualSmallPrimeFinset N cap w)
    {s : Finset ℕ} (hs : s ∈ singletonRosserBoundaryTerms N cap rank w (Q / (m : ℝ)) q) :
    ((m * (q * s.prod id) : ℕ) : ℝ) < Q := by
  let D := Nat.ceil (Q / (m : ℝ))
  have hqw := (mem_actualSmallPrimeFinset.mp hq).2.2.2
  have hsLt : ∀ p ∈ s, q < p := fun p hp =>
    (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)).2
  have hsW (p : ℕ) (hp : p ∈ s) : (p : ℝ) < w :=
    (mem_actualSmallPrimeFinset.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)).1).2.2.2
  have hbd : boundarySet rank D q s := (mem_filter.mp hs).2
  have h : ((q * s.prod id : ℕ) : ℝ) < Q / (m : ℝ) := by
    by_cases hr : Even rank
    · have hb : LowerRosserBoundarySet D q s := by simpa only [boundarySet, if_pos hr] using hbd
      have hwo : w ^ 2 ≤ Q / (m : ℝ) := by simpa only [if_pos hr] using hw
      by_cases hcard : s.card = 1
      · obtain ⟨p, rfl⟩ := card_eq_one.mp hcard
        simp only [prod_singleton, id_eq, Nat.cast_mul]
        have hpMem := (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 (mem_singleton_self p))).1
        have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (actualSmallPrimeFinset_prime N cap w p hpMem).pos
        calc
          (q : ℝ) * p < w * p := mul_lt_mul_of_pos_right hqw hp0
          _ < w * w := mul_lt_mul_of_pos_left (hsW p (mem_singleton_self p)) hw0
          _ ≤ _ := by simpa only [pow_two] using hwo
      · have hcard' : 1 < s.card := by
          have hodd : s.card % 2 ≠ 0 := fun h => hb.1 (Nat.even_iff.mpr h)
          omega
        apply Nat.lt_ceil.mp
        exact boundary_prod_lt_of_previous_cube hcard' hsLt Even (by
          have hodd : s.card % 2 ≠ 0 := fun h => hb.1 (Nat.even_iff.mpr h)
          exact Nat.even_iff.mpr (by omega)) hb.2.2.1
    · have hb : UpperRosserBoundarySet D q s := by simpa only [boundarySet, if_neg hr] using hbd
      have hwo : w ≤ Q / (m : ℝ) := by simpa only [if_neg hr] using hw
      by_cases hempty : s = ∅
      · subst s
        simpa only [prod_empty, mul_one] using hqw.trans_le hwo
      · have hcard' : 1 < s.card := by
          have hpos : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
          have he := Nat.even_iff.mp hb.1
          omega
        apply Nat.lt_ceil.mp
        exact boundary_prod_lt_of_previous_cube hcard' hsLt (fun n => ¬Even n) (by
          have he := Nat.even_iff.mp hb.1
          exact fun hf => by have hf' := Nat.even_iff.mp hf; omega) hb.2.2.1
  rw [Nat.cast_mul]
  exact (mul_comm _ _).trans_lt ((lt_div_iff₀ (by exact_mod_cast hm)).mp h)

/-- Boundary attachment keeps the residue reduced and every strictly
smaller sifting prime disjoint from the new physical modulus. -/
theorem singletonRosserBoundary_coprime {N cap rank m q : ℕ} {w R : ℝ}
    (hm : RoughPrimeSupportedAt w m) (hmN : m.Coprime N)
    (hq : q ∈ actualSmallPrimeFinset N cap w)
    {s : Finset ℕ} (hs : s ∈ singletonRosserBoundaryTerms N cap rank w R q) :
    (m * (q * s.prod id)).Coprime N ∧
      ∀ p ∈ (actualSmallPrimeFinset N cap w).filter (· < q), p.Coprime (m * (q * s.prod id)) := by
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  have hqN : q.Coprime N := (mem_actualSmallPrimeFinset.mp hq).2.1.coprime_iff_not_dvd.mpr
    (mem_actualSmallPrimeFinset.mp hq).2.2.1
  have hsN : (s.prod id).Coprime N := by
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    have hp' := mem_actualSmallPrimeFinset.mp (mem_filter.mp (hsub hp)).1
    exact hp'.2.1.coprime_iff_not_dvd.mpr hp'.2.2.1
  refine ⟨hmN.mul_left (hqN.mul_left hsN), ?_⟩
  intro p hp
  obtain ⟨hp, hpq⟩ := mem_filter.mp hp
  obtain ⟨_, hprime, _, hpw⟩ := mem_actualSmallPrimeFinset.mp hp
  have hpm : p.Coprime m := hprime.coprime_iff_not_dvd.mpr (fun hd =>
    (not_lt_of_ge (hm.2 p (Nat.mem_primeFactors.mpr ⟨hprime, hd, hm.1⟩))) hpw)
  have hps : p.Coprime (s.prod id) := by
    rw [Nat.coprime_prod_right_iff]
    intro a ha
    obtain ⟨ha', hqa⟩ := mem_filter.mp (hsub ha)
    exact (Nat.coprime_primes hprime (actualSmallPrimeFinset_prime N cap w a ha')).mpr
      (hpq.trans hqa).ne
  exact (hpm.mul_right ((Nat.coprime_primes hprime
    (actualSmallPrimeFinset_prime N cap w q hq)).mpr hpq.ne |>.mul_right hps))

/-- The rough row and its attached small boundary factor have disjoint
prime supports. -/
theorem singletonRosserBoundary_coprime_factor {N cap rank m q : ℕ} {w R : ℝ}
    (hm : RoughPrimeSupportedAt w m) (hq : q ∈ actualSmallPrimeFinset N cap w)
    {s : Finset ℕ} (hs : s ∈ singletonRosserBoundaryTerms N cap rank w R q) :
    m.Coprime (q * s.prod id) :=
  (coprime_boundary hm hq (mem_powerset.mp (mem_filter.mp hs).1)).1

private theorem inv_totient_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    1 / (Nat.totient (s.prod id) : ℝ) = ∏ p ∈ s, 1 / ((p : ℝ) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self p s)
    have hs' := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (s.prod id) := by
      rw [Nat.coprime_prod_right_iff]
      exact fun q hq => (Nat.coprime_primes hprime (hs' q hq)).mpr (fun he => hp (he ▸ hq))
    rw [prod_insert hp, prod_insert hp, id_eq, Nat.totient_mul hcop, Nat.cast_mul,
      Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one, ← ih hs']
    simp only [div_eq_mul_inv, one_mul, mul_one, mul_inv_rev, mul_comm]

/-- The same nonnegative boundary carrier supplies the exact uncut
centre. Each term is the smaller-cutoff Euler product divided by the
totient of precisely the corresponding attached modulus factor. -/
theorem singletonCellSmallDensity_eq_euler_add_boundaries
    (N cap rank : ℕ) (w R : ℝ) (hEven : Even N)
    (hcap : w ≤ (cap : ℝ)) (hR : 1 < R) (hw : w ≤ R) :
    let P := actualSmallPrimeFinset N cap w
    singletonCellSmallDensity N cap rank w R =
      actualSmallEulerProduct N cap w +
        (if Even rank then -1 else (1 : ℝ)) *
          ∑ q ∈ P, ∑ s ∈ singletonRosserBoundaryTerms N cap rank w R q,
            actualSmallEulerProduct N cap (q : ℝ) / (Nat.totient (q * s.prod id) : ℝ) := by
  dsimp only
  let P := actualSmallPrimeFinset N cap w
  let nu := fun p : ℕ => 1 / ((p : ℝ) - 1)
  have hD : 1 < Nat.ceil R := Nat.lt_ceil.mpr (by simpa only [Nat.cast_one] using hR)
  have hpD (p : ℕ) (hp : p ∈ P) : p < Nat.ceil R :=
    Nat.lt_ceil.mpr ((mem_actualSmallPrimeFinset.mp hp).2.2.2.trans_le hw)
  have hDset : singletonCellSmallDensity N cap rank w R = setDensity rank (Nat.ceil R) nu P := by
    by_cases hr : Even rank
    · simpa only [singletonCellSmallDensity, setDensity, if_pos hr] using
        actualSmallRosserMinusDensity_eq_setDensitySum N cap hEven w R hcap
    · simpa only [singletonCellSmallDensity, setDensity, if_neg hr] using
        actualSmallRosserPlusDensity_eq_setDensitySum N cap hEven w R hcap
  rw [hDset, setDensity_eq_euler_add_boundaries rank (Nat.ceil R) nu P hD
    (actualSmallPrimeFinset_prime N cap w) hpD]
  apply congrArg (fun x => actualSmallEulerProduct N cap w + boundarySign rank * x)
  apply sum_congr rfl
  intro q hq
  rw [mul_sum]
  apply sum_congr rfl
  intro s hs
  have hqw := (mem_actualSmallPrimeFinset.mp hq).2.2.2
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  have hp (p : ℕ) (hp : p ∈ s) := actualSmallPrimeFinset_prime N cap w p (mem_filter.mp (hsub hp)).1
  have hq' := actualSmallPrimeFinset_prime N cap w q hq
  have hcop : q.Coprime (s.prod id) := by
    rw [Nat.coprime_prod_right_iff]
    exact fun p hps => (Nat.coprime_primes hq' (hp p hps)).mpr (mem_filter.mp (hsub hps)).2.ne
  have hfilter : P.filter (· < q) = actualSmallPrimeFinset N cap (q : ℝ) := by
    ext p
    simp only [P, mem_filter, mem_actualSmallPrimeFinset, Nat.cast_lt]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.1, h.2.2.1, (Nat.cast_lt.mpr h.2.2.2).trans hqw⟩, h.2.2.2⟩⟩
  rw [hfilter, ← inv_totient_prime_product s hp, Nat.totient_mul hcop, Nat.cast_mul,
    Nat.totient_prime hq', Nat.cast_sub hq'.one_lt.le, Nat.cast_one]
  simp only [actualSmallEulerProduct, nu, div_eq_mul_inv, one_mul, mul_inv_rev]
  ring

/-- The positive counts above are exactly the two conditions on the
natural quotient: (N-mk) is prime and (k) avoids the small mask.
Both endpoints are inherited from the original prime AP count. -/
theorem singletonSiftedPrimeCount_eq_quotient (N m : ℕ) (P : Finset ℕ) (hm : 0 < m)
    (hcop : ∀ q ∈ P, q.Coprime m) :
    singletonSiftedPrimeCount N m P =
      (((range (N / m + 1)).filter (fun k =>
        (N - m * k).Prime ∧ ∀ q ∈ P, ¬q ∣ k)).card : ℝ) := by
  unfold singletonSiftedPrimeCount
  exact_mod_cast (show
    ((goldbachDivisible N m).filter (fun p => ∀ q ∈ P, ¬q ∣ N - p)).card =
      ((range (N / m + 1)).filter (fun k => (N - m * k).Prime ∧ ∀ q ∈ P, ¬q ∣ k)).card from by
    refine card_bij' (fun p _ => (N - p) / m) (fun k _ => N - m * k) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hmask⟩ := mem_filter.mp hp
      obtain ⟨hrange, hprime, hd⟩ := mem_filter.mp hP
      have hle := Nat.le_of_lt_succ (mem_range.mp hrange)
      have hprod : m * ((N - p) / m) = N - p := Nat.mul_div_cancel' hd
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr
        (Nat.div_le_div_right (Nat.sub_le _ _))), ?_, ?_⟩
      · simpa only [hprod, Nat.sub_sub_self hle] using hprime
      · intro q hq h
        apply hmask q hq
        exact hprod ▸ (h.trans (dvd_mul_left _ _))
    · intro k hk
      obtain ⟨hrange, hprime, hmask⟩ := mem_filter.mp hk
      have hprod : m * k ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ (mem_range.mp hrange))
      have hsub : N - (N - m * k) = m * k := Nat.sub_sub_self hprod
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)),
        hprime, ?_⟩, ?_⟩
      · rw [hsub]
        exact dvd_mul_right m k
      · intro q hq hd
        change q ∣ N - (N - m * k) at hd
        rw [hsub] at hd
        exact hmask q hq ((hcop q hq).dvd_of_dvd_mul_left hd)
    · intro p hp
      obtain ⟨hrange, _, hd⟩ := mem_filter.mp (mem_filter.mp hp).1
      rw [Nat.mul_div_cancel' hd, Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hrange))]
    · intro k hk
      have hprod : m * k ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))
      rw [Nat.sub_sub_self hprod, Nat.mul_div_cancel_left k hm])

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
