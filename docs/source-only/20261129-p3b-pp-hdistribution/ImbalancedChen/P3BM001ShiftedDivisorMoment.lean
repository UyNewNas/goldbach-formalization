import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeDeltaOriginal
import ImbalancedChen.P3BM001ExactProductPayment

/-!
The elementary progression count for the shifted divisor moment in
`ana:cross`. With a nonzero signed shift modulo a prime `p`, every divisor
of `|a - kp|` is coprime to `p`. The short-divisor majorant is summed
using the exact product progression for each short divisor.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators

private theorem prime_not_dvd_shift_of_not_dvd
    {p : ℕ} {a : ℤ} (hpa : ¬p ∣ a.natAbs) (k : ℕ) :
    ¬p ∣ (a - (k : ℤ) * p).natAbs := by
  intro hd
  have hdiv : (p : ℤ) ∣ a - (k : ℤ) * p := Int.natCast_dvd.mpr hd
  have hmul : (p : ℤ) ∣ (k : ℤ) * p := dvd_mul_left _ _
  apply hpa
  apply Int.natCast_dvd.mp
  simpa only [sub_add_cancel] using dvd_add hdiv hmul

private theorem card_shiftDivisor_fibre_le
    (L : ℕ) {p d : ℕ} (hp : p.Prime) {a : ℤ} (hpa : ¬p ∣ a.natAbs) :
    ((Ioc 0 L).filter (fun k : ℕ => d ∣ (a - (k : ℤ) * p).natAbs)).card ≤
      L / d + 1 := by
  by_cases hcop : p.Coprime d
  · refine (card_le_card ?_).trans (card_product_modEq_le L d p a hcop)
    intro k hk
    obtain ⟨hk, hd⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le k, (mem_Ioc.mp hk).2⟩, ?_⟩
    exact Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hd)
  · have hz : ((Ioc 0 L).filter (fun k : ℕ => d ∣ (a - (k : ℤ) * p).natAbs)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hd := (mem_filter.mp hk).2
      exact hcop (hp.coprime_iff_not_dvd.mpr fun hpd =>
        prime_not_dvd_shift_of_not_dvd hpa k (hpd.trans hd))
    rw [hz, card_empty]
    exact Nat.zero_le _

/-- Transfer any pointwise short-divisor majorant to the signed physical
progression. Here `L` is the actual maximum cofactor, so taking
`L = N / p` retains the (N/p) saving. -/
theorem shiftedDivisorMoment_le_of_short_divisors
    {p T L : ℕ} (hp : p.Prime) (hTL : T ≤ L)
    {a : ℤ} (hpa : ¬p ∣ a.natAbs) (r A : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hshort : ∀ k ∈ Ioc 0 L, (((a - (k : ℤ) * p).natAbs.divisors.card : ℕ) : ℝ)^r ≤
      C * ∑ d ∈ Ioc 0 T, if d ∣ (a - (k : ℤ) * p).natAbs then (fouvryTau A d : ℝ) else 0) :
    (∑ k ∈ Ioc 0 L, (((a - (k : ℤ) * p).natAbs.divisors.card : ℕ) : ℝ)^r) ≤
      C * (2 * L) * (1 + Real.log T)^A := by
  have hrow (d : ℕ) (hd : d ∈ Ioc 0 T) :
      (∑ k ∈ Ioc 0 L, if d ∣ (a - (k : ℤ) * p).natAbs then (fouvryTau A d : ℝ) else 0) ≤
        (2 * (L : ℝ)) * ((fouvryTau A d : ℝ) / d) := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hdL : (d : ℝ) ≤ L := by exact_mod_cast (mem_Ioc.mp hd).2.trans hTL
    have hcount : (((Ioc 0 L).filter
        (fun k : ℕ => d ∣ (a - (k : ℤ) * p).natAbs)).card : ℝ) ≤ 2 * (L : ℝ) / d := by
      calc
        _ ≤ ((L / d + 1 : ℕ) : ℝ) := by
          exact_mod_cast card_shiftDivisor_fibre_le L (d := d) hp hpa
        _ ≤ (L : ℝ) / d + 1 := by
          simp only [Nat.cast_add, Nat.cast_one]
          have hdiv : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / d := Nat.cast_div_le
          linarith
        _ ≤ _ := by
          have h : (1 : ℝ) ≤ (L : ℝ) / d :=
            (le_div_iff₀ hd0).mpr (by simpa only [one_mul] using hdL)
          rw [mul_div_assoc]
          linarith
    calc
      _ = (((Ioc 0 L).filter (fun k : ℕ => d ∣ (a - (k : ℤ) * p).natAbs)).card : ℝ) *
          (fouvryTau A d : ℝ) := by
        rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (L : ℝ) / d) * (fouvryTau A d : ℝ) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ Ioc 0 L, C *
        ∑ d ∈ Ioc 0 T, if d ∣ (a - (k : ℤ) * p).natAbs then (fouvryTau A d : ℝ) else 0 :=
      sum_le_sum hshort
    _ = C * ∑ d ∈ Ioc 0 T,
        ∑ k ∈ Ioc 0 L, if d ∣ (a - (k : ℤ) * p).natAbs then (fouvryTau A d : ℝ) else 0 := by
      rw [← mul_sum, sum_comm]
    _ ≤ C * ∑ d ∈ Ioc 0 T, (2 * (L : ℝ)) * ((fouvryTau A d : ℝ) / d) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hrow) hC
    _ = (C * (2 * (L : ℝ))) * ∑ d ∈ Ioc 0 T, (fouvryTau A d : ℝ) / d := by
      rw [← mul_sum, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_fouvryTau_div_le A T) (by positivity)

private theorem shiftDivisor_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

private theorem shiftDivisor_card_pos {a : ℕ} (h : 0 < a) :
    0 < a.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd a, h.ne'⟩⟩

private theorem shiftDivisor_card_prime {p : ℕ} (hp : p.Prime) :
    p.divisors.card = 2 := by
  have h := fouvryTau_prime_pow hp 2 1
  simpa [fouvryTau_two] using h

private theorem shortDivisor_witness_list (B : ℕ) (hB : 1 < B)
    (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (a k : ℕ)
    (ha : 1 ≤ a) (haB : a ≤ B) (hk : a * ps.prod ≤ B^k) :
    ∃ d, 0 < d ∧ d ∣ a * ps.prod ∧ d ≤ B^2 ∧
      (a * ps.prod).divisors.card ≤ (2 * d.divisors.card)^(k + 1) := by
  have hBB : B ≤ B^2 := by
    rw [pow_two]
    simpa only [mul_one] using Nat.mul_le_mul_left B (show 1 ≤ B by omega)
  induction ps generalizing a k with
  | nil =>
      simp only [List.prod_nil, mul_one]
      refine ⟨a, ha, dvd_refl a, haB.trans hBB, ?_⟩
      have hTau := shiftDivisor_card_pos (show 0 < a from ha)
      calc
        a.divisors.card ≤ 2 * a.divisors.card := by omega
        _ = (2 * a.divisors.card)^1 := by rw [pow_one]
        _ ≤ (2 * a.divisors.card)^(k + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
  | cons p ps ih =>
      have hp := hpr p List.mem_cons_self
      have htail (q : ℕ) (hq : q ∈ ps) : q.Prime := hpr q (List.mem_cons_of_mem p hq)
      have hpspos : 0 < ps.prod := List.prod_pos (fun q hq => (htail q hq).pos)
      simp only [List.prod_cons, ← mul_assoc] at hk ⊢
      by_cases hsmall : a * p ≤ B
      · exact ih htail (a * p) k (Nat.mul_pos ha hp.pos) hsmall hk
      have hlarge : B ≤ a * p := le_of_lt (lt_of_not_ge hsmall)
      cases k with
      | zero =>
          have hhead : a * p ≤ (a * p) * ps.prod := by
            simpa only [mul_one] using Nat.mul_le_mul_left (a * p) (show 1 ≤ ps.prod from hpspos)
          rw [pow_zero] at hk
          omega
      | succ k =>
          have hcapTail : 1 * ps.prod ≤ B^k := by
            rw [one_mul]
            by_contra! h
            have hhigh := Nat.mul_lt_mul_of_pos_left h (show 0 < B by omega)
            have hlow := (Nat.mul_le_mul_right ps.prod hlarge).trans hk
            rw [pow_succ'] at hlow
            exact (not_lt_of_ge hlow) hhigh
          obtain ⟨dt, hdt0, hdtv, hdtB, hdtTau⟩ :=
            ih htail 1 k (by omega) (by omega) hcapTail
          simp only [one_mul] at hdtv hdtTau
          obtain ⟨dh, hdh0, hdhv, hdhB, hdhTau⟩ :
              ∃ d, 0 < d ∧ d ∣ a * p ∧ d ≤ B^2 ∧
                (a * p).divisors.card ≤ 2 * d.divisors.card := by
            by_cases hpB : p ≤ B
            · refine ⟨a * p, Nat.mul_pos ha hp.pos, dvd_refl _, ?_, by omega⟩
              simpa only [pow_two] using Nat.mul_le_mul haB hpB
            · refine ⟨a, ha, dvd_mul_right _ _, haB.trans hBB, ?_⟩
              simpa only [shiftDivisor_card_prime hp, Nat.mul_comm] using shiftDivisor_card_mul_le a p
          have hBoth (d : ℕ) (hh : dh.divisors.card ≤ d.divisors.card)
              (ht : dt.divisors.card ≤ d.divisors.card) :
              (a * p * ps.prod).divisors.card ≤ (2 * d.divisors.card)^(k + 1 + 1) := by
            calc
              _ ≤ (a * p).divisors.card * ps.prod.divisors.card :=
                shiftDivisor_card_mul_le (a * p) ps.prod
              _ ≤ (2 * d.divisors.card) * (2 * d.divisors.card)^(k + 1) :=
                Nat.mul_le_mul (hdhTau.trans (Nat.mul_le_mul_left 2 hh))
                  (hdtTau.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ht) _))
              _ = _ := (pow_succ' _ _).symm
          by_cases hcmp : dh.divisors.card ≤ dt.divisors.card
          · exact ⟨dt, hdt0, hdtv.trans (dvd_mul_left _ _), hdtB, hBoth dt hcmp le_rfl⟩
          · exact ⟨dh, hdh0, hdhv.trans (dvd_mul_right _ _), hdhB,
              hBoth dh le_rfl (le_of_not_ge hcmp)⟩

/-- A positive integer at most `B^k` has a short divisor majorant.
The proof groups its prime list up to the integer cutoff and charges each
prime above the cutoff by its two divisors. -/
theorem divisorMoment_le_short_divisors
    {B k N : ℕ} (hB : 1 < B) (hN : 0 < N) (hcap : N ≤ B^k) (r : ℕ) :
    (N.divisors.card : ℝ)^r ≤ (2 : ℝ)^((k + 1) * r) *
      ∑ d ∈ Ioc 0 (B^2), if d ∣ N then (fouvryTau (2^((k + 1) * r)) d : ℝ) else 0 := by
  have hpr : ∀ p ∈ N.primeFactorsList, p.Prime := fun _ => Nat.prime_of_mem_primeFactorsList
  have hprod : 1 * N.primeFactorsList.prod = N := by rw [one_mul, Nat.prod_primeFactorsList hN.ne']
  obtain ⟨d, hd0, hdv, hdB, hdTau⟩ :=
    shortDivisor_witness_list B hB N.primeFactorsList hpr 1 k le_rfl (by omega)
      (hprod.symm ▸ hcap)
  rw [hprod] at hdv hdTau
  let m := (k + 1) * r
  have hcard : (d.divisors.card : ℝ)^m ≤ (fouvryTau (2^m) d : ℝ) := by
    exact_mod_cast (by simpa only [fouvryTau_two] using fouvryTau_pow_le 2 m hd0.ne')
  calc
    _ ≤ ((2 : ℝ) * d.divisors.card)^m := by
      rw [show m = (k + 1) * r from rfl, pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdTau) r
    _ = (2 : ℝ)^m * (d.divisors.card : ℝ)^m := by rw [mul_pow]
    _ ≤ (2 : ℝ)^m * (fouvryTau (2^m) d : ℝ) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsingle := single_le_sum (s := Ioc 0 (B^2))
        (f := fun t : ℕ => if t ∣ N then (fouvryTau (2^m) t : ℝ) else 0)
        (fun t _ => by split_ifs <;> positivity) (mem_Ioc.mpr ⟨hd0, hdB⟩)
      simpa only [if_pos hdv] using hsingle

/-- The signed progression divisor moment with the elementary short-divisor
bound instantiated at the actual shift. The size hypothesis on the
nonzero shifts is the only upper endpoint condition. -/
theorem shiftedDivisorMoment_coprimeProgression_le
    {p B K L : ℕ} (hp : p.Prime) (hB : 1 < B) (hBL : B^2 ≤ L)
    {a : ℤ} (hpa : ¬p ∣ a.natAbs)
    (hsize : ∀ k ∈ Ioc 0 L, (a - (k : ℤ) * p).natAbs ≤ B^K) (r : ℕ) :
    (∑ k ∈ Ioc 0 L, ((a - (k : ℤ) * p).natAbs.divisors.card : ℝ)^r) ≤
      (2 : ℝ)^((K + 1) * r) * (2 * L) * (1 + Real.log ((B^2 : ℕ) : ℝ))^(2^((K+1)*r) : ℕ) := by
  apply shiftedDivisorMoment_le_of_short_divisors hp hBL hpa r _ _ (by positivity)
  intro k hk
  have hpnd := prime_not_dvd_shift_of_not_dvd hpa k
  have hpos : 0 < (a - (k : ℤ) * p).natAbs := by
    apply Nat.pos_of_ne_zero
    intro he
    apply hpnd
    rw [he]
    exact dvd_zero p
  exact divisorMoment_le_short_divisors hB hpos (hsize k hk) r

private theorem divisorSquareMoment_primeMultiples_le
    {p L : ℕ} (hp : p.Prime) (hL : 1 ≤ L) :
    (∑ k ∈ Ioc 0 L, ((k * p).divisors.card : ℝ)^2) ≤
      (L : ℝ) * (4 * (1 + Real.log L)^3) := by
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have h2 : (∑ k ∈ Ioc 0 L, (k.divisors.card : ℝ)^2) ≤ (L : ℝ) * (1 + Real.log L)^3 := by
    simpa only [Nat.floor_natCast, fouvryTau_two, Nat.reducePow, Nat.reduceSub] using
      (sum_fouvryTau_pow_le_real (k := 2) (by decide : 1 ≤ (2 : ℕ)) 2 hLr)
  calc
    _ ≤ ∑ k ∈ Ioc 0 L, (4 : ℝ) * (k.divisors.card : ℝ)^2 := by
      apply sum_le_sum
      intro k _
      have hk := shiftDivisor_card_mul_le k p
      rw [shiftDivisor_card_prime hp] at hk
      calc
        _ ≤ ((k.divisors.card : ℝ) * 2)^2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk) 2
        _ = _ := by ring
    _ = 4 * (∑ k ∈ Ioc 0 L, (k.divisors.card : ℝ)^2) := (mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring)

/-- The mixed divisor moment on the same progression also keeps exactly
one cofactor-length factor. The unshifted square uses the prime factor
`p`, while the shifted square uses the short-divisor bound above. -/
theorem mixedShiftedDivisorMoment_coprimeProgression_le
    {p B K L : ℕ} (hp : p.Prime) (hB : 1 < B) (hBL : B^2 ≤ L)
    {a : ℤ} (hpa : ¬p ∣ a.natAbs)
    (hsize : ∀ k ∈ Ioc 0 L, (a - (k : ℤ) * p).natAbs ≤ B^K) (r : ℕ) :
    (∑ k ∈ Ioc 0 L, ((k * p).divisors.card : ℝ) *
        ((a - (k : ℤ) * p).natAbs.divisors.card : ℝ)^r) ≤
      (L : ℝ) * (Real.sqrt (4 * (1 + Real.log L)^3) *
        Real.sqrt ((2 : ℝ)^((K + 1) * (2 * r)) * 2 *
          (1 + Real.log ((B^2 : ℕ) : ℝ))^(2^((K+1)*(2*r)) : ℕ))) := by
  have hL : 1 ≤ L := by
    exact (by positivity : 0 < B^2).trans_le hBL
  have hfirst := divisorSquareMoment_primeMultiples_le hp hL
  have hsecond :
      (∑ k ∈ Ioc 0 L, (((a - (k : ℤ) * p).natAbs.divisors.card : ℝ)^r)^2) ≤
        (L : ℝ) * ((2 : ℝ)^((K + 1) * (2 * r)) * 2 *
          (1 + Real.log ((B^2 : ℕ) : ℝ))^(2^((K+1)*(2*r)) : ℕ)) := by
    simp_rw [← pow_mul, Nat.mul_comm r 2]
    exact (shiftedDivisorMoment_coprimeProgression_le hp hB hBL hpa hsize (2 * r)).trans_eq
      (by ring)
  let F := 4 * (1 + Real.log L)^3
  let G := (2 : ℝ)^((K + 1) * (2 * r)) * 2 *
    (1 + Real.log ((B^2 : ℕ) : ℝ))^(2^((K+1)*(2*r)) : ℕ)
  calc
    _ ≤ Real.sqrt (∑ k ∈ Ioc 0 L, ((k * p).divisors.card : ℝ)^2) *
        Real.sqrt (∑ k ∈ Ioc 0 L, (((a - (k : ℤ) * p).natAbs.divisors.card : ℝ)^r)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt ((L : ℝ) * F) * Real.sqrt ((L : ℝ) * G) :=
      mul_le_mul (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hsecond)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (L : ℝ) * (Real.sqrt F * Real.sqrt G) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg L), Real.sqrt_mul (Nat.cast_nonneg L)]
      calc
        _ = (Real.sqrt L * Real.sqrt L) * (Real.sqrt F * Real.sqrt G) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg L)]

private theorem positiveMultiples_eq_cofactor_image (N : ℕ) {p : ℕ} (hp : 0 < p) :
    (Ioc 0 N).filter (fun v => p ∣ v) = (Ioc 0 (N / p)).image (fun k => k * p) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hv, k, rfl⟩ := mem_filter.mp hv
    obtain ⟨hpk, hpkN⟩ := mem_Ioc.mp hv
    refine mem_image.mpr ⟨k, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hpk, ?_⟩, mul_comm k p⟩
    exact (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using hpkN)
  · intro hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    obtain ⟨hk0, hkL⟩ := mem_Ioc.mp hk
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hk0 hp, ?_⟩, dvd_mul_left p k⟩
    exact (Nat.le_div_iff_mul_le hp).mp hkL

/-- The mixed moment on the original positive (v)-carrier. Reindexing
uses exactly (v=kp) and produces the real factor (N/p). The off-diagonal
exclusion is automatic because (p) does not divide the signed shift. -/
theorem mixedShiftedDivisorMoment_multiples_le
    {p B K N : ℕ} (hp : p.Prime) (hB : 1 < B) (hBN : B^2 ≤ N / p)
    {a : ℤ} (hpa : ¬p ∣ a.natAbs)
    (hsize : ∀ v ∈ (Ioc 0 N).filter (fun v => p ∣ v), (a - (v : ℤ)).natAbs ≤ B^K)
    (r : ℕ) :
    (∑ v ∈ (Ioc 0 N).filter (fun v => p ∣ v),
        (v.divisors.card : ℝ) * ((a - (v : ℤ)).natAbs.divisors.card : ℝ)^r) ≤
      ((N : ℝ) / p) * (Real.sqrt (4 * (1 + Real.log ((N / p : ℕ) : ℝ))^3) *
        Real.sqrt ((2 : ℝ)^((K + 1) * (2 * r)) * 2 *
          (1 + Real.log ((B^2 : ℕ) : ℝ))^(2^((K+1)*(2*r)) : ℕ))) := by
  let L := N / p
  have himage := positiveMultiples_eq_cofactor_image N hp.pos
  have hsize' (k : ℕ) (hk : k ∈ Ioc 0 L) :
      (a - (k : ℤ) * p).natAbs ≤ B^K := by
    have hmem : k * p ∈ (Ioc 0 N).filter (fun v => p ∣ v) := by
      rw [himage]
      exact mem_image_of_mem _ hk
    simpa only [Nat.cast_mul] using hsize (k * p) hmem
  rw [himage, sum_image]
  · simp only [Nat.cast_mul]
    refine (mixedShiftedDivisorMoment_coprimeProgression_le hp hB hBN hpa hsize' r).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_div_le : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · intro k _ l _ he
    exact Nat.eq_of_mul_eq_mul_right hp.pos he

/-- Uniform logarithmic control of the actual mixed shifted moment for
prime multiples in the product window. The logarithmic order and threshold
are fixed before the prime and signed residue are chosen. -/
theorem eventually_mixedShiftedDivisorMoment_multiples_le
    {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (kappa : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ,
      ∀ᶠ x : ℝ in Filter.atTop, ∀ (p : ℕ) (a : ℤ),
        p.Prime → (p : ℝ) ≤ x^(1-delta) → ¬p ∣ a.natAbs →
        (a.natAbs : ℝ) ≤ x^kappa →
        (∑ v ∈ (Ioc 0 ⌊5*x⌋₊).filter (fun v => p ∣ v),
          (v.divisors.card : ℝ) * ((a - (v : ℤ)).natAbs.divisors.card : ℝ)^r) ≤
          C * (x / p) * (Real.log x)^A := by
  let eps : ℝ := delta / 8
  let M : ℝ := max 1 kappa
  let K : ℕ := ⌈(1 + M) / eps⌉₊
  let m : ℕ := (K+1)*(2*r)
  let E : ℕ := 2^m
  let D : ℝ := (2 : ℝ)^m * 2
  let C : ℝ := 5 * (4*(2+Real.log 5)^3) * (D * (2 : ℝ)^E)
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hK : 1 + M ≤ eps * (K : ℝ) := by
    have h := Nat.le_ceil ((1+M) / eps)
    simpa only [K, mul_comm] using (div_le_iff₀ heps).mp h
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMk : kappa ≤ M := le_max_right _ _
  have hlog5 : 0 ≤ Real.log (5 : ℝ) := Real.log_nonneg (by norm_num)
  have hD1 : 1 ≤ D := by
    dsimp only [D]
    exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) (by norm_num))
  refine ⟨C, by dsimp only [C]; positivity, 3+E, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max (6 : ℝ) (Real.exp 1)),
    (tendsto_rpow_atTop heps).eventually_ge_atTop (2 : ℝ)]
    with x hx hu
  intro p a hp hpSize hpa haSize
  let H : ℕ := ⌊x^(2*eps)⌋₊
  let N : ℕ := ⌊5*x⌋₊
  let L : ℕ := N / p
  have hx6 : 6 ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hxp : x^(2*eps) = (x^eps)^2 := by
    rw [mul_comm 2 eps, Real.rpow_mul hx0.le, Real.rpow_two]
  have hHlo : x^eps ≤ (H : ℝ) := by
    have hf := Nat.lt_floor_add_one (x^(2*eps))
    change x^eps ≤ (⌊x^(2*eps)⌋₊ : ℝ)
    rw [hxp] at hf
    rw [hxp]
    nlinarith [(mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ x^eps by positivity))]
  have hHhi : (H : ℝ) ≤ x^(2*eps) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hH1 : 1 < H := by exact_mod_cast (show (1:ℝ) < H by linarith [hHlo, hu])
  have hH2 : ((H^2 : ℕ) : ℝ) ≤ x^(4*eps) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (x^(2*eps))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHhi 2
      _ = _ := by
        rw [← Real.rpow_two, ← Real.rpow_mul hx0.le]
        congr 1
        ring
  have hNlo : x ≤ (N : ℝ) := by
    have h := Nat.lt_floor_add_one (5*x)
    change x ≤ (⌊5*x⌋₊ : ℝ)
    linarith
  have hNhi : (N : ℝ) ≤ 5*x := Nat.floor_le (by positivity)
  have hHL : H^2 ≤ L := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    have h : ((H^2*p : ℕ) : ℝ) ≤ N := by
      rw [Nat.cast_mul]
      calc
        _ ≤ x^(4*eps) * x^(1-delta) :=
          mul_le_mul hH2 hpSize (Nat.cast_nonneg _) (by positivity)
        _ = x^(1-delta/2) := by
          rw [← Real.rpow_add hx0]
          congr 1
          dsimp only [eps]
          ring
        _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
        _ ≤ _ := hNlo
    exact_mod_cast h
  have hL1 : 1 ≤ (L : ℝ) := by
    exact_mod_cast (show 1 ≤ L from (by positivity : 0 < H^2).trans_le hHL)
  have hH21 : 1 ≤ ((H^2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < H^2 by positivity)
  have hSize (v : ℕ) (hv : v ∈ (Ioc 0 N).filter (fun v => p ∣ v)) :
      (a - (v : ℤ)).natAbs ≤ H^K := by
    have hvX : (v : ℝ) ≤ 5*x :=
      (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hv).1).2 : (v : ℝ) ≤ N).trans hNhi
    have hshift : ((a - (v : ℤ)).natAbs : ℝ) ≤ (a.natAbs : ℝ) + v := by
      exact_mod_cast (by
        simpa only [sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_natCast] using
          (Int.natAbs_add_le a (-(v : ℤ))))
    have hxM : x ≤ x^M := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hM1
    have h : ((a - (v : ℤ)).natAbs : ℝ) ≤ ((H^K : ℕ) : ℝ) := by
      calc
        _ ≤ (a.natAbs : ℝ) + v := hshift
        _ ≤ x^M + 5*x := add_le_add
          (haSize.trans (Real.rpow_le_rpow_of_exponent_le hx1 hMk)) hvX
        _ ≤ 6*x^M := by linarith [hxM]
        _ ≤ x * x^M := mul_le_mul_of_nonneg_right hx6 (by positivity)
        _ = x^(1+M) := by rw [Real.rpow_add hx0, Real.rpow_one]
        _ ≤ x^(eps*(K : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 hK
        _ = (x^eps)^K := by rw [Real.rpow_mul hx0.le, Real.rpow_natCast]
        _ ≤ _ := by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hHlo _
    exact_mod_cast h
  have hLcap : (L : ℝ) ≤ 5*x :=
    (show (L : ℝ) ≤ N by exact_mod_cast Nat.div_le_self N p).trans hNhi
  have hH2cap : ((H^2 : ℕ) : ℝ) ≤ x := by
    refine hH2.trans ?_
    have h : x^(4*eps) ≤ x^(1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [eps]; linarith)
    simpa only [Real.rpow_one] using h
  have hLogL : 1 + Real.log L ≤ (2 + Real.log 5) * Real.log x := by
    have h := Real.log_le_log (zero_lt_one.trans_le hL1) hLcap
    rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) hx0.ne'] at h
    have hmul := le_mul_of_one_le_right (show 0 ≤ 1 + Real.log (5:ℝ) by linarith) hxlog
    linarith
  have hLogH : 1 + Real.log ((H^2 : ℕ) : ℝ) ≤ 2 * Real.log x := by
    have h := Real.log_le_log (zero_lt_one.trans_le hH21) hH2cap
    linarith
  have hLogL0 : 0 ≤ 1 + Real.log L := by
    linarith [Real.log_nonneg hL1]
  have hLogH0 : 0 ≤ 1 + Real.log ((H^2 : ℕ) : ℝ) := by
    linarith [Real.log_nonneg hH21]
  let F : ℝ := 4*(1+Real.log L)^3
  let G : ℝ := D*(1+Real.log ((H^2 : ℕ) : ℝ))^E
  have hF1 : 1 ≤ F := by
    dsimp only [F]
    exact (one_le_pow₀ (by linarith [Real.log_nonneg hL1] : 1 ≤ 1 + Real.log L)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hG1 : 1 ≤ G := by
    have hgpow : 1 ≤ (1+Real.log ((H^2 : ℕ) : ℝ))^E :=
      one_le_pow₀ (by linarith [Real.log_nonneg hH21])
    exact hD1.trans (le_mul_of_one_le_right (by positivity) hgpow)
  have hF : F ≤ (4*(2+Real.log 5)^3) * (Real.log x)^3 := by
    calc
      _ ≤ 4 * (((2+Real.log 5)*Real.log x)^3) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLogL0 hLogL 3) (by norm_num)
      _ = _ := by rw [mul_pow, ← mul_assoc]
  have hG : G ≤ (D*(2:ℝ)^E) * (Real.log x)^E := by
    calc
      _ ≤ D * ((2*Real.log x)^E) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLogH0 hLogH E) (by positivity)
      _ = _ := by rw [mul_pow, ← mul_assoc]
  have hCofactor : (N : ℝ) / p ≤ 5*x / p := by
    exact div_le_div_of_nonneg_right hNhi (Nat.cast_nonneg _)
  have hFinite := mixedShiftedDivisorMoment_multiples_le hp hH1 hHL hpa hSize r
  calc
    _ ≤ (N : ℝ) / p * (Real.sqrt F * Real.sqrt G) := hFinite
    _ ≤ (N : ℝ) / p * (F * G) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_self_iff.mpr (Or.inr hF1))
          (Real.sqrt_le_self_iff.mpr (Or.inr hG1)) (by positivity) (by linarith))
        (by positivity)
    _ ≤ (5*x/p) * (((4*(2+Real.log 5)^3)*(Real.log x)^3) *
        ((D*(2:ℝ)^E)*(Real.log x)^E)) :=
      mul_le_mul hCofactor
        (mul_le_mul hF hG (by linarith) (by positivity))
        (by positivity) (by positivity)
    _ = C * (x/p) * (Real.log x)^(3+E) := by
      rw [pow_add]
      dsimp only [C]
      ring

/-- Actual occupied dyadic labels supply the cutoff and coprimality
for the shifted-divisor moment. The divisor order, logarithmic exponent and
eventual threshold precede all admissible atoms and labels. -/
theorem eventually_actual_cross_mixedShiftedDivisorMoment_le
    (sigma kappa : ℝ) (hsigma : 0 < sigma) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, ∃ x0 : ℝ, 1 < x0 ∧
      ∀ (B : ℕ) (c0 : ℝ) (a : MediumAtom),
        MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale →
        ∀ j k d s p : ℕ, d ∈ dyadicCarrier j → s ∈ dyadicCarrier k →
          actualDispersionLambda a d s ≠ 0 → p.Prime → p ∣ s →
          (∑ v ∈ (Ioc 0 ⌊5*a.scale⌋₊).filter (fun v => p ∣ v),
            (v.divisors.card : ℝ) * ((a.residue - (v : ℤ)).natAbs.divisors.card : ℝ)^r) ≤
            C * (a.scale / p) * (Real.log a.scale)^A := by
  let delta : ℝ := min sigma (1/2)
  have hdelta : 0 < delta := lt_min hsigma (by norm_num)
  have hdeltaσ : delta ≤ sigma := min_le_left _ _
  have hdelta1 : delta ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hgap : 0 < 9*sigma - delta := by linarith
  obtain ⟨C, hC, A, hmixed⟩ :=
    eventually_mixedShiftedDivisorMoment_multiples_le hdelta hdelta1 (1 + kappa) r
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp
    (hmixed.and ((tendsto_rpow_atTop hgap).eventually_ge_atTop (8 : ℝ)))
  refine ⟨C, hC, A, max 2 x0, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro B c0 a hAdm hx j k d s p hd hs hactive hp hps
  have hx2 : 2 ≤ a.scale := (le_max_left _ _).trans hx
  have hx0' : 0 < a.scale := by linarith
  have hbounds := hx0 a.scale ((le_max_right _ _).trans hx)
  have hadm := hAdm
  obtain ⟨_, _, hQ1, hQ2, hQ3, _, _, hres, _⟩ := hAdm
  obtain ⟨_, hT⟩ := actualBlock_scale_bounds a _ _ j k hQ2 hQ3
    ⟨d, hd, s, hs, hactive⟩
  have hsT : (s : ℝ) ≤ 2 * (2 : ℝ)^k := by
    simpa only [pow_succ, mul_comm] using (dyadicCarrier_real_bounds hs).2.le
  have hQ23 : a.Q2 * a.Q3 ≤ a.scale^(1-9*sigma) := by
    calc
      _ ≤ a.Q1 * (a.Q2*a.Q3) := le_mul_of_one_le_left (by positivity) hQ1
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mediumAdmissible_factorProduct_le_scale_pow a hadm
  have hpSize : (p : ℝ) ≤ a.scale^(1-delta) := by
    calc
      _ ≤ (s : ℝ) := by exact_mod_cast Nat.le_of_dvd (dyadicCarrier_pos hs) hps
      _ ≤ 2 * (2 : ℝ)^k := hsT
      _ ≤ 2 * (4*a.Q2*a.Q3) := mul_le_mul_of_nonneg_left hT (by norm_num)
      _ = 8 * (a.Q2*a.Q3) := by ring
      _ ≤ 8 * a.scale^(1-9*sigma) := mul_le_mul_of_nonneg_left hQ23 (by norm_num)
      _ ≤ a.scale^(9*sigma-delta) * a.scale^(1-9*sigma) :=
        mul_le_mul_of_nonneg_right hbounds.2 (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0']; congr 1; ring
  have hdr : (d*s).Coprime a.residue.natAbs :=
    mediumAdmissible_literalLambda_coprime hadm _ _ _ _ d s hactive
  have hpa : ¬p ∣ a.residue.natAbs :=
    hp.coprime_iff_not_dvd.mp (hdr.of_dvd_left (hps.trans (dvd_mul_left s d)))
  exact hbounds.1 p a.residue hp hpSize hpa hres

/-- The right rough slot with \(p\mid s\) contributes one more reciprocal
prime factor on its original dyadic carrier. -/
theorem dyadicDivisorSquareMoment_multiples_le (k p : ℕ) (hp : p.Prime) :
    (∑ s ∈ (dyadicCarrier k).filter (fun s => p ∣ s), (s.divisors.card : ℝ)^2) ≤
      8 * (2 : ℝ)^k / p * (1 + Real.log (2 * (2 : ℝ)^k))^3 := by
  let N : ℕ := 2^(k+1)
  let L : ℕ := N / p
  have hNreal : (N : ℝ) = 2 * (2 : ℝ)^k := by
    dsimp only [N]
    push_cast
    rw [pow_succ]
    ring
  have hsub : (dyadicCarrier k).filter (fun s => p ∣ s) ⊆
      (Ioc 0 N).filter (fun s => p ∣ s) := by
    intro s hs
    obtain ⟨hsk, hps⟩ := mem_filter.mp hs
    exact mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨dyadicCarrier_pos hsk, (mem_Ico.mp hsk).2.le⟩, hps⟩
  have hReindex :
      (∑ s ∈ (Ioc 0 N).filter (fun s => p ∣ s), (s.divisors.card : ℝ)^2) =
        ∑ v ∈ Ioc 0 L, ((v*p).divisors.card : ℝ)^2 := by
    rw [positiveMultiples_eq_cofactor_image N hp.pos, sum_image]
    intro v _ w _ h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [hReindex]
  by_cases hL : L = 0
  · simp only [hL, Ioc_self, sum_empty]
    have hlog : 0 ≤ Real.log (2*(2:ℝ)^k) :=
      Real.log_nonneg (by have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k); linarith)
    positivity
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL
  have hL1r : 1 ≤ (L : ℝ) := by exact_mod_cast hL1
  have hLcap : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N p
  have hH : 1 + Real.log L ≤ 1 + Real.log N := by
    linarith [Real.log_le_log (zero_lt_one.trans_le hL1r) hLcap]
  have hH0 : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL1r]
  calc
    _ ≤ (L : ℝ) * (4 * (1 + Real.log L)^3) :=
      divisorSquareMoment_primeMultiples_le hp hL1
    _ ≤ ((N : ℝ) / p) * (4 * (1 + Real.log N)^3) :=
      mul_le_mul Nat.cast_div_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by rw [hNreal]; ring

end
end ImbalancedChen.Part3.M001
