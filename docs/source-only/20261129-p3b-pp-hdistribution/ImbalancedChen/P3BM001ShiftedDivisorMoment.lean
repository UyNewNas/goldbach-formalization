import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeDeltaOriginal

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
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have h2 : (∑ k ∈ Ioc 0 L, (k.divisors.card : ℝ)^2) ≤ (L : ℝ) * (1 + Real.log L)^3 := by
    simpa only [Nat.floor_natCast, fouvryTau_two, Nat.reducePow, Nat.reduceSub] using
      (sum_fouvryTau_pow_le_real (k := 2) (by decide : 1 ≤ (2 : ℕ)) 2 hLr)
  have hfirst :
      (∑ k ∈ Ioc 0 L, ((k * p).divisors.card : ℝ)^2) ≤ (L : ℝ) * (4 * (1 + Real.log L)^3) := by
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
  have himage : (Ioc 0 N).filter (fun v => p ∣ v) =
      (Ioc 0 L).image (fun k => k * p) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv, k, rfl⟩ := mem_filter.mp hv
      obtain ⟨hpk, hpkN⟩ := mem_Ioc.mp hv
      refine mem_image.mpr ⟨k, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hpk, ?_⟩, mul_comm k p⟩
      exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [Nat.mul_comm] using hpkN)
    · intro hv
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
      obtain ⟨hk0, hkL⟩ := mem_Ioc.mp hk
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hk0 hp.pos, ?_⟩, dvd_mul_left p k⟩
      exact (Nat.le_div_iff_mul_le hp.pos).mp hkL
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

end
end ImbalancedChen.Part3.M001
