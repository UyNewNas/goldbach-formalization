import ImbalancedChen.P5U6ManuscriptPairMean
import ImbalancedChen.P2SeedOmegaGlobalEnvelope
import ImbalancedChen.P2MarkedSourceRankCore
import ImbalancedChen.Part3DistributionTargets
import MathlibNt.SieveTheory.LiLiuPrereqBuchstabUniform

/-! The original D5- count before applying the positive prime-product
estimate. The unsifted mass uses the literal quotient of the complete
physical mark, including quotient one. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve LiLiuPrereqBuchstab
open scoped Classical BigOperators Topology
open P2EnhancedTwentyOneTrimError (cleanCount cleanCarrier)
open P2EnhancedLiteralSieveError (mem_literalCarrier_iff)
open P2SeedOmegaLiteralFibre (omegaCap)
open P2SeedOmegaGlobalEnvelope (actual_buchstab_global_cap omegaCap_positive)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

/-- The full D5- corner, including the finite switching equality. -/
def manuscriptWSeedCornerPairs (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : Finset (ℕ × ℕ) :=
  manuscriptWSeedPairPrimes N t q 0 \ manuscriptWSeedOrdinaryPairs N t q 0

/-- The positive unsifted cofactors for the same clean D5- term. -/
def manuscriptWSeedCornerCofactors (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  let b := t.1 * t.2 * q
  let m := b * p.1 * p.2
  let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
  (roughNumbers ((N : ℝ) / (m : ℝ)) z).filter (fun r =>
    m * r < N ∧ Squarefree (p.1 * p.2 * r) ∧ b.Coprime (p.1 * p.2 * r))

/-- Prime outputs in the original clean pair count are exactly the
prime complements of the corresponding positive product. -/
theorem manuscriptWSeed_corner_count_eq_prime_complements {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    (t : ℕ × ℕ) (q : ℕ) (p : ℕ × ℕ) (hb : 0 < t.1 * t.2 * q)
    (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) :
    let b := t.1 * t.2 * q
    let m := b * p.1 * p.2
    let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
    cleanCount N b m z =
      (((manuscriptWSeedCornerCofactors N t q p).filter (fun r => (N - m * r).Prime)).card : ℝ) := by
  let b := t.1 * t.2 * q
  let m := b * p.1 * p.2
  let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
  let f (n : ℕ) := (N - n) / m
  let S := cleanCarrier N b m z
  let T := (manuscriptWSeedCornerCofactors N t q p).filter (fun r => (N - m * r).Prime)
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hb hp₁) hp₂
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hquot (r : ℕ) : m * r / b = p.1 * p.2 * r := by
    change (b * p.1 * p.2) * r / b = _
    rw [show b * p.1 * p.2 * r = b * (p.1 * p.2 * r) by ring, Nat.mul_div_cancel_left _ hb]
  have himage : S.image f = T := by
    ext r
    constructor
    · intro hr
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hn0, hnclean⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnlt, hnp, hdiv, hrough⟩ := (mem_literalCarrier_iff hN he).mp hn0
      have hprod : m * f n = N - n := Nat.mul_div_cancel' hdiv
      have hf : 0 < f n := by
        apply Nat.pos_of_ne_zero
        intro hzero
        rw [hzero, mul_zero] at hprod
        omega
      have hfloor : (f n : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
        apply (le_div_iff₀ hmR).mpr
        rw [mul_comm, ← Nat.cast_mul, hprod]
        exact_mod_cast Nat.sub_le N n
      have hres : Rough z (f n) := rough_iff_no_small_prime.mpr hrough
      have hclean : Squarefree (p.1 * p.2 * f n) ∧ b.Coprime (p.1 * p.2 * f n) := by
        rw [← hquot, hprod]
        exact hnclean
      have hlt : m * f n < N := hprod.symm ▸ Nat.sub_lt (by omega : 0 < N) hnp.pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_roughNumbers.mpr ⟨hf, hfloor, hres⟩,
        hlt, hclean⟩, ?_⟩
      rw [hprod, show N - (N - n) = n by omega]
      exact hnp
    · intro hr
      obtain ⟨hr, hrprime⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrrough, hrlt, hrclean⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrpos, _, hrough⟩ := mem_roughNumbers.mp hrrough
      let n := N - m * r
      change m * r < N at hrlt
      have hnprod : N - n = m * r := by dsimp [n]; omega
      have hdiv : m ∣ N - n := by rw [hnprod]; exact dvd_mul_right m r
      have hfn : f n = r := by unfold f; rw [hnprod, Nat.mul_div_cancel_left _ hm]
      refine Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨?_, ?_⟩, hfn⟩
      · refine (mem_literalCarrier_iff hN he).mpr ⟨?_, hrprime, hdiv, ?_⟩
        · have hpos := Nat.mul_pos hm hrpos
          dsimp [n]
          omega
        · change ∀ s : ℕ, s.Prime → (s : ℝ) < z → ¬ s ∣ f n
          rw [hfn]
          exact rough_iff_no_small_prime.mp hrough
      · rw [hnprod, hquot]
        exact hrclean
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro n hn n' hn' hh
    obtain ⟨hnlt, _, hnd, _⟩ := (mem_literalCarrier_iff hN he).mp (Finset.mem_filter.mp hn).1
    obtain ⟨hnlt', _, hnd', _⟩ := (mem_literalCarrier_iff hN he).mp (Finset.mem_filter.mp hn').1
    have h := congrArg (m * ·) hh
    change m * ((N - n) / m) = m * ((N - n') / m) at h
    rw [Nat.mul_div_cancel' hnd, Nat.mul_div_cancel' hnd'] at h
    omega
  change ((S.card : ℕ) : ℝ) = T.card
  rw [← himage, Finset.card_image_of_injOn hinj]

/-- The unsifted mass to which the original positive product estimate applies. -/
def manuscriptWSeedCornerMass (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  ∑ p ∈ manuscriptWSeedCornerPairs N t q, (manuscriptWSeedCornerCofactors N t q p).card

private theorem corner_pair_slots {N : ℕ} {t : ℕ × ℕ} {q : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ manuscriptWSeedCornerPairs N t q) :
    p.1.Prime ∧ p.2.Prime ∧
      seedCutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q) (227 / 50) ≤ (p.1 : ℝ) ∧
      (p.1 : ℝ) ≤ p.2 := by
  obtain ⟨hw, hlt, _⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hw
  exact ⟨(mem_primeWindow.mp hp₁).1, (mem_primeWindow.mp hp₂).1, (mem_primeWindow.mp hp₁).2.2.1,
    by exact_mod_cast hlt.le⟩

/-- The actual corner includes the closed switching wall at the original
residual scale. The prime windows themselves keep their open endpoints. -/
theorem manuscriptWSeed_corner_log_domain {N : ℕ} {t : ℕ × ℕ} {q : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ manuscriptWSeedCornerPairs N t q)
    (hU : 1 < manuscriptPrimeLevel N t / (t.1 * t.2 * q : ℕ)) :
    let U := manuscriptPrimeLevel N t / (t.1 * t.2 * q : ℕ)
    let u := Real.log (p.1 : ℝ) / Real.log U
    let v := Real.log (p.2 : ℝ) / Real.log U
    50 / 227 < u ∧ u < v ∧ v < 10 / 29 ∧ 1 ≤ v + 2 * u := by
  let U := manuscriptPrimeLevel N t / (t.1 * t.2 * q : ℕ)
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hlog : 0 < Real.log U := Real.log_pos hU
  obtain ⟨hp₁, hp₂, _, _⟩ := corner_pair_slots hp
  obtain ⟨hpair, hcorner⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hwins, hord, hlo, _⟩ := Finset.mem_filter.mp hpair
  have hhi := (mem_primeWindow.mp (Finset.mem_product.mp hwins).2).2.2.2
  change U ^ (1 / (227 / 50 : ℝ)) < (p.1 : ℝ) at hlo
  change (p.2 : ℝ) < U ^ (1 / (29 / 10 : ℝ)) at hhi
  have h₁ := Real.log_lt_log (Real.rpow_pos_of_pos hU0 _) hlo
  have h₂ := Real.log_lt_log (Nat.cast_pos.mpr hp₂.pos) hhi
  rw [Real.log_rpow hU0] at h₁ h₂
  have hw : ¬ (p.1 : ℝ) ^ 2 * p.2 < U := by
    intro hlt
    exact hcorner (Finset.mem_filter.mpr ⟨hpair, Or.inr hlt⟩)
  exact ⟨(lt_div_iff₀ hlog).mpr (by norm_num at h₁ ⊢; exact h₁),
    div_lt_div_of_pos_right (Real.log_lt_log (Nat.cast_pos.mpr hp₁.pos) (by exact_mod_cast hord)) hlog,
    (div_lt_iff₀ hlog).mpr (by norm_num at h₂ ⊢; exact h₂),
    le_of_not_gt (fun hlt => hw ((manuscriptWSeed_pair_wall_iff hp₁.pos hp₂.pos hU).mpr hlt))⟩

/-- The original five marks followed by the ordered prime factors of the
rough cofactor. Product and multiplicity are retained, including `r = 1`. -/
def manuscriptWSeedCornerWord (t : ℕ × ℕ) (q : ℕ) (p : ℕ × ℕ) (r : ℕ) : List ℕ :=
  [t.1, t.2, q, p.1, p.2] ++ r.primeFactorsList

theorem manuscriptWSeed_corner_word_admitted {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    {p : ℕ × ℕ} (hp : p ∈ manuscriptWSeedCornerPairs N t q) {r : ℕ}
    (hr : r ∈ manuscriptWSeedCornerCofactors N t q p) :
    let word := manuscriptWSeedCornerWord t q p r
    word.prod = t.1 * t.2 * q * p.1 * p.2 * r ∧ word.prod < N ∧
      (∀ s ∈ word, s.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (s : ℝ)) ∧
      word.length ≤ ⌊(a / (227 / 50))⁻¹⌋₊ := by
  let word := manuscriptWSeedCornerWord t q p r
  obtain ⟨hr', hlt, _⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrpos, _, hrough⟩ := mem_roughNumbers.mp hr'
  have hprod : word.prod = t.1 * t.2 * q * p.1 * p.2 * r := by
    simp only [word, manuscriptWSeedCornerWord, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      Nat.prod_primeFactorsList hrpos.ne', mul_assoc]
  have hwN : word.prod < N := hprod.symm ▸ hlt
  obtain ⟨hb, _, _, hold, hz, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  obtain ⟨hp₁, hp₂, hz₁, h₁₂⟩ := corner_pair_slots hp
  have hbase (i : Fin 3) :
      let s := (![t.1, t.2, q] : Fin 3 → ℕ) i
      s.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (s : ℝ) := by
    have hprime := (manuscriptWSeed_prefix_prime_coprime hN ht hq i).1
    refine ⟨hprime, hold _ (Nat.mem_primeFactors.mpr ⟨hprime, ?_, hb.ne'⟩)⟩
    fin_cases i
    · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact dvd_mul_left _ _
  have hslots : ∀ s ∈ word, s.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (s : ℝ) := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact hbase 0
      · exact hbase 1
      · exact hbase 2
      · exact ⟨hp₁, hz.trans hz₁⟩
      · exact ⟨hp₂, hz.trans (hz₁.trans h₁₂)⟩
    · have hprime := Nat.prime_of_mem_primeFactorsList hs
      exact ⟨hprime, hz.trans (hrough s hprime (Nat.dvd_of_mem_primeFactorsList hs))⟩
  refine ⟨hprod, hwN, hslots, ?_⟩
  exact P2MarkedSourceRankCore.list_length_le_floor_inv (by exact_mod_cast hN) (by norm_num [a]) word
    (fun s hs => (hslots s hs).2) (by exact_mod_cast hwN.le)

abbrev ManuscriptWSeedCornerLabel := Σ _ : ℕ × ℕ, Σ _ : ℕ, Σ _ : ℕ × ℕ, ℕ

def manuscriptWSeedCornerLabels (N : ℕ) (E : ℕ × ℕ → Prop) : Finset ManuscriptWSeedCornerLabel :=
  (manuscriptRows N E).sigma fun t => (manuscriptWSeedPrimes N t).sigma fun q =>
    (manuscriptWSeedCornerPairs N t q).sigma (manuscriptWSeedCornerCofactors N t q)

private def cornerWord (j : ManuscriptWSeedCornerLabel) : List ℕ :=
  manuscriptWSeedCornerWord j.1 j.2.1 j.2.2.1 j.2.2.2

private theorem cornerLabel_admitted {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {j : ManuscriptWSeedCornerLabel} (hj : j ∈ manuscriptWSeedCornerLabels N E) :
    (cornerWord j).prod < N ∧ (∀ p ∈ cornerWord j, p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ p) ∧
      (cornerWord j).length ≤ ⌊(a / (227 / 50))⁻¹⌋₊ := by
  obtain ⟨ht, hq'⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hq, hp'⟩ := Finset.mem_sigma.mp hq'
  obtain ⟨hp, hr⟩ := Finset.mem_sigma.mp hp'
  exact (manuscriptWSeed_corner_word_admitted hN ht hq hp hr).2

private theorem cornerWord_injOn (N : ℕ) (E : ℕ × ℕ → Prop) :
    Set.InjOn cornerWord (manuscriptWSeedCornerLabels N E : Set ManuscriptWSeedCornerLabel) := by
  have hpos (j : ManuscriptWSeedCornerLabel) (hj : j ∈ manuscriptWSeedCornerLabels N E) : 0 < j.2.2.2 := by
    have hr := (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hj).2).2).2
    exact (mem_roughNumbers.mp (Finset.mem_filter.mp hr).1).1
  intro j hj j' hj' h
  have heq : cornerWord j = cornerWord j' := h
  simp only [cornerWord, manuscriptWSeedCornerWord, List.cons_append, List.nil_append, List.cons.injEq] at heq
  obtain ⟨h₁, h₂, hq, h₃, h₄, htail⟩ := heq
  have hr := congrArg List.prod htail
  rw [Nat.prod_primeFactorsList (hpos j hj).ne', Nat.prod_primeFactorsList (hpos j' hj').ne'] at hr
  exact Sigma.ext (Prod.ext h₁ h₂) (heq_of_eq (Sigma.ext hq (heq_of_eq
    (Sigma.ext (Prod.ext h₃ h₄) (heq_of_eq hr)))))

/-- The exact nonnegative, fixed-rank PP weight of the original D5- family.
Each word retains its ordered marks and the canonical cofactor suffix. -/
def manuscriptWSeedCornerRankWeight (N : ℕ) (E : ℕ × ℕ → Prop) (k : ℕ)
    (u : Fin k → Fin (N + 1)) : ℝ :=
  if ∃ j ∈ manuscriptWSeedCornerLabels N E, cornerWord j = List.ofFn (fun i => (u i).val) then 1 else 0

theorem manuscriptWSeed_corner_rank_support {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop} {k : ℕ}
    {u : Fin k → Fin (N + 1)} (hu : manuscriptWSeedCornerRankWeight N E k u ≠ 0) :
    manuscriptWSeedCornerRankWeight N E k u = 1 ∧ Part3.labelledProduct u < N ∧
      (∀ i, (u i).val.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (u i).val) ∧
      k ≤ ⌊(a / (227 / 50))⁻¹⌋₊ := by
  unfold manuscriptWSeedCornerRankWeight at hu ⊢
  split_ifs with h
  · obtain ⟨j, hj, heq⟩ := h
    obtain ⟨hprod, hslots, hrank⟩ := cornerLabel_admitted hN hj
    rw [heq, List.length_ofFn] at hrank
    rw [heq, List.prod_ofFn] at hprod
    exact ⟨rfl, hprod, fun i => hslots _ (heq.symm ▸ List.mem_ofFn.mpr ⟨i, rfl⟩), hrank⟩
  · exact (hu (if_neg h)).elim

/-- Exact PP reindexing for every product test. In particular this
transports both the congruence and the reciprocal-totient centre terms. -/
theorem manuscriptWSeed_corner_rank_product_sum {N : ℕ} (hN : 1 < N) (E : ℕ × ℕ → Prop) (k : ℕ)
    (F : ℕ → ℝ) :
    (∑ u ∈ Part3.labelledPrimeTuples k N, manuscriptWSeedCornerRankWeight N E k u * F (Part3.labelledProduct u)) =
      ∑ j ∈ (manuscriptWSeedCornerLabels N E).filter (fun j => (cornerWord j).length = k), F (cornerWord j).prod := by
  let C := manuscriptWSeedCornerLabels N E
  let P := C.filter (fun j => (cornerWord j).length = k)
  let A := (Part3.labelledPrimeTuples k N).filter
    (fun u => ∃ j ∈ C, cornerWord j = List.ofFn (fun i => (u i).val))
  have enc_exists (j : ManuscriptWSeedCornerLabel) (hj : j ∈ P) :
      ∃ u ∈ A, cornerWord j = List.ofFn (fun i => (u i).val) := by
    obtain ⟨hjC, hjlen⟩ := Finset.mem_filter.mp hj
    obtain ⟨hprod, hslots, _⟩ := cornerLabel_admitted hN hjC
    let w := cornerWord j
    have hw : w.length = k := hjlen
    have hcap (i : Fin w.length) : w.get i < N + 1 := by
      have hmem := List.get_mem w i
      have hd := List.dvd_prod hmem
      have hwpos : 0 < w.prod := List.prod_pos (fun p hp => (hslots p hp).1.pos)
      exact ((Nat.le_of_dvd hwpos hd).trans hprod.le).trans_lt (Nat.lt_succ_self _)
    let u (i : Fin k) : Fin (N + 1) := ⟨w.get (Fin.cast hw.symm i), hcap _⟩
    have huword : w = List.ofFn (fun i => (u i).val) := by
      dsimp only [u]
      exact (List.ofFn_get w).symm.trans (List.ofFn_congr hw w.get)
    have hup : u ∈ Part3.labelledPrimeTuples k N := by
      unfold Part3.labelledPrimeTuples
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (hslots _ (List.get_mem w (Fin.cast hw.symm i))).1⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨hup, ⟨j, hjC, huword⟩⟩, huword⟩
  choose enc hencA henc using enc_exists
  simp only [manuscriptWSeedCornerRankWeight, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  change (∑ u ∈ A, F (Part3.labelledProduct u)) = ∑ j ∈ P, F (cornerWord j).prod
  symm
  refine Finset.sum_bij (fun j hj => enc j hj) hencA ?_ ?_ ?_
  · intro j hj j' hj' h
    apply cornerWord_injOn N E (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj').1
    exact (henc j hj).trans (by rw [h]; exact (henc j' hj').symm)
  · intro u hu
    obtain ⟨j, hj, hword⟩ := (Finset.mem_filter.mp hu).2
    have hjP : j ∈ P := Finset.mem_filter.mpr ⟨hj, by rw [hword, List.length_ofFn]⟩
    refine ⟨j, hjP, ?_⟩
    have hh := (henc j hjP).symm.trans hword
    funext i
    apply Fin.ext
    exact congrFun (List.ofFn_injective hh) i
  · intro j hj
    rw [henc j hj, List.prod_ofFn, Part3.labelledProduct]

theorem manuscriptWSeed_corner_product_sum {N : ℕ} (hN : 1 < N) (E : ℕ × ℕ → Prop) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1), ∑ u ∈ Part3.labelledPrimeTuples k N,
      manuscriptWSeedCornerRankWeight N E k u * F (Part3.labelledProduct u)) =
    ∑ j ∈ manuscriptWSeedCornerLabels N E, F (cornerWord j).prod := by
  simp only [manuscriptWSeed_corner_rank_product_sum hN]
  exact Finset.sum_fiberwise_of_maps_to (fun _ hj => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (cornerLabel_admitted hN hj).2.2)) _

/-- The fixed-rank positive product counts aggregate to the exact clean
corner summand in the existing sixth-row bound. -/
theorem manuscriptWSeed_corner_positive_count_eq {N : ℕ} (hN : 4 ≤ N) (he : Even N) (E : ℕ × ℕ → Prop) :
    (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      ∑ p ∈ manuscriptWSeedCornerPairs N t q,
        let b := t.1 * t.2 * q
        cleanCount N b (b * p.1 * p.2) (seedCutoff (manuscriptPrimeLevel N t) b (227 / 50))) =
    ∑ k ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1), ∑ u ∈ Part3.labelledPrimeTuples k N,
      manuscriptWSeedCornerRankWeight N E k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0) := by
  have hN1 : 1 < N := by omega
  rw [manuscriptWSeed_corner_product_sum hN1 E (fun m => if (N - m).Prime then (1 : ℝ) else 0)]
  simp only [manuscriptWSeedCornerLabels, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro p hp
  have hb := (manuscriptWSeed_comparison_admitted hN1 ht hq).1
  obtain ⟨hp₁, hp₂, _, _⟩ := corner_pair_slots hp
  rw [manuscriptWSeed_corner_count_eq_prime_complements hN he t q p hb hp₁.pos hp₂.pos]
  rw [show (((manuscriptWSeedCornerCofactors N t q p).filter
      (fun r => (N - t.1 * t.2 * q * p.1 * p.2 * r).Prime)).card : ℝ) =
      ∑ r ∈ manuscriptWSeedCornerCofactors N t q p,
        if (N - t.1 * t.2 * q * p.1 * p.2 * r).Prime then (1 : ℝ) else 0 by
    rw [← Finset.sum_filter]; simp]
  apply Finset.sum_congr rfl
  intro r hr
  have hrpos := (mem_roughNumbers.mp (Finset.mem_filter.mp hr).1).1
  simp only [cornerWord, manuscriptWSeedCornerWord, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    Nat.prod_primeFactorsList hrpos.ne', mul_assoc]

theorem manuscriptWSeed_corner_positive_mass_eq {N : ℕ} (hN : 1 < N) (E : ℕ × ℕ → Prop) :
    (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedCornerMass N t q) =
    ∑ k ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1), ∑ u ∈ Part3.labelledPrimeTuples k N,
      manuscriptWSeedCornerRankWeight N E k u := by
  have h := manuscriptWSeed_corner_product_sum hN E (fun _ => 1)
  simp only [manuscriptWSeedCornerLabels, Finset.sum_sigma] at h
  simpa only [mul_one, Finset.sum_const, nsmul_eq_mul,
    manuscriptWSeedCornerMass] using h.symm

private theorem eventually_manuscriptWSeedCorner_rough_le (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ p ∈ manuscriptWSeedCornerPairs N t q,
      let b := t.1 * t.2 * q
      let m := b * p.1 * p.2
      let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
      (roughCount ((N : ℝ) / (m : ℝ)) z : ℝ) ≤ (omegaCap + epsilon) * ((N : ℝ) / m / Real.log z) := by
  let eta := a / (227 / 50)
  have heta : 0 < eta := by norm_num [eta, a]
  obtain ⟨X, hX, hr⟩ := roughCount_uniform_buchstab (u₀ := 2) (by norm_num) (div_pos heps omegaCap_positive)
  have hg : Tendsto (fun N : ℕ => (N : ℝ) ^ eta) atTop atTop :=
    (tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hg.eventually (eventually_ge_atTop X)] with N hN hgrow
  intro E t ht q hq p hp
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hNr0 := zero_lt_one.trans hNr
  let b := t.1 * t.2 * q
  let m := b * p.1 * p.2
  let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
  let x := (N : ℝ) / (m : ℝ)
  let u := Real.log x / Real.log z
  obtain ⟨hb, _, _, _, hzfloor, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  obtain ⟨hp₁, hp₂, _, _⟩ := corner_pair_slots hp
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hb hp₁.pos) hp₂.pos
  have hx0 : 0 < x := div_pos hNr0 (Nat.cast_pos.mpr hm)
  have hz1 : 1 < z := hX.trans_le (hgrow.trans hzfloor)
  have hz0 := zero_lt_one.trans hz1
  have hlz := Real.log_pos hz1
  have hu2 : 2 ≤ u := (by norm_num : (2 : ℝ) ≤ 4313 / 725).trans
    (manuscriptWSeed_fifth_roughArgument_lower hN1 ht hq (Finset.mem_sdiff.mp hp).1)
  have hzx : z ≤ x := by
    apply (Real.log_le_log_iff hz0 hx0).mp
    have hh := (le_div_iff₀ hlz).mp hu2
    linarith only [hh, hlz]
  have hlogzFloor : eta * Real.log (N : ℝ) ≤ Real.log z := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hNr0 eta) hzfloor
    rwa [Real.log_rpow hNr0] at hh
  have hlogx : Real.log x ≤ Real.log (N : ℝ) := Real.log_le_log hx0
    (div_le_self hNr0.le (by exact_mod_cast hm : (1 : ℝ) ≤ m))
  have hu100 : u ≤ 100 := by
    apply (div_le_iff₀ hlz).mpr
    have hh := mul_le_mul_of_nonneg_left hlogzFloor (by norm_num : (0 : ℝ) ≤ 100)
    have hs : 0 ≤ (100 * eta - 1) * Real.log (N : ℝ) :=
      mul_nonneg (by norm_num [eta, a]) (Real.log_pos hNr).le
    linarith only [hlogx, hh, hs]
  have hXx : X ≤ x := (hgrow.trans hzfloor).trans hzx
  obtain ⟨hpos, hrel⟩ := hr x hXx u ⟨hu2, hu100⟩
  have hrep : x ^ (1 / u) = z := by
    rw [Real.rpow_def_of_pos hx0]
    have he : Real.log x * (1 / u) = Real.log z := by
      unfold u
      field_simp [(Real.log_pos (hz1.trans_le hzx)).ne', hlz.ne']
    rw [he, Real.exp_log hz0]
  have hnorm : u * buchstab u * x / Real.log x = x * buchstab u / Real.log z := by
    unfold u
    field_simp [(Real.log_pos (hz1.trans_le hzx)).ne', hlz.ne']
  rw [hrep, hnorm] at hrel
  rw [hnorm] at hpos
  have hbound : (roughCount x z : ℝ) ≤ (1 + epsilon / omegaCap) * (x * buchstab u / Real.log z) :=
    (div_le_iff₀ hpos).mp (by linarith only [(abs_lt.mp hrel).2])
  change (roughCount x z : ℝ) ≤ (omegaCap + epsilon) * (x / Real.log z)
  calc
    _ ≤ _ := hbound
    _ ≤ (1 + epsilon / omegaCap) * (x * omegaCap / Real.log z) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (actual_buchstab_global_cap hu2) hx0.le) hlz.le)
        (add_nonneg zero_le_one (div_nonneg heps.le omegaCap_positive.le))
    _ = _ := by field_simp [omegaCap_positive.ne', hlz.ne']

/-- The D5- unsifted mass uses the original Buchstab cap and the
reciprocal product of the two distinct appended primes. -/
theorem eventually_manuscriptWSeedCornerMass_le (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E, ∀ q ∈ manuscriptWSeedPrimes N t,
      let b := t.1 * t.2 * q
      let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
      manuscriptWSeedCornerMass N t q ≤ (omegaCap + epsilon) * ((N : ℝ) / b / Real.log z) *
        ∑ p ∈ manuscriptWSeedCornerPairs N t q, 1 / ((p.1 : ℝ) * p.2) := by
  filter_upwards [eventually_manuscriptWSeedCorner_rough_le epsilon heps] with N h
  intro E t ht q hq
  dsimp only
  unfold manuscriptWSeedCornerMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  refine (show ((manuscriptWSeedCornerCofactors N t q p).card : ℝ) ≤ _ from ?_).trans ((h E t ht q hq p hp).trans_eq ?_)
  · unfold manuscriptWSeedCornerCofactors roughCount
    exact_mod_cast Finset.card_filter_le _ _
  · simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
    ring

end

end ImbalancedChen.P5U6CausalLevelGeometry
