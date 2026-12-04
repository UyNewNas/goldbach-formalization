import ImbalancedChen.P5U6ManuscriptPairMean
import ImbalancedChen.P2SeedOmegaGlobalEnvelope
import ImbalancedChen.P2SeedOmegaLiteralFunctional
import ImbalancedChen.P2MarkedSourceRankCore
import ImbalancedChen.Part3DistributionTargets
import ImbalancedChen.FinitePiIntegral
import MathlibNt.SieveTheory.LiLiuPrereqBuchstabUniform
import MathlibNt.Wu2008DoubleSieve.Omega3XNormalization

/-! The original D5- count before applying the positive prime-product
estimate. The unsifted mass uses the literal quotient of the complete
physical mark, including quotient one. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve LiLiuPrereqBuchstab MeasureTheory
open scoped Classical BigOperators Topology Interval
open P2EnhancedTwentyOneTrimError (cleanCount cleanCarrier)
open P2EnhancedLiteralSieveError (mem_literalCarrier_iff)
open P2SeedOmegaLiteralFibre (omegaCap)
open P2SeedOmegaGlobalEnvelope (actual_buchstab_global_cap omegaCap_positive)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

/-- The full D5- corner, including the finite switching equality. -/
def manuscriptWSeedCornerPairs (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : Finset (ℕ × ℕ) :=
  manuscriptWSeedPairPrimes N t q 0 \ manuscriptWSeedOrdinaryPairs N t q 0

/-- The actual rough cofactor after the prefix `b` and the selected
product `c`, with the original cleaning conditions on the whole quotient. -/
def manuscriptCleanPositiveCofactors (N b c : ℕ) (z : ℝ) : Finset ℕ :=
  (roughNumbers ((N : ℝ) / ((b * c : ℕ) : ℝ)) z).filter (fun r =>
    b * c * r < N ∧ Squarefree (c * r) ∧ b.Coprime (c * r))

/-- The same clean count is the prime-complement test of the actual
cofactor product. The statement includes the cofactor one. -/
theorem manuscriptCleanCount_eq_prime_complements {N b c : ℕ} (hN : 4 ≤ N) (he : Even N)
    (hb : 0 < b) (hc : 0 < c) (z : ℝ) :
    cleanCount N b (b * c) z =
      (((manuscriptCleanPositiveCofactors N b c z).filter (fun r => (N - b * c * r).Prime)).card : ℝ) := by
  let m := b * c
  let f (n : ℕ) := (N - n) / m
  let S := cleanCarrier N b m z
  let T := (manuscriptCleanPositiveCofactors N b c z).filter (fun r => (N - m * r).Prime)
  have hm : 0 < m := Nat.mul_pos hb hc
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hquot (r : ℕ) : m * r / b = c * r := by
    change (b * c) * r / b = _
    rw [show b * c * r = b * (c * r) by ring, Nat.mul_div_cancel_left _ hb]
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
      have hclean : Squarefree (c * f n) ∧ b.Coprime (c * f n) := by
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
  simpa only [manuscriptWSeedCornerCofactors, manuscriptCleanPositiveCofactors, Nat.mul_assoc] using
    manuscriptCleanCount_eq_prime_complements hN he hb (Nat.mul_pos hp₁ hp₂)
      (seedCutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q) (227 / 50))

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

/-- An injective encoding by ordered marked prime words preserves every
test of the full product in a fixed rank. -/
theorem manuscript_marked_word_rank_product_sum {ι : Type*} {N k : ℕ}
    (C : Finset ι) (word : ι → List ℕ) (F : ℕ → ℝ)
    (hprod : ∀ j ∈ C, (word j).prod < N)
    (hprime : ∀ j ∈ C, ∀ p ∈ word j, p.Prime)
    (hinj : Set.InjOn word (C : Set ι)) :
    (∑ u ∈ Part3.labelledPrimeTuples k N,
      (if ∃ j ∈ C, word j = List.ofFn (fun i => (u i).val) then (1 : ℝ) else 0) *
        F (Part3.labelledProduct u)) =
      ∑ j ∈ C.filter (fun j => (word j).length = k), F (word j).prod := by
  let P := C.filter (fun j => (word j).length = k)
  let A := (Part3.labelledPrimeTuples k N).filter
    (fun u => ∃ j ∈ C, word j = List.ofFn (fun i => (u i).val))
  have enc_exists (j : ι) (hj : j ∈ P) :
      ∃ u ∈ A, word j = List.ofFn (fun i => (u i).val) := by
    obtain ⟨hjC, hjlen⟩ := Finset.mem_filter.mp hj
    have hp := hprod j hjC
    have hslots := hprime j hjC
    let w := word j
    have hw : w.length = k := hjlen
    have hcap (i : Fin w.length) : w.get i < N + 1 := by
      have hmem := List.get_mem w i
      have hd := List.dvd_prod hmem
      have hwpos : 0 < w.prod := List.prod_pos (fun p hp => (hslots p hp).pos)
      exact ((Nat.le_of_dvd hwpos hd).trans hp.le).trans_lt (Nat.lt_succ_self _)
    let u (i : Fin k) : Fin (N + 1) := ⟨w.get (Fin.cast hw.symm i), hcap _⟩
    have huword : w = List.ofFn (fun i => (u i).val) := by
      dsimp only [u]
      exact (List.ofFn_get w).symm.trans (List.ofFn_congr hw w.get)
    have hup : u ∈ Part3.labelledPrimeTuples k N := by
      unfold Part3.labelledPrimeTuples
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hslots _ (List.get_mem w (Fin.cast hw.symm i))⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨hup, ⟨j, hjC, huword⟩⟩, huword⟩
  choose enc hencA henc using enc_exists
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  change (∑ u ∈ A, F (Part3.labelledProduct u)) = ∑ j ∈ P, F (word j).prod
  symm
  refine Finset.sum_bij (fun j hj => enc j hj) hencA ?_ ?_ ?_
  · intro j hj j' hj' h
    apply hinj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj').1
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

/-- Exact PP reindexing for every product test. In particular this
transports both the congruence and the reciprocal-totient centre terms. -/
theorem manuscriptWSeed_corner_rank_product_sum {N : ℕ} (hN : 1 < N) (E : ℕ × ℕ → Prop) (k : ℕ)
    (F : ℕ → ℝ) :
    (∑ u ∈ Part3.labelledPrimeTuples k N, manuscriptWSeedCornerRankWeight N E k u * F (Part3.labelledProduct u)) =
      ∑ j ∈ (manuscriptWSeedCornerLabels N E).filter (fun j => (cornerWord j).length = k), F (cornerWord j).prod := by
  exact manuscript_marked_word_rank_product_sum _ cornerWord F
    (fun _ hj => (cornerLabel_admitted hN hj).1)
    (fun _ hj p hp => ((cornerLabel_admitted hN hj).2.1 p hp).1)
    (cornerWord_injOn N E)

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

/-- The Buchstab envelope in the actual residual quotient, with the common
logarithmic floor for the original Γ5 corner sieve. -/
theorem eventually_corner_roughCount_le (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ x z : ℝ, (N : ℝ) ^ (a / (227 / 50)) ≤ z →
      0 < x → x ≤ N → 2 ≤ Real.log x / Real.log z →
      (roughCount x z : ℝ) ≤ (omegaCap + epsilon) * (x / Real.log z) := by
  let eta := a / (227 / 50)
  have heta : 0 < eta := by norm_num [eta, a]
  obtain ⟨X, hX, hr⟩ := roughCount_uniform_buchstab (u₀ := 2) (by norm_num) (div_pos heps omegaCap_positive)
  have hg : Tendsto (fun N : ℕ => (N : ℝ) ^ eta) atTop atTop :=
    (tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hg.eventually (eventually_ge_atTop X)] with N hN hgrow
  intro x z hzfloor hx0 hxN hu2
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hNr0 := zero_lt_one.trans hNr
  let u := Real.log x / Real.log z
  have hz1 : 1 < z := hX.trans_le (hgrow.trans hzfloor)
  have hz0 := zero_lt_one.trans hz1
  have hlz := Real.log_pos hz1
  have hzx : z ≤ x := by
    apply (Real.log_le_log_iff hz0 hx0).mp
    have hh := (le_div_iff₀ hlz).mp hu2
    linarith only [hh, hlz]
  have hlogzFloor : eta * Real.log (N : ℝ) ≤ Real.log z := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hNr0 eta) hzfloor
    rwa [Real.log_rpow hNr0] at hh
  have hlogx : Real.log x ≤ Real.log (N : ℝ) := Real.log_le_log hx0 hxN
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

private theorem eventually_manuscriptWSeedCorner_rough_le (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ p ∈ manuscriptWSeedCornerPairs N t q,
      let b := t.1 * t.2 * q
      let m := b * p.1 * p.2
      let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
      (roughCount ((N : ℝ) / (m : ℝ)) z : ℝ) ≤ (omegaCap + epsilon) * ((N : ℝ) / m / Real.log z) := by
  filter_upwards [eventually_corner_roughCount_le epsilon heps, eventually_ge_atTop (2 : ℕ)] with N h hN
  intro E t ht q hq p hp
  have hN1 : 1 < N := by omega
  obtain ⟨hb, _, _, _, hzfloor, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  obtain ⟨hp₁, hp₂, _, _⟩ := corner_pair_slots hp
  have hm := Nat.mul_pos (Nat.mul_pos hb hp₁.pos) hp₂.pos
  exact h _ _ hzfloor (div_pos (by positivity) (Nat.cast_pos.mpr hm))
    (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hm : (1 : ℝ) ≤ _))
    ((by norm_num : (2 : ℝ) ≤ 4313 / 725).trans
      (manuscriptWSeed_fifth_roughArgument_lower hN1 ht hq (Finset.mem_sdiff.mp hp).1))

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

open P2SeedOmegaLiteralFibre (corner a2 badLower badDomain badDomain_dictionary bad_fibre_geometry
  bad_rough_partition roughPairKernel) in
open P2SeedOmegaLiteralFunctional (badMassLog badRoughDouble badRoughDouble_eq_original_log) in
/-- The affine prime mean is the same corner integral used by the saved
logarithmic numerical certificate. -/
theorem manuscriptWSeedCornerIntegral_eq_badMassLog : manuscriptWSeedCornerIntegral = badMassLog := by
  let D := manuscriptWSeedCornerDomain
  let K (x : Fin 2 → ℝ) := 1 / (x 0 * x 1)
  let F := D.indicator K
  have hD : MeasurableSet D := measurableSet_primeAffineGateRegion _ _
  have hbox : D ⊆ logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) := by
    intro x hx
    obtain ⟨h₀, h₁, h₂, _⟩ := (manuscriptWSeedCornerDomain_iff x).mp hx
    exact mem_logPrimeBox.mpr (Fin.forall_fin_two.mpr
      ⟨⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans h₀.le, h₁.trans (h₂.trans (by norm_num))⟩,
        ⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans (h₀.trans h₁).le, h₂.trans (by norm_num)⟩⟩)
  have hK : IntegrableOn K (logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20)) := by
    have h := integrableOn_logPrimeBox_test_cube (by norm_num : (0 : ℝ) < 1 / 5)
      (fun _ : Fin 2 → ℝ => (1 : ℝ))
      (continuousOn_const (s := Set.univ.pi (fun _ : Fin 2 => Set.Icc (1 / 5 : ℝ) (9 / 20))))
    apply h.congr
    filter_upwards with x
    simp [K, Fin.prod_univ_two, div_eq_mul_inv, mul_inv_rev, mul_comm]
  have hF : Integrable F := (hK.mono_set hbox).integrable_indicator hD
  have hmem (u v : ℝ) : (![u,v] : Fin 2 → ℝ) ∈ D ↔ u ∈ Set.Ioo corner a2 ∧ v ∈ Set.Ioo (badLower u) a2 := by
    have hd := badDomain_dictionary u v
    change ((50 / 227 : ℝ) < u ∧ u < v ∧ v < 10 / 29 ∧ 1 < v + 2 * u) ↔ _ at hd
    rw [manuscriptWSeedCornerDomain_iff]
    change (50 / 227 < u ∧ u < v ∧ v < 10 / 29 ∧ 1 < v + 2 * u) ↔
      u ∈ Set.Ioo corner a2 ∧ v ∈ Set.Ioo (badLower u) a2
    simpa only [Set.mem_Ioo, badLower, and_assoc] using hd
  have hinner (u : ℝ) : (∫ v : ℝ, F ![u,v]) = (Set.Ioo corner a2).indicator
      (fun u => ∫ v in Set.Ioo (badLower u) a2, roughPairKernel u v) u := by
    by_cases hu : u ∈ Set.Ioo corner a2
    · rw [Set.indicator_of_mem hu, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : v ∈ Set.Ioo (badLower u) a2
      · dsimp only [F]
        rw [Set.indicator_of_mem ((hmem u v).mpr ⟨hu, hv⟩), Set.indicator_of_mem hv]
        rfl
      · dsimp only [F]
        rw [Set.indicator_of_notMem (fun h => hv ((hmem u v).mp h).2), Set.indicator_of_notMem hv]
    · have hz : (fun v : ℝ => F ![u,v]) = 0 := by
        funext v
        exact Set.indicator_of_notMem (fun h => hu ((hmem u v).mp h).1) _
      rw [hz, Set.indicator_of_notMem hu]
      exact integral_zero _ _
  calc
    _ = ∫ x, F x := (integral_indicator hD).symm
    _ = ∫ u : ℝ, ∫ v : ℝ, F ![u,v] := by
      rw [integral_fin_pair F hF]
      apply integral_congr_ae
      filter_upwards with u
      apply integral_congr_ae
      filter_upwards with v
      rw [integral_fin_zero]
      rfl
    _ = ∫ u in Set.Ioo corner a2, ∫ v in Set.Ioo (badLower u) a2, roughPairKernel u v := by
      simp_rw [hinner]
      rw [integral_indicator measurableSet_Ioo]
    _ = ∫ u in corner..a2, ∫ v in badLower u..a2, roughPairKernel u v := by
      rw [intervalIntegral.integral_of_le (by norm_num [corner, a2] : corner ≤ a2),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      rw [intervalIntegral.integral_of_le (bad_fibre_geometry ⟨hu.1.le, hu.2.le⟩).2.2.1,
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    _ = badMassLog := bad_rough_partition.trans badRoughDouble_eq_original_log

open P2SeedOmegaLiteralFunctional (badMassLog) in
/-- Uniform corner harmonic mean at the actual residual levels. -/
theorem eventually_manuscriptWSeedCornerHarmonic_le (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E, ∀ q ∈ manuscriptWSeedPrimes N t,
      ∑ p ∈ manuscriptWSeedCornerPairs N t q, 1 / ((p.1 : ℝ) * p.2) ≤ badMassLog + epsilon := by
  obtain ⟨T, _, h⟩ := exists_manuscriptWSeedCornerHarmonic_upper epsilon heps
  have hg : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [a])).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hg.eventually (eventually_ge_atTop T)] with N hN hgrow
  intro E t ht q hq
  have hN1 : 1 < N := by omega
  let b := t.1 * t.2 * q
  let U := manuscriptPrimeLevel N t / (b : ℝ)
  obtain ⟨_, hU, _, _, hcut, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  have hUfloor : (N : ℝ) ^ a ≤ U := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (zero_lt_one.trans (show 1 < U from hU)).le (by norm_num : (0 : ℝ) < 1 / (227 / 50 : ℝ))).mp
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
    exact hcut
  rw [← manuscriptWSeedCornerIntegral_eq_badMassLog]
  exact h U (hgrow.trans hUfloor) _ (fun p hp =>
    ⟨(corner_pair_slots hp).1, (corner_pair_slots hp).2.1, manuscriptWSeed_corner_log_domain hp hU⟩)

open P2SeedOmegaLiteralFunctional (badMassLog) in
/-- The actual unsifted corner mass meets the original logarithmic
integral budget uniformly on the marked rows. -/
theorem eventually_manuscriptWSeedCornerMass_le_original_log (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E, ∀ q ∈ manuscriptWSeedPrimes N t,
      let b := t.1 * t.2 * q
      let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
      manuscriptWSeedCornerMass N t q ≤ (omegaCap * badMassLog + epsilon) * ((N : ℝ) / b / Real.log z) := by
  let B := omegaCap + |badMassLog| + 1
  have hB : 0 < B := by linarith only [omegaCap_positive, abs_nonneg badMassLog]
  let r := min 1 (epsilon / B)
  have hr : 0 < r := lt_min zero_lt_one (div_pos heps hB)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrB : r * B ≤ epsilon := (le_div_iff₀ hB).mp (min_le_right _ _)
  have hcap : (omegaCap + r) * (badMassLog + r) ≤ omegaCap * badMassLog + epsilon := by
    have hrSq := mul_le_mul_of_nonneg_left hr1 hr.le
    have hrJ := mul_le_mul_of_nonneg_left (le_abs_self badMassLog) hr.le
    dsimp only [B] at hrB
    nlinarith only [hrSq, hrJ, hrB]
  filter_upwards [eventually_manuscriptWSeedCornerMass_le r hr,
    eventually_manuscriptWSeedCornerHarmonic_le r hr, eventually_ge_atTop (2 : ℕ)] with N hmass hmean hN
  intro E t ht q hq
  have hN1 : 1 < N := by omega
  let b := t.1 * t.2 * q
  let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
  obtain ⟨_, _, _, _, hcut, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  have hz : 1 < z := (Real.one_lt_rpow (by exact_mod_cast hN1 : (1 : ℝ) < N) (by norm_num [a])).trans_le hcut
  have hnorm : 0 ≤ (N : ℝ) / b / Real.log z :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_pos hz).le
  change _ ≤ (omegaCap * badMassLog + epsilon) * ((N : ℝ) / b / Real.log z)
  calc
    _ ≤ (omegaCap + r) * ((N : ℝ) / b / Real.log z) *
        ∑ p ∈ manuscriptWSeedCornerPairs N t q, 1 / ((p.1 : ℝ) * p.2) := hmass E t ht q hq
    _ ≤ (omegaCap + r) * ((N : ℝ) / b / Real.log z) * (badMassLog + r) :=
      mul_le_mul_of_nonneg_left (hmean E t ht q hq) (mul_nonneg (add_pos omegaCap_positive hr).le hnorm)
    _ = ((omegaCap + r) * (badMassLog + r)) * ((N : ℝ) / b / Real.log z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcap hnorm

open P2EnhancedTwentyOneSameQWeighted (Theta) in
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral) in
/-- The common positive product scale in the exact original seed parent
normalization, preserving the true logarithmic integral. -/
theorem eventually_corner_parent_scale_le_theta (r : ℝ) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : ℕ) (Q : ℝ), 0 < b → 1 < Q / (b : ℝ) →
      (wuSingularSeries N / Real.log N) * ((N : ℝ) / b / Real.log (Q / b)) ≤
        ((1 + r) / 4) * Theta N Q {b} (fun _ => 1) := by
  obtain ⟨T, hT⟩ := exists_nat_ge (2 * (1 + r) / r)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (4 : ℕ)] with N hTN hN
  intro b Q hb hU
  let U := Q / (b : ℝ)
  have hN0 : 0 < N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogU : 0 < Real.log U := Real.log_pos hU
  have hLi2 : 0 ≤ logarithmicIntegral 2 :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl (by norm_num)
  have hsub := box_trueLi_sub_lower (le_refl (2 : ℝ)) hN2
  have hLi : ((N : ℝ) - 2) / Real.log N ≤ logarithmicIntegral N := by linarith
  have hLiNear : (N : ℝ) / Real.log N ≤ (1 + r) * logarithmicIntegral N := by
    have hpay := (div_le_iff₀ hr).mp (hT.trans (Nat.cast_le.mpr hTN))
    calc
      _ ≤ (1 + r) * (((N : ℝ) - 2) / Real.log N) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hlogN.le
        nlinarith only [hpay]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLi (by positivity)
  have hCN := (wuSingularSeries_pos N hN0).le
  have hCB : wuSingularSeries N ≤ wuSingularSeries (b * N) := wuSingularSeries_le_mul hN0 hb
  have hbphi : (Nat.totient b : ℝ) ≤ b := by exact_mod_cast Nat.totient_le b
  have hphi0 : (0 : ℝ) < Nat.totient b := by exact_mod_cast Nat.totient_pos.mpr hb
  have hCB0 := hCN.trans hCB
  have hratio : wuSingularSeries N / ((b : ℝ) * Real.log U) ≤
      wuSingularSeries (b * N) / ((Nat.totient b : ℝ) * Real.log U) := by gcongr
  have hratio0 : 0 ≤ wuSingularSeries N / ((b : ℝ) * Real.log U) :=
    div_nonneg hCN (mul_nonneg (Nat.cast_nonneg _) hlogU.le)
  change (wuSingularSeries N / Real.log N) * ((N : ℝ) / b / Real.log U) ≤ _
  calc
    _ = ((N : ℝ) / Real.log N) * (wuSingularSeries N / ((b : ℝ) * Real.log U)) := by ring
    _ ≤ ((1 + r) * logarithmicIntegral N) *
        (wuSingularSeries (b * N) / ((Nat.totient b : ℝ) * Real.log U)) :=
      mul_le_mul hLiNear hratio hratio0 ((div_nonneg (Nat.cast_nonneg _) hlogN.le).trans hLiNear)
    _ = _ := by simp only [Theta, Finset.sum_singleton, one_mul, U]; ring

open P2EnhancedTwentyOneSameQWeighted (Theta) in
theorem eventually_manuscriptWSeed_parent_scale_le_theta (r : ℝ) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t,
      let b := t.1 * t.2 * q
      let U := manuscriptPrimeLevel N t / (b : ℝ)
      (wuSingularSeries N / Real.log N) * ((N : ℝ) / b / Real.log U) ≤
        ((1 + r) / 4) * Theta N (manuscriptPrimeLevel N t) {b} (fun _ => 1) := by
  filter_upwards [eventually_corner_parent_scale_le_theta r hr, eventually_ge_atTop (2 : ℕ)] with N h hN
  intro E t ht q hq
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted (by omega) ht hq
  exact h _ _ hb hU

open P2EnhancedTwentyOneSameQWeighted (Theta) in
open P2SeedOmegaLiteralFunctional (badMassLog) in
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral) in
/-- The D5- mass in the parent's exact Theta units, before the positive
product constant is applied. -/
theorem eventually_manuscriptWSeedCornerMass_le_theta (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E, ∀ q ∈ manuscriptWSeedPrimes N t,
      let b := t.1 * t.2 * q
      (wuSingularSeries N / Real.log N) * manuscriptWSeedCornerMass N t q ≤
        (omegaCap * (227 / 50) / 4 * badMassLog + epsilon) *
          Theta N (manuscriptPrimeLevel N t) {b} (fun _ => 1) := by
  let A := omegaCap * badMassLog
  have hA : 0 ≤ A := by
    apply mul_nonneg omegaCap_positive.le
    rw [← manuscriptWSeedCornerIntegral_eq_badMassLog]
    apply setIntegral_nonneg (measurableSet_primeAffineGateRegion _ _)
    intro x hx
    obtain ⟨h₀, h₁, _, _⟩ := (manuscriptWSeedCornerDomain_iff x).mp hx
    have hx₀ : 0 < x 0 := (by norm_num : (0 : ℝ) < 50 / 227).trans h₀
    exact div_nonneg zero_le_one (mul_nonneg hx₀.le (hx₀.trans h₁).le)
  let C := 1 + (227 / 50) / 4 * (A + 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  let r := min 1 (epsilon / C)
  have hr : 0 < r := lt_min zero_lt_one (div_pos heps hC)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrC : r * C ≤ epsilon := (le_div_iff₀ hC).mp (min_le_right _ _)
  have hbudget : (A + r) * ((1 + r) * (227 / 50) / 4) ≤
      omegaCap * (227 / 50) / 4 * badMassLog + epsilon := by
    have hrSq := mul_le_mul_of_nonneg_left hr1 hr.le
    change _ ≤ _ + epsilon
    rw [show omegaCap * (227 / 50) / 4 * badMassLog = A * (227 / 50) / 4 by
      dsimp only [A]; ring]
    dsimp only [C] at hrC
    nlinarith only [hrSq, hrC, hr.le]
  filter_upwards [eventually_manuscriptWSeedCornerMass_le_original_log r hr,
    eventually_manuscriptWSeed_parent_scale_le_theta r hr, eventually_ge_atTop (4 : ℕ)]
    with N hmass hnormN hN
  intro E t ht q hq
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let U := Q / (b : ℝ)
  let z := seedCutoff Q b (227 / 50)
  let theta := Theta N Q {b} (fun _ => 1)
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted (by omega) ht hq
  have hCN := (wuSingularSeries_pos N (by omega)).le
  have hlogN := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < N)
  have hlogz : Real.log z = (1 / (227 / 50 : ℝ)) * Real.log U :=
    Real.log_rpow (zero_lt_one.trans hU) _
  have htheta : 0 ≤ theta :=
    (P2EnhancedTwentyOneSameQWeighted.Theta_pos hN Q {b} (fun _ => 1)
      (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hb) (fun _ _ => zero_le_one)
      (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hU)
      ⟨b, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hnorm : wuSingularSeries N / Real.log N * ((N : ℝ) / b / Real.log z) ≤
      ((1 + r) * (227 / 50) / 4) * theta := by
    calc
      _ = (227 / 50) * (wuSingularSeries N / Real.log N * ((N : ℝ) / b / Real.log U)) := by
        rw [hlogz]
        ring
      _ ≤ (227 / 50) * (((1 + r) / 4) * theta) :=
        mul_le_mul_of_nonneg_left (hnormN E t ht q hq) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ (wuSingularSeries N / Real.log N) * ((A + r) * ((N : ℝ) / b / Real.log z)) :=
      mul_le_mul_of_nonneg_left (hmass E t ht q hq) (div_nonneg hCN hlogN.le)
    _ = (A + r) * (wuSingularSeries N / Real.log N * ((N : ℝ) / b / Real.log z)) := by ring
    _ ≤ (A + r) * (((1 + r) * (227 / 50) / 4) * theta) :=
      mul_le_mul_of_nonneg_left hnorm (add_nonneg hA hr.le)
    _ = ((A + r) * ((1 + r) * (227 / 50) / 4)) * theta := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget htheta

end

end ImbalancedChen.P5U6CausalLevelGeometry
