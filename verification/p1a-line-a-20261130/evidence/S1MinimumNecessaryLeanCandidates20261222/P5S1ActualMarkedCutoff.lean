import ImbalancedChen.ChenQuotientPrimeSource
import Mathlib.Tactic.Linarith

/-!
S1/F079 actual marked weak-cutoff transfer, candidate source.
No numerical table, external axiom, or assumed H/h assertion.
-/

namespace ImbalancedChen.P5S1ActualMarkedCutoff
noncomputable section
open scoped BigOperators
open Classical

def leastPrimeStrip (N b : ℕ) (lo hi : ℝ) : Finset ℕ :=
  (chenQuotientPrimeSource N b).filter
    (fun q => q ≠ 1 ∧ lo ≤ (q.minFac : ℝ) ∧ (q.minFac : ℝ) < hi)

theorem sifted_mono {N b : ℕ} {lo hi : ℝ} (h : lo ≤ hi) :
    chenSiftedQuotientPrimeSource N b hi ⊆ chenSiftedQuotientPrimeSource N b lo := by
  intro q hq
  obtain ⟨hsrc, hr⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hsrc, fun p hp hd => h.trans (hr p hp hd)⟩

theorem sifted_sdiff_eq_leastPrimeStrip (N b : ℕ) (lo hi : ℝ) :
    chenSiftedQuotientPrimeSource N b lo \ chenSiftedQuotientPrimeSource N b hi =
      leastPrimeStrip N b lo hi := by
  ext q
  simp only [chenSiftedQuotientPrimeSource, leastPrimeStrip, Finset.mem_sdiff,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨hq, hlo⟩, hnhi⟩
    have hne : q ≠ 1 := by
      intro h
      subst q
      exact hnhi ⟨hq, fun p hp hd => (hp.not_dvd_one hd).elim⟩
    have hp : Nat.Prime q.minFac := Nat.minFac_prime hne
    have hd : q.minFac ∣ q := Nat.minFac_dvd q
    refine ⟨hq, hne, hlo _ hp hd, lt_of_not_ge ?_⟩
    intro hmin
    apply hnhi
    refine ⟨hq, ?_⟩
    intro r hr hdr
    have hle : (q.minFac : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.minFac_le_of_dvd hr.two_le hdr
    exact hmin.trans hle
  · rintro ⟨hq, hne, hlo, hhi⟩
    refine ⟨⟨hq, ?_⟩, ?_⟩
    · intro r hr hdr
      have hle : (q.minFac : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast Nat.minFac_le_of_dvd hr.two_le hdr
      exact hlo.trans hle
    · rintro ⟨_, hr⟩
      exact (not_le_of_gt hhi) (hr _ (Nat.minFac_prime hne) (Nat.minFac_dvd q))

theorem card_sifted_eq_add_strip {N b : ℕ} {lo hi : ℝ} (h : lo ≤ hi) :
    (chenSiftedQuotientPrimeSource N b lo).card =
      (chenSiftedQuotientPrimeSource N b hi).card + (leastPrimeStrip N b lo hi).card := by
  have hcard := Finset.card_sdiff_add_card_eq_card (sifted_mono (N := N) (b := b) h)
  rw [sifted_sdiff_eq_leastPrimeStrip] at hcard
  exact hcard.symm.trans (Nat.add_comm _ _)

/-- Same additive-prime fibre under appending one actual factor.
The true child modulus is B*r, including if the two factors overlap. -/
theorem mul_mem_quotient_iff {N b r k : ℕ} (hb : 0 < b) (hr : 0 < r) :
    r * k ∈ chenQuotientPrimeSource N b ↔
      k ∈ chenQuotientPrimeSource N (b * r) := by
  change r * k ∈ (chenQuotientPrimeCarrier N b).image (fun P => (N - P) / b) ↔
    k ∈ (chenQuotientPrimeCarrier N (b * r)).image (fun P => (N - P) / (b * r))
  constructor
  · intro hk
    obtain ⟨P, hP, hEq⟩ := Finset.mem_image.mp hk
    obtain ⟨hc, hd⟩ := mem_chenQuotientPrimeCarrier.mp hP
    have hprod : (b * r) * k = N - P := by
      rw [mul_assoc, ← hEq]
      exact Nat.mul_div_cancel' hd
    have hd' : b * r ∣ N - P := ⟨k, hprod.symm⟩
    refine Finset.mem_image.mpr ⟨P, mem_chenQuotientPrimeCarrier.mpr ⟨hc, hd'⟩, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hb hr)
    exact (Nat.mul_div_cancel' hd').trans hprod.symm
  · intro hk
    obtain ⟨P, hP, hEq⟩ := Finset.mem_image.mp hk
    obtain ⟨hc, hd⟩ := mem_chenQuotientPrimeCarrier.mp hP
    have hd' : b ∣ N - P := (dvd_mul_right b r).trans hd
    refine Finset.mem_image.mpr ⟨P, mem_chenQuotientPrimeCarrier.mpr ⟨hc, hd'⟩, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hb
    calc
      b * ((N - P) / b) = N - P := Nat.mul_div_cancel' hd'
      _ = (b * r) * ((N - P) / (b * r)) := (Nat.mul_div_cancel' hd).symm
      _ = b * (r * k) := by rw [hEq, mul_assoc]

theorem minFac_mul_eq_iff {r k : ℕ} (hr : Nat.Prime r) (hk : 0 < k) :
    (r * k).minFac = r ↔ ChenPrimeRough (r : ℝ) k := by
  constructor
  · intro hm p hp hd
    have hp' : p ∣ r * k := hd.trans (dvd_mul_left k r)
    have hle : (r * k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hp'
    rw [hm] at hle
    exact_mod_cast hle
  · intro hrough
    have hle : (r * k).minFac ≤ r :=
      Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r k)
    have hrk : r ≤ r * k := by
      simpa using Nat.mul_le_mul_left r (Nat.succ_le_of_lt hk)
    have hne : r * k ≠ 1 := by
      have hh := hr.two_le.trans hrk
      exact ne_of_gt (lt_of_lt_of_le (by decide : 1 < 2) hh)
    have hp : Nat.Prime (r * k).minFac := Nat.minFac_prime hne
    obtain hd | hd := hp.dvd_mul.mp (Nat.minFac_dvd (r * k))
    · have he := (Nat.dvd_prime_two_le hr hp.two_le).mp hd
      exact he
    · apply le_antisymm hle
      exact_mod_cast hrough _ hp hd

def primeBand (N : ℕ) (lo hi : ℝ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun r => Nat.Prime r ∧ lo ≤ (r : ℝ) ∧ (r : ℝ) < hi)

def childFibre (N b r : ℕ) : Finset ℕ :=
  (chenSiftedQuotientPrimeSource N (b * r) (r : ℝ)).image (fun k => r * k)

theorem mem_childFibre {N b r q : ℕ} (hb : 0 < b) (hr : Nat.Prime r) :
    q ∈ childFibre N b r ↔ q ∈ chenQuotientPrimeSource N b ∧ q.minFac = r := by
  change q ∈ (chenSiftedQuotientPrimeSource N (b * r) (r : ℝ)).image
    (fun k => r * k) ↔ _
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hsrc, hrough⟩ := Finset.mem_filter.mp hk
    exact ⟨(mul_mem_quotient_iff hb hr.pos).mpr hsrc,
      (minFac_mul_eq_iff hr (chenQuotientPrimeSource_data hsrc).1).mpr hrough⟩
  · rintro ⟨hq, hm⟩
    have hd : r ∣ q := by rw [← hm]; exact Nat.minFac_dvd q
    obtain ⟨k, rfl⟩ := hd
    have hsrc := (mul_mem_quotient_iff hb hr.pos).mp hq
    have hrough := (minFac_mul_eq_iff hr (chenQuotientPrimeSource_data hsrc).1).mp hm
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hsrc, hrough⟩, rfl⟩

theorem strip_eq_biUnion (N b : ℕ) (lo hi : ℝ) (hb : 0 < b) :
    leastPrimeStrip N b lo hi = (primeBand N lo hi).biUnion (childFibre N b) := by
  ext q
  simp only [leastPrimeStrip, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hq, hn, hlo, hhi⟩
    have hp : Nat.Prime q.minFac := Nat.minFac_prime hn
    obtain ⟨hpos, hN, _⟩ := chenQuotientPrimeSource_data hq
    refine ⟨q.minFac, ?_, (mem_childFibre hb hp).mpr ⟨hq, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.minFac_le hpos).trans hN)), hp, hlo, hhi⟩
  · rintro ⟨r, hr, hq⟩
    obtain ⟨_, hp, hlo, hhi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hsrc, hmin⟩ := (mem_childFibre hb hp).mp hq
    have hn : q ≠ 1 := by
      intro h
      subst q
      have h1 : r = 1 := by simpa using hmin.symm
      exact hp.ne_one h1
    exact ⟨hsrc, hn, by simpa only [hmin] using hlo, by simpa only [hmin] using hhi⟩

/-- A physical Buchstab child is identified by the unique least prime.
The unit stays in the stricter anchor and does not occur in the strip. -/
theorem card_strip_eq_sum_children (N b : ℕ) (lo hi : ℝ) (hb : 0 < b) :
    (leastPrimeStrip N b lo hi).card =
      ∑ r ∈ primeBand N lo hi, (chenSiftedQuotientPrimeSource N (b * r) (r : ℝ)).card := by
  have hdisj : (↑(primeBand N lo hi) : Set ℕ).PairwiseDisjoint (childFibre N b) := by
    intro r hr s hs hrs
    have hpr := (Finset.mem_filter.mp (show r ∈ primeBand N lo hi from hr)).2.1
    have hps := (Finset.mem_filter.mp (show s ∈ primeBand N lo hi from hs)).2.1
    refine Finset.disjoint_left.mpr ?_
    intro q hqr hqs
    exact hrs (((mem_childFibre hb hpr).mp hqr).2.symm.trans
      ((mem_childFibre hb hps).mp hqs).2)
  rw [strip_eq_biUnion N b lo hi hb, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro r hr
  have hp := (Finset.mem_filter.mp hr).2.1
  unfold childFibre
  apply Finset.card_image_of_injOn
  intro k _ j _ h
  exact Nat.eq_of_mul_eq_mul_left hp.pos h

variable {ι : Type*} [DecidableEq ι]

def markedCount (N : ℕ) (T : Finset ι) (B : ι → ℕ) (σ z : ι → ℝ) : ℝ :=
  ∑ t ∈ T, σ t * (chenSiftedQuotientPrimeSource N (B t) (z t)).card

def markedStrip (N : ℕ) (T : Finset ι) (B : ι → ℕ) (σ lo hi : ι → ℝ) : ℝ :=
  ∑ t ∈ T, σ t * (leastPrimeStrip N (B t) (lo t) (hi t)).card

theorem markedCount_eq_add_strip (N : ℕ) (T : Finset ι) (B : ι → ℕ)
    (σ lo hi : ι → ℝ) (h : ∀ t ∈ T, lo t ≤ hi t) :
    markedCount N T B σ lo = markedCount N T B σ hi + markedStrip N T B σ lo hi := by
  unfold markedCount markedStrip
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← mul_add, ← Nat.cast_add, ← card_sifted_eq_add_strip (h t ht)]

/-- Labelwise exact Buchstab split on the original receiver; no collapse of
different parent labels with equal multipliers. Use the same physical Q on
both sides by supplying its two actual cutoffs as functions of the label. -/
theorem marked_exact_buchstab_split (N : ℕ) (T : Finset ι) (B : ι → ℕ)
    (σ lo hi : ι → ℝ) (hb : ∀ t ∈ T, 0 < B t) (h : ∀ t ∈ T, lo t ≤ hi t) :
    markedCount N T B σ lo = markedCount N T B σ hi +
      ∑ t ∈ T, σ t *
        ((∑ r ∈ primeBand N (lo t) (hi t),
          (chenSiftedQuotientPrimeSource N (B t * r) (r : ℝ)).card) : ℝ) := by
  rw [markedCount_eq_add_strip N T B σ lo hi h]
  congr 1
  unfold markedStrip
  apply Finset.sum_congr rfl
  intro t ht
  rw [card_strip_eq_sum_children N (B t) (lo t) (hi t) (hb t ht)]


theorem markedCount_antitone (N : ℕ) (T : Finset ι) (B : ι → ℕ) (σ lo hi : ι → ℝ)
    (hσ : ∀ t ∈ T, 0 ≤ σ t) (h : ∀ t ∈ T, lo t ≤ hi t) :
    markedCount N T B σ hi ≤ markedCount N T B σ lo := by
  unfold markedCount
  apply Finset.sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (hσ t ht)
  exact_mod_cast Finset.card_le_card (sifted_mono (N := N) (b := B t) (h t ht))

/-- The fixed strict ordinary comparisons and positive strip fee are local
count inputs, not a hypothesis on the sought weak count or feedback table. -/
theorem marked_weak_cutoff_of_strict (N : ℕ) (T : Finset ι) (B : ι → ℕ)
    (σ lo lowerStrict target : ι → ℝ) (lowerBudget upperBudget stripFee : ℝ)
    (hσ : ∀ t ∈ T, 0 ≤ σ t) (hlo : ∀ t ∈ T, lo t ≤ target t)
    (hlower : ∀ t ∈ T, lowerStrict t ≤ target t)
    (hOrdinaryLower : lowerBudget ≤ markedCount N T B σ lowerStrict)
    (hOrdinaryUpper : markedCount N T B σ lo ≤ upperBudget)
    (hPositiveStrip : markedStrip N T B σ lowerStrict target ≤ stripFee) :
    lowerBudget - stripFee ≤ markedCount N T B σ target ∧
      markedCount N T B σ target ≤ upperBudget := by
  have hsplit := markedCount_eq_add_strip N T B σ lowerStrict target hlower
  constructor
  · linarith only [hsplit, hOrdinaryLower, hPositiveStrip]
  · exact (markedCount_antitone N T B σ lo target hσ hlo).trans hOrdinaryUpper

end
end ImbalancedChen.P5S1ActualMarkedCutoff
