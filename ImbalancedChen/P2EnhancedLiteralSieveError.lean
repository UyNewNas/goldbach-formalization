import ImbalancedChen.P2EnhancedTwentyOneSourceComparison
import MathlibNt.Wu2008DoubleSieve.LocalProductTail

/-!
An exceptional output for removing the old mask either repeats a prime of
the marked divisor in the complement or is itself a prime divisor of N.
The bound counts ordered tuples over those outputs.
-/

namespace ImbalancedChen.P2EnhancedLiteralSieveError

noncomputable section

open Finset Wu2008DoubleSieve
open scoped Classical

/-- An output set covering every failure of coprimality with the old mask. -/
def exceptionalOutputs (N d : ℕ) : Finset ℕ :=
  (omega3BadComplements N d).image (fun m => N - m) ∪ N.primeFactors

theorem mem_exceptionalOutputs {N d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hpN : p < N) (hdiv : d ∣ N - p)
    (hbad : ¬ (d * N).Coprime ((N - p) / d)) :
    p ∈ exceptionalOutputs N d := by
  obtain ⟨q, hq, hmask, hres⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hm : q ∣ N - p := by
    simpa only [Nat.mul_div_cancel' hdiv] using dvd_mul_of_dvd_right hres d
  rcases hq.dvd_mul.mp hmask with hqd | hqN
  · apply mem_union_left
    apply mem_image.mpr
    refine ⟨N - p, mem_filter.mpr ⟨mem_range.mpr (by omega),
      (Nat.sub_pos_of_lt hpN).ne', q, Nat.mem_primeFactors.mpr ⟨hq, hqd, hd.ne'⟩,
      (Nat.dvd_div_iff_mul_dvd hdiv).mp hres⟩, by omega⟩
  · apply mem_union_right
    have hqp : q ∣ p := by
      have hsub := Nat.dvd_sub hqN hm
      rwa [show N - (N - p) = p by omega] at hsub
    rcases (Nat.dvd_prime hp).mp hqp with h | h
    · exact (hq.ne_one h).elim
    · exact Nat.mem_primeFactors.mpr ⟨hp, h ▸ hqN, by omega⟩

theorem exceptionalOutputs_card_le {N d : ℕ} {eta : ℝ}
    (hN : 1 < N) (hd : 0 < d) (hdN : d ≤ N) (heta : 0 < eta)
    (hold : ∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ))
    (hsize : (d : ℝ) * (N : ℝ) ^ eta ≤ N) :
    ((exceptionalOutputs N d).card : ℝ) ≤
      (1 / eta + Real.log N / Real.log 2) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ eta) := by
  have hsum : ((exceptionalOutputs N d).card : ℝ) ≤
      (∑ q ∈ d.primeFactors, ((N / (d * q) : ℕ) : ℝ)) + N.primeFactors.card := by
    exact_mod_cast (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans (omega3_bad_complements_card_le N d)) le_rfl)
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogN := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)
  have hcard := (le_div_iff₀ hlog2).mpr
    (primeFactors_card_mul_log_two_le N (by omega))
  let A := (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ eta)
  have hA : 1 ≤ A := (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hsize)
  have hfloor : (∑ q ∈ d.primeFactors, ((N / (d * q) : ℕ) : ℝ)) ≤ (1 / eta) * A := by
    simpa only [A, mul_div_assoc] using (omega3_bad_floor_sum_le hN hd hdN heta hold)
  calc
    _ ≤ (1 / eta) * A + Real.log N / Real.log 2 := hsum.trans (add_le_add hfloor hcard)
    _ ≤ (1 / eta) * A + (Real.log N / Real.log 2) * A :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hA)
    _ = _ := by dsimp [A]; ring

/-- The original positive output, tested for literal roughness after all
specified primes have been divided off. The mask 1 imposes every prime test. -/
def literalCarrier (N D : ℕ) (z : ℝ) : Finset ℕ :=
  sieveCarrier N D 1 z

def literalCount (N D : ℕ) (z : ℝ) : ℝ :=
  ((literalCarrier N D z).card : ℝ)

theorem mem_literalCarrier_iff {N D p : ℕ} {z : ℝ}
    (hN : 4 ≤ N) (he : Even N) :
    p ∈ literalCarrier N D z ↔
      p < N ∧ p.Prime ∧ D ∣ N - p ∧
        ∀ q : ℕ, q.Prime → (q : ℝ) < z → ¬ q ∣ (N - p) / D := by
  unfold literalCarrier sieveCarrier
  rw [mem_filter, mem_range]
  exact ⟨fun ⟨h, hp, hd, hs⟩ =>
    ⟨omega3_prime_output_lt hN he hp (by omega), hp, hd,
      fun q hq => hs q hq (Nat.coprime_one_right q)⟩,
    fun ⟨h, hp, hd, hs⟩ => ⟨by omega, hp, hd, fun q hq _ => hs q hq⟩⟩

/-- The actual manuscript family of positive marked quotients. -/
def markedQuotients (N d : ℕ) : Finset ℕ :=
  ((range N).filter (fun p => p.Prime ∧ d ∣ N - p)).image (fun p => (N - p) / d)

/-- Counting prime outputs is exactly summing the literal Q_a(z;n)
indicator over the marked quotient family. -/
theorem literalCount_eq_markedQuotients {N d a : ℕ} {z : ℝ}
    (hN : 4 ≤ N) (he : Even N) :
    literalCount N (d * a) z =
      (((markedQuotients N d).filter (fun n => a ∣ n ∧
        ∀ q : ℕ, q.Prime → (q : ℝ) < z → ¬q ∣ n / a)).card : ℝ) := by
  let f := fun p : ℕ => (N - p) / d
  have heq : (literalCarrier N (d * a) z).image f =
      (markedQuotients N d).filter (fun n => a ∣ n ∧
        ∀ q : ℕ, q.Prime → (q : ℝ) < z → ¬q ∣ n / a) := by
    ext n
    constructor
    · intro hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      obtain ⟨hpN, hpp, hdiv, hs⟩ := (mem_literalCarrier_iff hN he).mp hp
      have hd := (dvd_mul_right d a).trans hdiv
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr hpN, hpp, hd⟩, rfl⟩,
        (Nat.dvd_div_iff_mul_dvd hd).mpr hdiv, by simpa only [f, Nat.div_div_eq_div_mul] using hs⟩
    · intro hn
      obtain ⟨hn, ha, hs⟩ := mem_filter.mp hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      obtain ⟨hpN, hpp, hd⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨p, (mem_literalCarrier_iff hN he).mpr
        ⟨mem_range.mp hpN, hpp, (Nat.dvd_div_iff_mul_dvd hd).mp ha,
          by simpa only [Nat.div_div_eq_div_mul] using hs⟩, rfl⟩
  have hinj : Set.InjOn f (literalCarrier N (d * a) z) := by
    intro p hp p' hp' h
    obtain ⟨hpN, _, hdiv, _⟩ := (mem_literalCarrier_iff hN he).mp hp
    obtain ⟨hpN', _, hdiv', _⟩ := (mem_literalCarrier_iff hN he).mp hp'
    have hm := congrArg (d * ·) h
    dsimp only [f] at hm
    rw [Nat.mul_div_cancel' ((dvd_mul_right d a).trans hdiv),
      Nat.mul_div_cancel' ((dvd_mul_right d a).trans hdiv')] at hm
    omega
  unfold literalCount
  rw [← heq, card_image_of_injOn hinj]

private theorem quotient_dvd_old {m d a : ℕ} (hdiv : d * a ∣ m) :
    m / (d * a) ∣ m / d := by
  obtain ⟨k, rfl⟩ := hdiv
  by_cases hd : d = 0
  · simp [hd]
  by_cases ha : a = 0
  · simp [ha]
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
    ← Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.mul_pos
      (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero ha))]
  exact dvd_mul_left _ _

/-- With a clean marked quotient, removing the old mask changes no tests,
even after an additional ordered prime tuple has been divided off. -/
theorem sifted_old_iff_literal {N d a p : ℕ} {z : ℝ}
    (hdiv : d * a ∣ N - p) (hclean : (d * N).Coprime ((N - p) / d)) :
    Sifted (d * N) ((N - p) / (d * a)) z ↔ Sifted 1 ((N - p) / (d * a)) z := by
  constructor
  · intro hs q hq _ hqz hqdiv
    have hqn := hqdiv.trans (quotient_dvd_old hdiv)
    have hqc : q.Coprime (d * N) := by
      by_contra h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨q, hq, not_not.mp (hq.coprime_iff_not_dvd.not.mp h), hqn⟩) hclean
    exact hs q hq hqc hqz hqdiv
  · exact fun hs q hq _ hqz => hs q hq (Nat.coprime_one_right q) hqz

/-- A pair of counts that agree outside the exceptional outputs has the
same uniform error in either direction. Every ordered label survives the
fibre bound. -/
theorem labelled_count_difference {L : Type*} {N d r : ℕ} {eta : ℝ}
    (X : Finset L) (t : L → Fin r → ℕ) (A B : L → Finset ℕ)
    (hN : 1 < N) (heta : 0 < eta) (hinj : Set.InjOn t X)
    (hout : ∀ x ∈ X, ∀ p ∈ A x ∪ B x, p < N ∧
      ∀ j, (t x j).Prime ∧ t x j ∣ N - p ∧ (N : ℝ) ^ eta ≤ (t x j : ℝ))
    (hagree : ∀ x ∈ X, ∀ p ∉ exceptionalOutputs N d, p ∈ A x ↔ p ∈ B x) :
    |(∑ x ∈ X, ((A x).card : ℝ)) - ∑ x ∈ X, ((B x).card : ℝ)| ≤
      (1 / eta) ^ r * (exceptionalOutputs N d).card := by
  classical
  let E := exceptionalOutputs N d
  let S := X.sigma (fun x => A x ∪ B x)
  have hS := omega3_labels_card_le_allowed_outputs
    (S := S) (out := fun x => x.2) (t := fun x => t x.1) (E := E)
    (by
      intro x hx y hy heq
      obtain ⟨hxp, hxl⟩ := mem_sigma.mp hx
      obtain ⟨hyp, hyl⟩ := mem_sigma.mp hy
      exact Sigma.ext (hinj hxp hyp (congrArg Prod.snd heq))
        (heq_of_eq (congrArg Prod.fst heq)))
    hN heta
    (fun x hx => (hout _ (mem_sigma.mp hx).1 _ (mem_sigma.mp hx).2).1)
    (fun x hx => (hout _ (mem_sigma.mp hx).1 _ (mem_sigma.mp hx).2).2)
  let T := S.filter (fun x => x.2 ∈ E)
  have hforward (U V : L → Finset ℕ)
      (hU : ∀ x ∈ X, U x ⊆ A x ∪ B x)
      (hc : ∀ x ∈ X, ∀ p ∉ E, p ∈ U x → p ∈ V x) :
      (∑ x ∈ X, ((U x).card : ℝ)) ≤ (∑ x ∈ X, ((V x).card : ℝ)) + (T.card : ℝ) := by
    have hsub : X.sigma U ⊆ (X.sigma V) ∪ T := by
      intro x hx
      obtain ⟨hxX, hxU⟩ := mem_sigma.mp hx
      by_cases hbad : x.2 ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sigma.mpr ⟨hxX, hU _ hxX hxU⟩, hbad⟩)
      · exact mem_union_left _ (mem_sigma.mpr ⟨hxX, hc _ hxX _ hbad hxU⟩)
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    exact_mod_cast (by simpa only [card_sigma] using hh)
  have hAB := hforward A B (fun _ _ => subset_union_left)
    (fun x hx p hp => (hagree x hx p hp).mp)
  have hBA := hforward B A (fun _ _ => subset_union_right)
    (fun x hx p hp => (hagree x hx p hp).mpr)
  change (T.card : ℝ) ≤ _ at hS
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hS

/-- Compare a literal tuple count with the old count that used only
appended primes coprime to N and sifted modulo d*N. -/
theorem masked_tuple_sum_difference {L : Type*} {N d r : ℕ} {eta : ℝ}
    (X : Finset L) (t : L → Fin r → ℕ) (D : L → ℕ) (z : L → ℝ)
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hinj : Set.InjOn t X)
    (ht : ∀ x ∈ X, ∀ j, (t x j).Prime ∧ t x j ∣ D x ∧ (N : ℝ) ^ eta ≤ (t x j : ℝ)) :
    |(∑ x ∈ X, if ∀ j, (t x j).Coprime N then
          ((sieveCarrier N (d * D x) (d * N) (z x)).card : ℝ) else 0) -
        ∑ x ∈ X, literalCount N (d * D x) (z x)| ≤
      (1 / eta) ^ r * (exceptionalOutputs N d).card := by
  classical
  let A := fun x => if ∀ j, (t x j).Coprime N then sieveCarrier N (d * D x) (d * N) (z x) else ∅
  have hA (x : L) :
      ((A x).card : ℝ) = if ∀ j, (t x j).Coprime N then
        ((sieveCarrier N (d * D x) (d * N) (z x)).card : ℝ) else 0 := by
    unfold A
    split_ifs <;> simp
  simp only [← hA]
  apply labelled_count_difference X t A (fun x => literalCarrier N (d * D x) (z x))
    (show 1 < N by omega) heta hinj
  · intro x hx p hp
    have hpd : p < N ∧ d * D x ∣ N - p := by
      rcases mem_union.mp hp with hp | hp
      · have hpm : p ∈ sieveCarrier N (d * D x) (d * N) (z x) := by
          dsimp [A] at hp
          split_ifs at hp
          · exact hp
          · exact (notMem_empty p hp).elim
        obtain ⟨hpr, hpp, hdiv, _⟩ := mem_filter.mp hpm
        exact ⟨omega3_prime_output_lt hN he hpp (by simpa using hpr), hdiv⟩
      · have h := (mem_literalCarrier_iff hN he).mp hp
        exact ⟨h.1, h.2.2.1⟩
    refine ⟨hpd.1, fun j => ?_⟩
    obtain ⟨hpj, hdiv, hlarge⟩ := ht x hx j
    exact ⟨hpj, (hdiv.trans (dvd_mul_left (D x) d)).trans hpd.2, hlarge⟩
  · intro x hx p hbad
    have hclean (hpN : p < N) (hp : p.Prime) (hdiv : d * D x ∣ N - p) :
        (d * N).Coprime ((N - p) / d) := by
      by_contra h
      exact hbad (mem_exceptionalOutputs hd hp hpN ((dvd_mul_right d (D x)).trans hdiv) h)
    constructor
    · intro hp
      have hp' : p ∈ sieveCarrier N (d * D x) (d * N) (z x) := by
        dsimp [A] at hp
        split_ifs at hp
        · exact hp
        · exact (notMem_empty p hp).elim
      obtain ⟨hr, hpp, hdiv, hs⟩ := mem_filter.mp hp'
      have hpN := omega3_prime_output_lt hN he hpp (by simpa using hr)
      exact mem_filter.mpr ⟨hr, hpp, hdiv, (sifted_old_iff_literal hdiv
        (hclean hpN hpp hdiv)).mp hs⟩
    · intro hp
      have hp' := (mem_literalCarrier_iff hN he).mp hp
      obtain ⟨hr, hpp, hdiv, hs⟩ :=
        mem_filter.mp (show p ∈ sieveCarrier N (d * D x) 1 (z x) from hp)
      have hc := hclean hp'.1 hpp hdiv
      have hall : ∀ j, (t x j).Coprime N := by
        intro j
        obtain ⟨hq, hqD, _⟩ := ht x hx j
        have hqd : t x j ∣ (N - p) / d :=
          (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right d (D x)).trans hdiv)).mpr
            ((Nat.mul_dvd_mul_iff_left hd).mpr hqD |>.trans hdiv)
        apply hq.coprime_iff_not_dvd.mpr
        intro hqN
        exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨t x j, hq, hqN.trans (dvd_mul_left N d), hqd⟩) hc
      dsimp [A]
      rw [if_pos hall]
      exact mem_filter.mpr ⟨hr, hpp, hdiv, (sifted_old_iff_literal hdiv hc).mpr hs⟩

end

end ImbalancedChen.P2EnhancedLiteralSieveError
