import ImbalancedChen.P2EnhancedLiteralTwentyOneComparison
import MathlibNt.Wu2008DoubleSieve.SquareExceptions

/-!
The endpoint and squarefree corrections are charged on the positive
marked quotient (N-p)/d, retaining the reciprocal 1/d. The ordered
tuple multiplicity is counted over the exceptional prime outputs.
-/

namespace ImbalancedChen.P2EnhancedTwentyOneTrimError

noncomputable section

open Finset Wu2008DoubleSieve
open P2EnhancedLiteralSieveError
open scoped Classical

private def endpointPrimes (H : Finset ℝ) (z : ℝ) : Finset ℕ :=
  (H.image fun x => ⌊x⌋₊).filter (fun q => q.Prime ∧ z ≤ (q : ℝ))

private theorem mem_endpointPrimes {H : Finset ℝ} {z : ℝ} {q : ℕ}
    (hq : q.Prime) (hz : z ≤ (q : ℝ)) (hH : (q : ℝ) ∈ H) : q ∈ endpointPrimes H z :=
  mem_filter.mpr ⟨mem_image.mpr ⟨(q : ℝ), hH, Nat.floor_natCast q⟩, hq, hz⟩

private def endpointQuotients (M : ℕ) (H : Finset ℝ) (z : ℝ) : Finset ℕ :=
  (endpointPrimes H z).biUnion (fun q => (Ioc 0 M).filter (fun n => q ∣ n))

private theorem endpointQuotients_card_le (M : ℕ) (H : Finset ℝ) {z : ℝ} (hz : 0 < z) :
    ((endpointQuotients M H z).card : ℝ) ≤ (H.card : ℝ) * M / z := by
  have hcard : (endpointPrimes H z).card ≤ H.card :=
    (card_filter_le _ _).trans card_image_le
  calc
    _ ≤ ∑ q ∈ endpointPrimes H z, ((M / q : ℕ) : ℝ) := by
      unfold endpointQuotients
      exact_mod_cast (card_biUnion_le.trans_eq (by simp only [Nat.Ioc_filter_dvd_card_eq_div]))
    _ ≤ ∑ _q ∈ endpointPrimes H z, (M : ℝ) / z := by
      apply sum_le_sum
      intro q hq
      exact (Nat.cast_div_le (m := M) (n := q)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hz (mem_filter.mp hq).2.2)
    _ = (endpointPrimes H z).card * ((M : ℝ) / z) := by simp
    _ ≤ (H.card : ℝ) * ((M : ℝ) / z) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

private def quotientOutputs (N d : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range N).filter (fun p => d ∣ N - p ∧ (N - p) / d ∈ A)

private theorem quotientOutputs_card_le (N d : ℕ) (A : Finset ℕ) :
    (quotientOutputs N d A).card ≤ A.card := by
  apply card_le_card_of_injOn (fun p => (N - p) / d)
  · intro p hp
    exact (mem_filter.mp hp).2.2
  · intro p hp p' hp' h
    obtain ⟨hpn, hd, _⟩ := mem_filter.mp hp
    obtain ⟨hpn', hd', _⟩ := mem_filter.mp hp'
    have h1 := mem_range.mp hpn
    have h2 := mem_range.mp hpn'
    have hh := congrArg (d * ·) h
    dsimp only at hh
    rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd'] at hh
    omega

/-- The possible discrepancies from endpoint conventions, repeated
prefix primes and squareful marked quotients. -/
def trimExceptions (N d : ℕ) (H : Finset ℝ) (z : ℝ) : Finset ℕ :=
  exceptionalOutputs N d ∪ quotientOutputs N d
    (largePrimeSquareExceptions (N / d) z ∪ endpointQuotients (N / d) H z)

/-- An exact source carrier after removing squareful quotients and those
sharing a prime factor with the marked prefix. -/
def cleanCarrier (N d D : ℕ) (y : ℝ) : Finset ℕ :=
  (literalCarrier N D y).filter (fun p =>
    Squarefree ((N - p) / d) ∧ d.Coprime ((N - p) / d))

def cleanCount (N d D : ℕ) (y : ℝ) : ℝ :=
  ((cleanCarrier N d D y).card : ℝ)

theorem cleanCount_le_literalCount (N d D : ℕ) (y : ℝ) :
    cleanCount N d D y ≤ literalCount N D y := by
  unfold cleanCount cleanCarrier literalCount
  exact_mod_cast card_filter_le _ _

/-- The trimmed count is the literal manuscript indicator on the marked
quotient, restricted by the two arithmetic cleaning conditions. -/
theorem cleanCount_eq_markedQuotients {N d a : ℕ} {y : ℝ}
    (hN : 4 ≤ N) (he : Even N) :
    cleanCount N d (d * a) y =
      (((markedQuotients N d).filter (fun n => Squarefree n ∧ d.Coprime n ∧
        a ∣ n ∧ ∀ q : ℕ, q.Prime → (q : ℝ) < y → ¬q ∣ n / a)).card : ℝ) := by
  let f := fun p : ℕ => (N - p) / d
  have hinj : Set.InjOn f (cleanCarrier N d (d * a) y) := by
    intro p hp p' hp' h
    have hp0 := (mem_literalCarrier_iff hN he).mp (mem_filter.mp hp).1
    have hp1 := (mem_literalCarrier_iff hN he).mp (mem_filter.mp hp').1
    have hm := congrArg (d * ·) h
    dsimp only [f] at hm
    rw [Nat.mul_div_cancel' ((dvd_mul_right d a).trans hp0.2.2.1),
      Nat.mul_div_cancel' ((dvd_mul_right d a).trans hp1.2.2.1)] at hm
    have := hp0.1
    have := hp1.1
    omega
  have hmap : (cleanCarrier N d (d * a) y).image f =
      (markedQuotients N d).filter (fun n => Squarefree n ∧ d.Coprime n ∧
        a ∣ n ∧ ∀ q : ℕ, q.Prime → (q : ℝ) < y → ¬q ∣ n / a) := by
    ext n
    constructor
    · intro hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      obtain ⟨hp, hsf, hcop⟩ := mem_filter.mp hp
      obtain ⟨hpN, hpp, hdiv, hs⟩ := (mem_literalCarrier_iff hN he).mp hp
      have hd := (dvd_mul_right d a).trans hdiv
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr hpN, hpp, hd⟩, rfl⟩,
        hsf, hcop, (Nat.dvd_div_iff_mul_dvd hd).mpr hdiv,
        by simpa only [f, Nat.div_div_eq_div_mul] using hs⟩
    · intro hn
      obtain ⟨hn, hsf, hcop, ha, hs⟩ := mem_filter.mp hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      obtain ⟨hpN, hpp, hd⟩ := mem_filter.mp hp
      refine mem_image.mpr ⟨p, mem_filter.mpr ⟨?_, hsf, hcop⟩, rfl⟩
      exact (mem_literalCarrier_iff hN he).mpr
        ⟨mem_range.mp hpN, hpp, (Nat.dvd_div_iff_mul_dvd hd).mp ha,
          by simpa only [Nat.div_div_eq_div_mul] using hs⟩
  unfold cleanCount
  rw [← hmap, card_image_of_injOn hinj]

/-- Outside the exception set, a rough marked quotient is squarefree,
coprime to d, and has no prime divisor at the stated physical endpoints. -/
theorem trim_of_notMem {N d p : ℕ} {H : Finset ℝ} {z : ℝ}
    (hd : 0 < d) (hp : p.Prime) (hpN : p < N) (hdiv : d ∣ N - p)
    (hrough : Sifted 1 ((N - p) / d) z) (h : p ∉ trimExceptions N d H z) :
    (Squarefree ((N - p) / d) ∧ d.Coprime ((N - p) / d)) ∧
      ∀ q : ℕ, q.Prime → q ∣ (N - p) / d → (q : ℝ) ∉ H := by
  have hpos : 0 < (N - p) / d := by
    have hmul := Nat.mul_div_cancel' hdiv
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hmul
    omega
  have hle : (N - p) / d ≤ N / d := Nat.div_le_div_right (Nat.sub_le _ _)
  have hcop : d.Coprime ((N - p) / d) := by
    by_contra hc
    exact h (mem_union_left _ (mem_exceptionalOutputs hd hp hpN hdiv
      (fun hh => hc (hh.of_dvd_left (dvd_mul_right d N)))))
  constructor
  · refine ⟨?_, hcop⟩
    by_contra hs
    obtain ⟨q, hq, hlarge, hsq⟩ := exists_large_prime_square_of_sifted_not_squarefree
      (Nat.coprime_one_right _) hrough hs
    exact h (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hpN, hdiv,
      mem_union_left _ (mem_largePrimeSquareExceptions.mpr ⟨hpos, hle, q, hq, hlarge, hsq⟩)⟩))
  · intro q hq hqd hH
    have hz := le_of_not_gt (fun hz => hrough q hq (Nat.coprime_one_right _) hz hqd)
    exact h (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hpN, hdiv,
      mem_union_right _ (mem_biUnion.mpr ⟨q, mem_endpointPrimes hq hz hH,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos, hle⟩, hqd⟩⟩)⟩))

theorem trimExceptions_card_le {N d : ℕ} {eta : ℝ} (H : Finset ℝ)
    (hN : 1 < N) (hd : 0 < d) (hdN : d ≤ N) (heta : 0 < eta)
    (hlarge : ∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ))
    (hsize : (d : ℝ) * (N : ℝ) ^ eta ≤ N) (hz : 2 ≤ (N : ℝ) ^ eta) :
    ((trimExceptions N d H ((N : ℝ) ^ eta)).card : ℝ) ≤
      (1 / eta + Real.log N / Real.log 2 + 2 + H.card) *
        (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ eta) := by
  let z := (N : ℝ) ^ eta
  let M := N / d
  have hz0 : 0 < z := by dsimp [z]; linarith
  have hdiv : (M : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have hsub :
      ((quotientOutputs N d (largePrimeSquareExceptions M z ∪ endpointQuotients M H z)).card : ℝ) ≤
        (2 + (H.card : ℝ)) * M / z := by
    calc
      _ ≤ ((largePrimeSquareExceptions M z).card : ℝ) + (endpointQuotients M H z).card := by
        exact_mod_cast (quotientOutputs_card_le _ _ _).trans (card_union_le _ _)
      _ ≤ 2 * (M : ℝ) / z + (H.card : ℝ) * M / z :=
        add_le_add (largePrimeSquareExceptions_card_le M hz) (endpointQuotients_card_le M H hz0)
      _ = _ := by ring
  calc
    _ ≤ ((exceptionalOutputs N d).card : ℝ) +
        (quotientOutputs N d (largePrimeSquareExceptions M z ∪ endpointQuotients M H z)).card := by
      exact_mod_cast card_union_le _ _
    _ ≤ (1 / eta + Real.log N / Real.log 2) * (N : ℝ) / ((d : ℝ) * z) +
        (2 + (H.card : ℝ)) * M / z :=
      add_le_add (exceptionalOutputs_card_le hN hd hdN heta hlarge hsize) hsub
    _ ≤ (1 / eta + Real.log N / Real.log 2) * (N : ℝ) / ((d : ℝ) * z) +
        (2 + (H.card : ℝ)) * (N / (d : ℝ)) / z :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv (by positivity)) hz0.le)
    _ = _ := by dsimp only [z]; ring

/-!
The kept domains can use strict or closed endpoints. Inclusion from the
original half-open domains is required only when none of the selected
primes lies at a boundary of the five windows.
-/
theorem literal_sum_le_clean_sum_add {L : Type*} {N d r : ℕ} {eta : ℝ}
    (H : Finset ℝ) (X Y : Finset L) (t : L → Fin r → ℕ) (D : L → ℕ) (y : L → ℝ)
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hinj : Set.InjOn t X) (hy : ∀ l ∈ X, (N : ℝ) ^ eta ≤ y l)
    (hD : ∀ l ∈ X, Sifted 1 (D l) ((N : ℝ) ^ eta))
    (ht : ∀ l ∈ X, ∀ j, (t l j).Prime ∧ t l j ∣ D l ∧ (N : ℝ) ^ eta ≤ (t l j : ℝ))
    (hY : ∀ l ∈ X, (∀ j, (t l j : ℝ) ∉ H) → l ∈ Y) :
    (∑ l ∈ X, literalCount N (d * D l) (y l)) ≤
      (∑ l ∈ Y, cleanCount N d (d * D l) (y l)) +
        (1 / eta) ^ r * (trimExceptions N d H ((N : ℝ) ^ eta)).card := by
  let E := trimExceptions N d H ((N : ℝ) ^ eta)
  let A := X.sigma (fun l => literalCarrier N (d * D l) (y l))
  let B := Y.sigma (fun l => cleanCarrier N d (d * D l) (y l))
  let C := A.filter (fun x => x.2 ∈ E)
  have hA (x : Sigma (fun _ : L => ℕ)) (hx : x ∈ A) :=
    (mem_literalCarrier_iff hN he).mp (mem_sigma.mp hx).2
  have hE : (C.card : ℝ) ≤ (1 / eta) ^ r * E.card :=
    omega3_labels_card_le_allowed_outputs A (fun x => x.2) (fun x => t x.1) E
      (by
        intro x hx z hz heq
        exact Sigma.ext (hinj (mem_sigma.mp hx).1 (mem_sigma.mp hz).1 (congrArg Prod.snd heq))
          (heq_of_eq (congrArg Prod.fst heq)))
      (by omega) heta (fun x hx => (hA x hx).1)
      (by
        intro x hx j
        obtain ⟨hp, hdiv, hlarge⟩ := ht _ (mem_sigma.mp hx).1 j
        exact ⟨hp, (hdiv.trans (dvd_mul_left _ _)).trans (hA x hx).2.2.1, hlarge⟩)
  have hAB : A ⊆ B ∪ C := by
    intro x hx
    by_cases hxE : x.2 ∈ E
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, hxE⟩)
    · apply mem_union_left
      obtain ⟨hX, hcarrier⟩ := mem_sigma.mp hx
      obtain ⟨hpN, hp, hdiv, hr⟩ := hA x hx
      have hdiv' : d ∣ N - x.2 := (dvd_mul_right d (D x.1)).trans hdiv
      have hDdiv : D x.1 ∣ (N - x.2) / d := (Nat.dvd_div_iff_mul_dvd hdiv').mpr hdiv
      have hr' : Sifted 1 ((N - x.2) / (d * D x.1)) ((N : ℝ) ^ eta) :=
        fun q hq _ hz => hr q hq (hz.trans_le (hy _ hX))
      have hrough : Sifted 1 ((N - x.2) / d) ((N : ℝ) ^ eta) := by
        have hmul : D x.1 * ((N - x.2) / (d * D x.1)) = (N - x.2) / d := by
          rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hDdiv]
        rw [← hmul, sifted_mul_iff]
        exact ⟨hD _ hX, hr'⟩
      obtain ⟨hclean, hend⟩ := trim_of_notMem hd hp hpN hdiv' hrough hxE
      refine mem_sigma.mpr ⟨hY _ hX ?_, mem_filter.mpr ⟨hcarrier, hclean⟩⟩
      intro j
      obtain ⟨hp, htd, _⟩ := ht _ hX j
      exact hend _ hp (htd.trans hDdiv)
  have hcard := (card_le_card hAB).trans (card_union_le _ _)
  have hsum : (A.card : ℝ) ≤ (B.card : ℝ) + C.card := by exact_mod_cast hcard
  dsimp only [A, B] at hsum
  simp only [card_sigma, Nat.cast_sum] at hsum
  exact hsum.trans (add_le_add le_rfl hE)

end
end ImbalancedChen.P2EnhancedTwentyOneTrimError
