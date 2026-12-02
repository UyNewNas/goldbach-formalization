import ImbalancedChen.P2EnhancedTwentyOneManuscriptWords

/-!
The signed twenty-one-term inequality in the exact open and closed
manuscript domains. All roughness tests use the literal cofactor.
-/

namespace ImbalancedChen.P2EnhancedTwentyOneManuscript

noncomputable section

open Finset Filter Wu2008DoubleSieve
open P2EnhancedLiteralSieveError P2EnhancedLiteralTwentyOneTerms
open P2EnhancedLiteralTwentyOneComparison P2EnhancedTwentyOneTrimError
open P2EnhancedTwentyOneManuscriptWords P2EnhancedTwentyOneQuotientFinite
open P2EnhancedCollisionWeightedBudget P2EnhancedCollisionThetaPayment
open P2EnhancedTwentyOneSameQWeighted P2EnhancedThetaReciprocalMass
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open MathlibNt.SieveTheory.SingularSeries
open scoped Classical Topology

def manuscriptSingle (N d : ℕ) (a u : ℝ) : ℝ :=
  ∑ q ∈ primeWindow 1 a u, cleanCount N d (d * q) a

/-- The full open pair region, with both lower endpoints strict. -/
def manuscriptPair (N d : ℕ) (a u v w : ℝ) : ℝ :=
  ∑ q ∈ primeWindow 1 v w, ∑ p ∈ primeWindow 1 a u,
    if p < q ∧ a < (p : ℝ) ∧ v < (q : ℝ) then cleanCount N d (d * p * q) a else 0

def manuscriptLocal (N d : ℕ) (a b c e f : ℝ) : ℝ :=
  4 * cleanCount N d d a + cleanCount N d d b -
    manuscriptSingle N d a f - manuscriptSingle N d a c - manuscriptSingle N d a e +
    manuscriptPair N d a c a c + manuscriptPair N d a b c e +
    manuscriptSwitched N d a b c e f

private theorem base_le_clean {N d : ℕ} {eta y : ℝ} (H : Finset ℝ)
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hy : (N : ℝ) ^ eta ≤ y) :
    literalCount N d y ≤ cleanCount N d d y + (trimExceptions N d H ((N : ℝ) ^ eta)).card := by
  have h := literal_sum_le_clean_sum_add (d := d) (r := 0) H
    ({()} : Finset Unit) {()} (fun _ j => Fin.elim0 j) (fun _ => 1) (fun _ => y)
    hN he hd heta (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => hy)
    (fun _ _ _ hp _ _ h => hp.ne_one (Nat.dvd_one.mp h))
    (fun _ _ j => Fin.elim0 j) (fun _ hx _ => hx)
  simpa only [sum_singleton, mul_one, pow_zero, one_mul] using h

private theorem pair_le_manuscript {N d : ℕ} {eta a u v w : ℝ} (H : Finset ℝ)
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hcut : (N : ℝ) ^ eta ≤ a) (hav : a ≤ v) (haH : a ∈ H) (hvH : v ∈ H) :
    literalPair N d a u v w ≤ manuscriptPair N d a u v w +
      (1 / eta) ^ 2 * (trimExceptions N d H ((N : ℝ) ^ eta)).card := by
  let W := primeWindow 1 v w ×ˢ primeWindow 1 a u
  let X := W.filter (fun pq : ℕ × ℕ => pq.2 < pq.1)
  let Y := W.filter (fun pq : ℕ × ℕ => pq.2 < pq.1 ∧ a < (pq.2 : ℝ) ∧ v < (pq.1 : ℝ))
  let t : (ℕ × ℕ) → Fin 2 → ℕ := fun pq j => if j = 0 then pq.2 else pq.1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hslots (q : ℕ × ℕ) (hq : q ∈ X) :
      (q.2.Prime ∧ a ≤ (q.2 : ℝ)) ∧ (q.1.Prime ∧ v ≤ (q.1 : ℝ)) := by
    obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hq).1
    obtain ⟨h1, _, h1v, _⟩ := mem_primeWindow.mp h1
    obtain ⟨h2, _, h2a, _⟩ := mem_primeWindow.mp h2
    exact ⟨⟨h2, h2a⟩, h1, h1v⟩
  have h := literal_sum_le_clean_sum_add (d := d) H X Y t (fun pq => pq.2 * pq.1)
    (fun _ => a) hN he hd heta
    (by
      intro p _ q _ h
      exact Prod.ext (by simpa [t] using congrFun h 1) (by simpa [t] using congrFun h 0))
    (fun _ _ => hcut)
    (by
      intro pq hpq
      obtain ⟨⟨h1, h1a⟩, h2, h2v⟩ := hslots pq hpq
      rw [sifted_mul_iff]
      exact ⟨sifted_prime_of_le h1 (hcut.trans h1a),
        sifted_prime_of_le h2 ((hcut.trans hav).trans h2v)⟩)
    (by
      intro pq hpq
      obtain ⟨⟨h1, h1a⟩, h2, h2v⟩ := hslots pq hpq
      rw [Fin.forall_fin_two]
      dsimp only [t]
      rw [if_pos rfl, if_neg h10]
      exact ⟨⟨h1, dvd_mul_right _ _, hcut.trans h1a⟩,
        h2, dvd_mul_left _ _, (hcut.trans hav).trans h2v⟩)
    (by
      intro pq hpq h
      obtain ⟨_, h1a⟩ := (hslots pq hpq).1
      obtain ⟨_, h2v⟩ := (hslots pq hpq).2
      have h1 := h 0
      have h2 := h 1
      dsimp only [t] at h1 h2
      rw [if_pos rfl] at h1
      rw [if_neg h10] at h2
      obtain ⟨hW, hlt⟩ := mem_filter.mp hpq
      exact mem_filter.mpr ⟨hW, hlt, h1a.lt_of_ne (fun heq => h1 (heq ▸ haH)),
        h2v.lt_of_ne (fun heq => h2 (heq ▸ hvH))⟩)
  simpa only [X, Y, W, literalPair, manuscriptPair, sum_filter, sum_product, mul_assoc] using h

private theorem literal_local_le_manuscript_add {N d : ℕ} {eta a b c e f : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f)
    (hcut : (N : ℝ) ^ eta ≤ a) :
    literalLocal N d a b c e f ≤ manuscriptLocal N d a b c e f +
      22 * (max 1 (1 / eta)) ^ 6 * (trimExceptions N d {a,b,c,e,f} ((N : ℝ) ^ eta)).card := by
  let H : Finset ℝ := {a,b,c,e,f}
  let T : ℝ := (trimExceptions N d H ((N : ℝ) ^ eta)).card
  let U : ℝ := max 1 (1 / eta)
  have h1 : 1 ≤ U ^ 6 := one_le_pow₀ (le_max_left _ _)
  have h2 : (1 / eta) ^ 2 ≤ U ^ 6 :=
    (pow_le_pow_left₀ (by positivity) (le_max_right 1 (1 / eta)) 2).trans
      (pow_le_pow_right₀ (le_max_left 1 (1 / eta)) (by decide))
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hT1 := mul_le_mul_of_nonneg_right h1 hT
  have hT2 := mul_le_mul_of_nonneg_right h2 hT
  have ha := base_le_clean H hN he hd heta hcut
  have hb := base_le_clean H hN he hd heta (hcut.trans hab)
  have h5 := pair_le_manuscript (u := c) (w := c) H hN he hd heta hcut le_rfl
    (by simp [H]) (by simp [H])
  have h6 := pair_le_manuscript (u := b) (w := e) H hN he hd heta hcut (hab.trans hbc)
    (by simp [H]) (by simp [H])
  have hneg (u : ℝ) : manuscriptSingle N d a u ≤ literalSingle N d a u :=
    sum_le_sum (fun q _ => cleanCount_le_literalCount N d (d * q) a)
  have hs := switched_le_manuscript_add hN he hd heta hab hbc hce hef hcut
  change literalLocal N d a b c e f ≤ manuscriptLocal N d a b c e f + 22 * U ^ 6 * T
  unfold literalLocal manuscriptLocal
  dsimp only [H, T, U] at *
  linarith [hneg f, hneg c, hneg e]

private theorem endpointSet_card_le (a b c e f : ℝ) : ({a,b,c,e,f} : Finset ℝ).card ≤ 5 := by
  exact (card_insert_le a _).trans (Nat.succ_le_succ
    ((card_insert_le b _).trans (Nat.succ_le_succ
      ((card_insert_le c _).trans (Nat.succ_le_succ
        ((card_insert_le e _).trans (by simp)))))))

private def errorConstant (eta : ℝ) : ℝ :=
  54 * (max 1 (1 / eta)) ^ 6 * (1 / eta + 7 + 1 / Real.log 2) + 1411 / eta

private theorem local_comparison {N d : ℕ} {eta a b c e f : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (hdN : d ≤ N) (heta : 0 < eta)
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hef : e ≤ f) (hfN : f ≤ (N : ℝ))
    (hold : ∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ))
    (hcut : (N : ℝ) ^ eta ≤ a) (hsize : (d : ℝ) * (N : ℝ) ^ eta ≤ N)
    (hlog : 1 ≤ Real.log (N : ℝ)) (hz : 2 ≤ (N : ℝ) ^ eta) :
    5 * literalCount N d f ≤ manuscriptLocal N d a b c e f +
      errorConstant eta * (N : ℝ) * Real.log N ^ 6 / (N : ℝ) ^ eta * (1 / (d : ℝ)) := by
  let H : Finset ℝ := {a,b,c,e,f}
  let U : ℝ := max 1 (1 / eta)
  let T : ℝ := (trimExceptions N d H ((N : ℝ) ^ eta)).card
  let V : ℝ := (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ eta)
  let L : ℝ := Real.log N
  have hL : 1 ≤ L := hlog
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hpos : 0 ≤ U ^ 6 := by dsimp only [U]; positivity
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ hL
  have hLL : L ≤ L ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ (6 : ℕ))
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hH : (H.card : ℝ) ≤ 5 := by exact_mod_cast endpointSet_card_le a b c e f
  have hT : T ≤ (1 / eta + 7 + 1 / Real.log 2) * L ^ 6 * V := by
    have hcoeff : 1 / eta + L / Real.log 2 + 2 + (H.card : ℝ) ≤
        (1 / eta + 7 + 1 / Real.log 2) * L ^ 6 := by
      have hA := le_mul_of_one_le_right (show 0 ≤ (1 / eta + 7 : ℝ) by positivity) hL6
      have hB := div_le_div_of_nonneg_right hLL hlog2.le
      calc
        _ ≤ (1 / eta + 7) + L / Real.log 2 := by linarith
        _ ≤ (1 / eta + 7) * L ^ 6 + L ^ 6 / Real.log 2 := add_le_add hA hB
        _ = _ := by ring
    calc
      T ≤ (1 / eta + L / Real.log 2 + 2 + H.card) * V := by
        simpa only [L, V, mul_div_assoc] using
          trimExceptions_card_le H (show 1 < N by omega) hd hdN heta hold hsize hz
      _ ≤ ((1 / eta + 7 + 1 / Real.log 2) * L ^ 6) * V :=
        mul_le_mul_of_nonneg_right hcoeff hV
  have hOld : ((exceptionalOutputs N d).card : ℝ) ≤ T := by
    dsimp only [T]
    exact_mod_cast (card_le_card (subset_union_left : exceptionalOutputs N d ⊆
      trimExceptions N d H ((N : ℝ) ^ eta)))
  have hleft : literalCount N d f ≤ (sourceSieveCount N d (d * N) f : ℝ) := by
    unfold literalCount literalCarrier sourceSieveCount
    rw [Int.cast_natCast, (source_double_sieve_carriers N d f).1]
    exact_mod_cast (card_le_card (by
      intro p hp
      obtain ⟨hrange, hp', hdiv, hs⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hrange, hp', hdiv, fun q hq _ => hs q hq (Nat.coprime_one_right _)⟩))
  have h1 := twentyOne_quotient_finite N d hab hbc hce hef
  have h2 := masked_local_le_literal_add (b := b) (e := e) (f := f)
    hN he hd heta (hab.trans hbc) hcut
  have h3 := literal_local_le_manuscript_add hN he hd heta hab hbc hce hef hcut
  have hc := collisionSwitched_le (M := N) (b := b) (c := c) (e := e)
    hN he hd heta hold hcut hfN
  have hc' : collisionSwitched N d N a b c e f ≤ (1408 / eta) * L ^ 6 * V := by
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + L)
      (by linarith : 1 + L ≤ 2 * L) 6
    calc
      _ ≤ collisionScale N d eta * (22 * (1 + L) ^ 6) := hc
      _ ≤ collisionScale N d eta * (22 * (2 * L) ^ 6) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num))
          (collisionScale_nonneg N d heta)
      _ = _ := by dsimp only [collisionScale, V]; ring
  have hbf := fourthRowMother_error_power (a := a) (c := c) (f := f)
    hN he hd hdN (hce.trans hef) heta hold
  have hbe := fourthRowMother_bad_prime_mono N d a hef
  have hbad : fourthRowMotherBadPrime N d a f + fourthRowMotherBadPrime N d a c +
      fourthRowMotherBadPrime N d a e ≤ (3 / eta) * L ^ 6 * V := by
    calc
      _ ≤ (3 / eta) * V := by
        dsimp only [V]
        rw [← mul_div_assoc]
        linarith
      _ ≤ (3 / eta) * (L ^ 6 * V) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hV hL6) (by positivity)
      _ = _ := by ring
  have h32 := mul_le_mul_of_nonneg_left (hOld.trans hT) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hpos)
  have h22 := mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num : (0 : ℝ) ≤ 22) hpos)
  change literalLocal N d a b c e f ≤ manuscriptLocal N d a b c e f + 22 * U ^ 6 * T at h3
  change quotientLocal N d N a b c e f ≤
    literalLocal N d a b c e f + 32 * U ^ 6 * (exceptionalOutputs N d).card at h2
  let K : ℝ := (1 / eta + 7 + 1 / Real.log 2) * L ^ 6 * V
  have htotal : 5 * literalCount N d f ≤ manuscriptLocal N d a b c e f +
      (32 * U ^ 6 * K + 22 * U ^ 6 * K + (1408 / eta) * L ^ 6 * V + (3 / eta) * L ^ 6 * V) := by
    change 32 * U ^ 6 * ((exceptionalOutputs N d).card : ℝ) ≤ 32 * U ^ 6 * K at h32
    change 22 * U ^ 6 * T ≤ 22 * U ^ 6 * K at h22
    linarith only [hleft, h1, h2, h3, h32, h22, hc', hbad]
  convert htotal using 1
  dsimp only [errorConstant, K, U, V, L]
  ring

/-- The original signed comparison with the full open fifth pair region,
the exact switched boxes and a common epsilon times Theta_Q allowance.
The same threshold works for all admissible parameters and labelled
families with the stated fixed positive lower cutoff. -/
theorem twentyOne_manuscript_comparison_on_labels {ι : Type*} {eta epsilon : ℝ}
    (heta : 0 < eta) (hepsilon : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (Q : ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (s s0 p1 p2 p3 : ℝ),
      Q ≤ (N : ℝ) → 2 ≤ s → s ≤ p3 → p3 ≤ p2 → p2 ≤ p1 → p1 ≤ s0 →
      (∀ j ∈ E, 0 < B j) → (∀ j ∈ E, 0 ≤ weight j) →
      (∀ j ∈ E, 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0) →
      5 * (∑ j ∈ E, weight j * literalCount N (B j) (cutoff Q (B j) s)) ≤
        (∑ j ∈ E, weight j * manuscriptLocal N (B j)
          (cutoff Q (B j) s0) (cutoff Q (B j) p1) (cutoff Q (B j) p2)
          (cutoff Q (B j) p3) (cutoff Q (B j) s)) +
          epsilon * (4 * logarithmicIntegral N *
            ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
              ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) := by
  have hU := liuUniversalProduct_pos
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨T1, hT1, hpay⟩ := power_log_error_budget 6
    (C := errorConstant eta) (α := eta) (ε := 2 * liuUniversalProduct * epsilon)
    (by unfold errorConstant; positivity) heta (by positivity)
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T2, hlogT⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨T3, hzT⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 0 (c := 2) (by norm_num) heta)
  refine ⟨max T1 (max T2 T3), by omega, ?_⟩
  intro N hNT he Q E B weight s s0 p1 p2 p3 hQN hs hsp3 hp32 hp21 hp10 hB hw hR hp hcut
  have hN4 : 4 ≤ N := by omega
  have hlog := hlogT N (by omega)
  have hz : 2 ≤ (N : ℝ) ^ eta := by simpa only [pow_zero, mul_one] using hzT N (by omega)
  have hs' : 0 < s := by linarith
  have hlocal (j : ι) (hj : j ∈ E) :
      5 * literalCount N (B j) (cutoff Q (B j) s) ≤
        manuscriptLocal N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) p1)
          (cutoff Q (B j) p2) (cutoff Q (B j) p3) (cutoff Q (B j) s) +
        epsilon * (4 * logarithmicIntegral N *
          (wuSingularSeries (B j * N) / ((Nat.totient (B j) : ℝ) * Real.log (Q / B j)))) := by
    have hmono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
        cutoff Q (B j) y ≤ cutoff Q (B j) x :=
      Real.rpow_le_rpow_of_exponent_le (hR j hj).le (one_div_le_one_div_of_le hx hxy)
    have hsizeCut {x : ℝ} (hx : 2 ≤ x) : cutoff Q (B j) x ≤ Q / (B j : ℝ) := by
      apply Real.rpow_le_self_of_one_le (hR j hj).le
      simpa only [div_one] using
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by linarith : 1 ≤ x))
    have hdpos : (0 : ℝ) < B j := Nat.cast_pos.mpr (hB j hj)
    have hdN : B j ≤ N := by
      have hdQ : (B j : ℝ) ≤ Q := by
        simpa only [one_mul] using ((lt_div_iff₀ hdpos).mp (hR j hj)).le
      exact_mod_cast hdQ.trans hQN
    have hsize : (B j : ℝ) * (N : ℝ) ^ eta ≤ N := by
      rw [mul_comm]
      exact ((le_div_iff₀ hdpos).mp ((hcut j hj).trans (hsizeCut (by linarith)))).trans hQN
    have hmain := local_comparison hN4 he (hB j hj) hdN heta
      (hmono (by linarith) hp10) (hmono (by linarith) hp21)
      (hmono (by linarith) hp32) (hmono hs' hsp3)
      ((hsizeCut hs).trans (residual_level_le_N (hB j hj) hQN))
      (hp j hj) (hcut j hj) hsize hlog hz
    have htheta := Theta_lower hN4 Q {B j} (fun _ => (1 : ℝ))
      (fun d hd => (mem_singleton.mp hd).symm ▸ hB j hj)
      (fun _ _ => zero_le_one)
      (fun d hd => (mem_singleton.mp hd).symm ▸ ⟨hR j hj, residual_level_le_N (hB j hj) hQN⟩)
    simp only [Theta, sum_singleton, one_mul] at htheta
    have hrest := mul_le_mul_of_nonneg_right (hpay N (by omega : T1 ≤ N))
      (by positivity : 0 ≤ (1 / (B j : ℝ)))
    have hmean := mul_le_mul_of_nonneg_left htheta hepsilon.le
    apply hmain.trans (add_le_add le_rfl (hrest.trans _))
    convert hmean using 1
    ring
  have hsum := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hlocal j hj) (hw j hj))
  let G := fun j => manuscriptLocal N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) p1)
    (cutoff Q (B j) p2) (cutoff Q (B j) p3) (cutoff Q (B j) s)
  let M := fun j => wuSingularSeries (B j * N) / ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))
  have hcollect : (∑ j ∈ E, weight j * (G j + epsilon * (4 * logarithmicIntegral N * M j))) =
      (∑ j ∈ E, weight j * G j) + epsilon * (4 * logarithmicIntegral N *
        ∑ j ∈ E, weight j * M j) := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  change (∑ j ∈ E, weight j * (5 * literalCount N (B j) (cutoff Q (B j) s))) ≤
    (∑ j ∈ E, weight j * (G j + epsilon * (4 * logarithmicIntegral N * M j))) at hsum
  rw [hcollect] at hsum
  have hleft : 5 * (∑ j ∈ E, weight j * literalCount N (B j) (cutoff Q (B j) s)) =
      ∑ j ∈ E, weight j * (5 * literalCount N (B j) (cutoff Q (B j) s)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hleft]
  simpa only [G, M, div_eq_mul_inv, mul_assoc] using hsum

end

end ImbalancedChen.P2EnhancedTwentyOneManuscript
