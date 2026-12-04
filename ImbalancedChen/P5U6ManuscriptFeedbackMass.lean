import ImbalancedChen.P5U6ManuscriptFeedbackComparison
import ImbalancedChen.P5U6ManuscriptPairMean

/-! Exact arithmetic weights for the seven original W2 feedback windows. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Wu2008DoubleSieve
open scoped Classical BigOperators
open P2EnhancedLowerPrimeChildCarriers
open P2EnhancedSeedSingletonPrimitive (parameters profile)
open P2EnhancedTwentyOneSameQWeighted (Theta)

private theorem feedback_prime_gt_two {N p : ℕ} (he : Even N) (hp : p.Prime)
    (hc : p.Coprime N) : 2 < p := by
  refine lt_of_le_of_ne hp.two_le ?_
  intro hp2
  exact (hp.coprime_iff_not_dvd.mp hc) (hp2 ▸ even_iff_two_dvd.mp he)

private theorem feedbackTheta_eq {N B : ℕ} {Q : ℝ} {p : ℕ × ℕ}
    (hN : 1 < N) (he : Even N) (hB : 0 < B) (hU : 1 < Q / (B : ℝ))
    (hp : p.1.Prime) (hr : p.2.Prime)
    (hcp : p.1.Coprime (N * B)) (hcr : p.2.Coprime (N * (B * p.1))) :
    Theta N Q {B * p.1 * p.2} (fun _ => 1) =
      Theta N Q {B} (fun _ => 1) * ordinaryPairWeight (Q / B) p := by
  obtain ⟨hpN, hpB⟩ := Nat.coprime_mul_iff_right.mp hcp
  obtain ⟨hrN, hrB⟩ := Nat.coprime_mul_iff_right.mp hcr
  have h₁ := wu_inserted_arithmetic_weight (by omega) hB hp
    (feedback_prime_gt_two he hp hpN) hpN
  have h₂ := wu_inserted_arithmetic_weight (by omega) (Nat.mul_pos hB hp.pos) hr
    (feedback_prime_gt_two he hr hrN) hrN
  rw [if_neg (hp.coprime_iff_not_dvd.mp hpB)] at h₁
  rw [if_neg (hr.coprime_iff_not_dvd.mp hrB), h₁] at h₂
  simp only [Theta, Finset.sum_singleton, one_mul, ordinaryPairWeight, ← div_div]
  rw [h₂, pairResidualLog hU hp hr]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The existing exact inserted-prime arithmetic identity, shared with
the F086 four-prefix feedback carriers at the same physical Q. -/
theorem feedbackTheta_eq_of_coprime {N B : ℕ} {Q : ℝ} {p : ℕ × ℕ}
    (hN : 1 < N) (he : Even N) (hB : 0 < B) (hU : 1 < Q / (B : ℝ))
    (hp : p.1.Prime) (hr : p.2.Prime)
    (hcp : p.1.Coprime (N * B)) (hcr : p.2.Coprime (N * (B * p.1))) :
    Theta N Q {B * p.1 * p.2} (fun _ => 1) =
      Theta N Q {B} (fun _ => 1) * ordinaryPairWeight (Q / B) p :=
  feedbackTheta_eq hN he hB hU hp hr hcp hcr

private theorem manuscriptWSeed_pair_theta_eq {N B : ℕ} {Q chi : ℝ} {old : List ℕ}
    (he : Even N) (hprod : parentProduct old = B) (piece : Fin 4)
    {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ pairChildren 0 piece N Q old chi) :
    Theta N Q {B * r.1.val * r.2.val} (fun _ => 1) =
      Theta N Q {B} (fun _ => 1) * ordinaryPairWeight (Q / B) (r.1.val, r.2.val) := by
  obtain ⟨⟨⟨hp, hcp⟩, ⟨hs, hcs⟩⟩, hw, hord, _⟩ :=
    (mem_pairChildren (bank := 0) (piece := piece) (N := N) (Q := Q)
      (chi := chi) (old := old) (p := r)).mp hr
  rw [hprod] at hcp hcs
  have hU := (P2EnhancedLowerPrimeChildGeometry.parentWindow_logs hw).2.1
  rw [residualLevel, hprod] at hU
  have hB : 0 < B := by rw [← hprod]; exact hw.2.1
  have hcop : r.2.val.Coprime r.1.val := by
    apply hs.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt hord) (Nat.le_of_dvd hp.pos hd)
  refine feedbackTheta_eq (p := (r.1.val, r.2.val)) hw.1 he hB hU hp hs hcp ?_
  rw [← mul_assoc]
  exact Nat.coprime_mul_iff_right.mpr ⟨hcs, hcop⟩

/-- The actual supported pair family in each positive W2 occurrence. -/
def manuscriptWSeedFeedbackPairs (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (piece : Fin 4) :
    Finset (Fin (N + 1) × Fin (N + 1)) :=
  (pairChildren 0 piece N (manuscriptPrimeLevel N t) [t.2, t.1, q] (physicalPrime N q)).filter
    (fun r => P5OriginalFeedbackDomains.pairProfile parameters piece
      (pairPoint (manuscriptPrimeLevel N t) [t.2, t.1, q] r.1.val r.2.val) ≤ 11 / 5)

/-- The actual supported nested family from each negative W2 singleton.
The second prime is appended to the actual single child at the same Q. -/
def manuscriptWSeedFeedbackSingles (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (piece : Fin 3) :
    Finset (Fin (N + 1) × Fin (N + 1)) :=
  let Q := manuscriptPrimeLevel N t
  let old := [t.2, t.1, q]
  ((singleChildren (.w2 0 piece) N Q old (physicalPrime N q)).sigma fun r =>
    (singleChildren (.buchstab false (profile (relativePrime Q old r.val))) N Q
      (singleWord old r.val) (physicalPrime N r.val)).filter
      (fun s => buchstabArgument Q (singleWord old r.val) s.val ≤ 11 / 5 ∧
        relativePrime Q old s.val < P2EnhancedSeedSingletonPrimitive.a0)).map
    ⟨fun j => (j.1, j.2), fun _ _ h =>
      Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩

/-- All physical pair-carrier tests follow on the exact supported polygon
once the two primes are coprime to the target and the existing prefix. -/
theorem mem_manuscriptWSeedFeedbackPairs {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (piece : Fin 4)
    (r : Fin (N + 1) × Fin (N + 1)) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    r ∈ manuscriptWSeedFeedbackPairs N t q piece ↔
      (r.1.val.Prime ∧ r.1.val.Coprime (N * B)) ∧
      (r.2.val.Prime ∧ r.2.val.Coprime (N * B)) ∧
      pairPointAt (Q / B) (r.1.val, r.2.val) ∈
        P2EnhancedSeedActualFeedbackAssembly.supportedPair piece := by
  intro B Q
  let old := [t.2, t.1, q]
  have hprod : parentProduct old = B := by simp [old, B, parentProduct]; ac_rfl
  have hpoint : pairPoint Q old r.1.val r.2.val = pairPointAt (Q / B) (r.1.val, r.2.val) := by
    simp only [pairPoint, relativePrime, residualLevel, pairPointAt, hprod]
  rw [manuscriptWSeedFeedbackPairs, Finset.mem_filter]
  constructor
  · rintro ⟨hr, hshort⟩
    have hm := (mem_pairChildren (bank := 0) (piece := piece) (N := N) (Q := Q)
      (old := old) (chi := physicalPrime N q) (p := r)).mp hr
    simpa only [hprod, hpoint] using And.intro hm.1.1
      (And.intro hm.1.2 (show pairPoint Q old r.1.val r.2.val ∈
        P2EnhancedSeedActualFeedbackAssembly.supportedPair piece from ⟨hm.2.2.2.1, hshort⟩))
  · rintro ⟨hp, hs, hx⟩
    rw [← hpoint] at hx
    obtain ⟨hB, hU, hQN, _, _, _⟩ : 0 < B ∧ 1 < Q / (B : ℝ) ∧ Q ≤ (N : ℝ) ∧ _ := manuscriptWSeed_comparison_admitted hN ht hq
    have hNr : (1 : ℝ) < N := by exact_mod_cast hN
    have hqPrime := (manuscriptWSeed_prefix_prime_coprime hN ht hq 2).1
    change q.Prime at hqPrime
    have hchi0 : 0 < physicalPrime N q :=
      div_pos (Real.log_pos (by exact_mod_cast hqPrime.one_lt)) (Real.log_pos hNr)
    have hQ : (B : ℝ) < Q := by
      have h := (lt_div_iff₀ (Nat.cast_pos.mpr hB)).mp hU
      simpa only [one_mul] using h
    have hw : parentWindow N Q old (physicalPrime N q) :=
      ⟨hN, hprod.symm ▸ hB, by rw [hprod]; exact hQ, hQN, hchi0⟩
    let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
    let x := pairPoint Q old r.1.val r.2.val
    obtain ⟨hlevel, _, hchi, halpha⟩ := manuscriptWSeed_feedback_level hN ht hq
    have hL0 : 0 < L := (P2EnhancedLowerPrimeChildGeometry.parentWindow_logs hw).2.2
    obtain ⟨_, hR, _, hord, hhi, hceil, _, _, _, _⟩ :=
      P2EnhancedSeedSameQFeedbackGeometry.all_four_pair_sameQ hlevel hL0 hchi halpha piece hx
    have hlog₁ : L * x 0 = physicalPrime N r.1.val :=
      P2EnhancedLowerPrimeChildGeometry.relativePrime_physical hw
    have hlog₂ : L * x 1 = physicalPrime N r.2.val :=
      P2EnhancedLowerPrimeChildGeometry.relativePrime_physical hw
    rw [hlog₁, hlog₂] at hord
    rw [hlog₂] at hhi
    have hord' : r.1.val < r.2.val := by
      unfold physicalPrime at hord
      have h := (div_lt_div_iff_of_pos_right (Real.log_pos hNr)).mp hord
      have hg := (Real.log_lt_log_iff (Nat.cast_pos.mpr hp.1.pos) (Nat.cast_pos.mpr hs.1.pos)).mp h
      exact_mod_cast hg
    have hD : (0 : ℝ) < (B * r.1.val * r.2.val : ℕ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hB hp.1.pos) hs.1.pos)
    have hlogD : 0 < Real.log (Q / ((B * r.1.val * r.2.val : ℕ) : ℝ)) := by
      rw [pairResidualLog (p := (r.1.val, r.2.val)) hU hp.1 hs.1, ← hpoint]
      exact mul_pos (Real.log_pos hU) (pos_of_mul_pos_right hR hL0.le)
    have hDq : ((B * r.1.val * r.2.val : ℕ) : ℝ) < Q := by
      have hR := (Real.log_pos_iff (div_nonneg (lt_trans (Nat.cast_pos.mpr hB) hQ).le hD.le)).mp hlogD
      simpa only [one_mul] using (lt_div_iff₀ hD).mp hR
    have hDq' : ((parentProduct old * r.2.val * r.1.val : ℕ) : ℝ) < Q := by
      rw [hprod, mul_right_comm]
      exact hDq
    refine ⟨(mem_pairChildren (bank := 0) (piece := piece) (N := N) (Q := Q)
      (old := old) (chi := physicalPrime N q) (p := r)).mpr
      ⟨?_, hw, hord', hx.1, hord.trans (hhi.trans hceil), hhi.trans hceil, hDq'⟩, hx.2⟩
    simpa only [hprod] using And.intro hp hs

/-- The nested three windows in coordinates measured relative to the original
seed level. The moving lower endpoint is included and the original fixed
upper cutoff is strict. -/
theorem mem_manuscriptWSeedFeedbackSingles {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (piece : Fin 3)
    (r : Fin (N + 1) × Fin (N + 1)) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let x := pairPointAt (Q / B) (r.1.val, r.2.val)
    r ∈ manuscriptWSeedFeedbackSingles N t q piece ↔
      (r.1.val.Prime ∧ r.1.val.Coprime (N * B)) ∧
      (r.2.val.Prime ∧ r.2.val.Coprime (N * (B * r.1.val))) ∧
      x 0 ∈ Set.Ioo P2EnhancedSeedSingletonPrimitive.a0
        (P2EnhancedSeedSingletonPrimitive.cap piece) ∧
      (1 - x 0) / (16 / 5) ≤ x 1 ∧ x 1 < P2EnhancedSeedSingletonPrimitive.a0 := by
  obtain ⟨p, s⟩ := r
  intro B Q x
  let old := [t.2, t.1, q]
  let parent := singleWord old p.val
  let u := x 0
  let v := x 1
  let w := buchstabArgument Q parent s.val
  let a₀ := P2EnhancedSeedSingletonPrimitive.a0
  let cap := P2EnhancedSeedSingletonPrimitive.cap piece
  have hprod : parentProduct old = B := by simp [old, B, parentProduct]; ac_rfl
  have hparent : parentProduct parent = B * p.val := by
    rw [parentProduct, (singleWord_history old p.val).2.2, hprod]
  obtain ⟨hB, hU, hQN, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  have hLogU : 0 < Real.log (Q / (B : ℝ)) := Real.log_pos hU
  have huRel : relativePrime Q old p.val = u := by
    simp only [relativePrime, residualLevel, hprod, u, x, pairPointAt, Matrix.cons_val_zero]
  have hvRel : relativePrime Q old s.val = v := by
    simp only [relativePrime, residualLevel, hprod, v, x, pairPointAt,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  have hcaps : cap ≤ (5 / 11 : ℝ) := (P2EnhancedSeedSingletonPrimitive.literal_bounds piece).2.2.2.1
  have harg (hp : p.val.Prime) (hs : s.val.Prime) : w = (1 - u - v) / v := by
    have hp0 : (0 : ℝ) < p.val := Nat.cast_pos.mpr hp.pos
    have hls : 0 < Real.log (s.val : ℝ) := Real.log_pos (by exact_mod_cast hs.one_lt)
    unfold w buchstabArgument
    rw [P2EnhancedLowerPrimeChildGeometry.single_residual_level, residualLevel, hprod,
      Real.log_div (zero_lt_one.trans hU).ne' hp0.ne']
    change (Real.log (Q / B) - Real.log (p.val : ℝ) - Real.log (s.val : ℝ)) /
      Real.log (s.val : ℝ) = (1 - Real.log (p.val : ℝ) / Real.log (Q / B) -
      Real.log (s.val : ℝ) / Real.log (Q / B)) / (Real.log (s.val : ℝ) / Real.log (Q / B))
    field_simp [hls.ne', hLogU.ne']
  have hv_pos (hs : s.val.Prime) : 0 < v :=
    div_pos (Real.log_pos (by exact_mod_cast hs.one_lt)) hLogU
  have hshort (hp : p.val.Prime) (hs : s.val.Prime) :
      w ≤ 11 / 5 ↔ (1 - u) / (16 / 5) ≤ v := by
    rw [harg hp hs, div_le_iff₀ (hv_pos hs), div_le_iff₀ (by norm_num : (0 : ℝ) < 16 / 5)]
    constructor <;> intro h <;> linarith only [h]
  change (p, s) ∈ manuscriptWSeedFeedbackSingles N t q piece ↔
    (p.val.Prime ∧ p.val.Coprime (N * B)) ∧
    (s.val.Prime ∧ s.val.Coprime (N * (B * p.val))) ∧ u ∈ Set.Ioo a₀ cap ∧
      (1 - u) / (16 / 5) ≤ v ∧ v < a₀
  let P := singleChildren (.w2 0 piece) N Q old (physicalPrime N q)
  let R (i : Fin (N + 1)) :=
    (singleChildren (.buchstab false (profile (relativePrime Q old i.val))) N Q
      (singleWord old i.val) (physicalPrime N i.val)).filter
      (fun j => buchstabArgument Q (singleWord old i.val) j.val ≤ 11 / 5 ∧
        relativePrime Q old j.val < a₀)
  have hF : (p, s) ∈ manuscriptWSeedFeedbackSingles N t q piece ↔ p ∈ P ∧ s ∈ R p := by
    unfold manuscriptWSeedFeedbackSingles
    rw [Finset.mem_map]
    constructor
    · rintro ⟨⟨i, j⟩, h, hij⟩
      change (i, j) = (p, s) at hij
      cases hij
      exact Finset.mem_sigma.mp h
    · intro h
      exact ⟨⟨p, s⟩, Finset.mem_sigma.mpr h, rfl⟩
  rw [hF]
  constructor
  · rintro ⟨hp, hs⟩
    have hm₁ := mem_singleChildren.mp hp
    have hm₂ := mem_singleChildren.mp (Finset.mem_filter.mp hs).1
    have hu : u ∈ Set.Ioo a₀ cap := by
      have h := hm₁.2.2.1
      change relativePrime Q old p.val ∈ P5OriginalActionMassBound.W2SingletonDomain parameters piece at h
      rwa [P2EnhancedSeedSingletonPrimitive.original_singleton_domain, huRel] at h
    obtain ⟨hwHi, hvHi⟩ := (Finset.mem_filter.mp hs).2
    have hc₂ : s.val.Prime ∧ s.val.Coprime (N * parentProduct parent) := hm₂.1
    rw [hparent] at hc₂
    exact ⟨by simpa only [hprod] using hm₁.1, hc₂, hu,
      (hshort hm₁.1.1 hm₂.1.1).mp hwHi, by simpa only [hvRel] using hvHi⟩
  · rintro ⟨hp, hs, hu, hlo, hhi⟩
    have hNr : (1 : ℝ) < N := by exact_mod_cast hN
    have hlN := Real.log_pos hNr
    have hqPrime := (manuscriptWSeed_prefix_prime_coprime hN ht hq 2).1
    change q.Prime at hqPrime
    have hchi0 : 0 < physicalPrime N q :=
      div_pos (Real.log_pos (by exact_mod_cast hqPrime.one_lt)) hlN
    have hQ : (B : ℝ) < Q := by
      simpa only [one_mul] using (lt_div_iff₀ (Nat.cast_pos.mpr hB)).mp hU
    have hw : parentWindow N Q old (physicalPrime N q) :=
      ⟨hN, hprod.symm ▸ hB, by rw [hprod]; exact hQ, hQN, hchi0⟩
    let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old
    have hL : 0 < L := (P2EnhancedLowerPrimeChildGeometry.parentWindow_logs hw).2.2
    have hchi := (manuscriptWSeed_feedback_level hN ht hq).2.2.1
    change L / (11 / 5) < physicalPrime N q at hchi
    have huPhys : L * u = physicalPrime N p.val := huRel ▸
      P2EnhancedLowerPrimeChildGeometry.relativePrime_physical hw
    have hvPhys : L * v = physicalPrime N s.val := hvRel ▸
      P2EnhancedLowerPrimeChildGeometry.relativePrime_physical hw
    have huHi : u < (5 / 11 : ℝ) := hu.2.trans_le hcaps
    have hfirst : physicalPrime N p.val < physicalPrime N q := by
      rw [← huPhys]
      exact (show L * u < L / (11 / 5) by nlinarith only [mul_lt_mul_of_pos_left huHi hL]).trans hchi
    have hsecond : physicalPrime N s.val < physicalPrime N p.val := by
      rw [← huPhys, ← hvPhys]
      exact mul_lt_mul_of_pos_left (hhi.trans hu.1) hL
    have hp0 : (0 : ℝ) < p.val := Nat.cast_pos.mpr hp.1.pos
    have hplog : Real.log (p.val : ℝ) < Real.log (Q / B) :=
      (div_lt_iff₀ hLogU).mp (show u < 1 by linarith only [huHi]) |>.trans_eq (one_mul _)
    have hpQ : ((parentProduct old * p.val : ℕ) : ℝ) < Q := by
      have h := (Real.log_lt_log_iff hp0 (zero_lt_one.trans hU)).mp hplog
      rw [hprod, Nat.cast_mul, mul_comm]
      exact (lt_div_iff₀ (Nat.cast_pos.mpr hB)).mp h
    have hnested : ((parentProduct parent * s.val : ℕ) : ℝ) < Q := by
      have hBpos : 0 < B * p.val * s.val := Nat.mul_pos (Nat.mul_pos hB hp.1.pos) hs.1.pos
      have hres : 0 < 1 - u - v := by
        norm_num [a₀, P2EnhancedSeedSingletonPrimitive.a0] at hhi
        linarith only [huHi, hhi]
      have hlog : 0 < Real.log (Q / ((B * p.val * s.val : ℕ) : ℝ)) := by
        rw [pairResidualLog (p := (p.val, s.val)) hU hp.1 hs.1]
        exact mul_pos hLogU hres
      have hQ0 := (lt_trans (Nat.cast_pos.mpr hB) hQ).le
      have hR := (Real.log_pos_iff (div_nonneg hQ0 (Nat.cast_nonneg _))).mp hlog
      rw [hparent]
      simpa only [one_mul] using (lt_div_iff₀ (Nat.cast_pos.mpr hBpos)).mp hR
    have hpChild : p ∈ P := by
      apply mem_singleChildren.mpr
      refine ⟨by simpa only [hprod] using hp, hw, ?_, hfirst, hpQ⟩
      change relativePrime Q old p.val ∈ P5OriginalActionMassBound.W2SingletonDomain parameters piece
      rwa [P2EnhancedSeedSingletonPrimitive.original_singleton_domain, huRel]
    have hpWindow : parentWindow N Q parent (physicalPrime N p.val) := by
      refine ⟨hN, ?_, ?_, hQN, div_pos (Real.log_pos (by exact_mod_cast hp.1.one_lt)) hlN⟩
      · rw [hparent]
        exact Nat.mul_pos hB hp.1.pos
      · rw [hparent]
        simpa only [hprod] using hpQ
    have hwHi := (hshort hp.1 hs.1).mpr hlo
    have hwLo : profile u - 1 ≤ w := by
      rw [harg hp.1 hs.1, le_div_iff₀ (hv_pos hs.1)]
      have hu1 : 0 < 1 - u := by linarith only [huHi]
      have hh : 0 ≤ 50 / 227 - v := sub_nonneg.mpr hhi.le
      dsimp [profile, P2EnhancedSeedSingletonPrimitive.s0]
      nlinarith only [mul_nonneg hu1.le hh]
    have hc₂ : s.val.Prime ∧ s.val.Coprime (N * parentProduct parent) := by
      rw [hparent]
      exact hs
    have hsChild : s ∈ singleChildren (.buchstab false (profile (relativePrime Q old p.val)))
        N Q parent (physicalPrime N p.val) := by
      apply mem_singleChildren.mpr
      refine ⟨hc₂, hpWindow, ?_, hsecond, hnested⟩
      change 2 ≤ profile (relativePrime Q old p.val) ∧
        w ∈ P5OriginalActionMassBound.buchstabLowerDomain (profile (relativePrime Q old p.val))
      rw [huRel]
      exact ⟨(P2EnhancedSeedSingletonPrimitive.profile_gt_two huHi.le).le,
        hwLo, hwHi.trans (by norm_num)⟩
    exact ⟨hpChild, Finset.mem_filter.mpr ⟨hsChild, hwHi, hvRel.symm ▸ hhi⟩⟩

/-- For each of the four positive windows, the exact five-prime mass is
the parent mass times the supported reciprocal-prime sum. -/
theorem manuscriptWSeed_pair_feedback_mass (N : ℕ) (he : Even N)
    (t : ℕ × ℕ) (q : ℕ) (piece : Fin 4) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let F := manuscriptWSeedFeedbackPairs N t q piece
    (∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) =
      Theta N Q {B} (fun _ => 1) *
        ∑ r ∈ F, ordinaryPairWeight (Q / B) (r.1.val, r.2.val) := by
  intro B Q F
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrF : r ∈ manuscriptWSeedFeedbackPairs N t q piece := hr
  rw [manuscriptWSeedFeedbackPairs, Finset.mem_filter] at hrF
  have hprod : parentProduct [t.2, t.1, q] = B := by simp [B, parentProduct]; ac_rfl
  exact manuscriptWSeed_pair_theta_eq he hprod piece hrF.1

/-- The three nested singleton masses use the same reciprocal-prime
weight at their original two-prime extensions, with no change of level. -/
theorem manuscriptWSeed_singleton_feedback_mass (N : ℕ) (he : Even N)
    (t : ℕ × ℕ) (q : ℕ) (piece : Fin 3) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let F := manuscriptWSeedFeedbackSingles N t q piece
    (∑ r ∈ F, Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) =
      Theta N Q {B} (fun _ => 1) *
        ∑ r ∈ F, ordinaryPairWeight (Q / B) (r.1.val, r.2.val) := by
  intro B Q F
  let old := [t.2, t.1, q]
  have hprod : parentProduct old = B := by simp [old, B, parentProduct]; ac_rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrF : r ∈ manuscriptWSeedFeedbackSingles N t q piece := hr
  rw [manuscriptWSeedFeedbackSingles, Finset.mem_map] at hrF
  obtain ⟨⟨p, s⟩, hpair, rfl⟩ := hrF
  obtain ⟨hp, hs⟩ := Finset.mem_sigma.mp hpair
  have hm₁ := mem_singleChildren.mp hp
  have hm₂ := mem_singleChildren.mp (Finset.mem_filter.mp hs).1
  have hB : 0 < B := by rw [← hprod]; exact hm₁.2.1.2.1
  have hU := (P2EnhancedLowerPrimeChildGeometry.parentWindow_logs hm₁.2.1).2.1
  change 1 < residualLevel Q old at hU
  rw [residualLevel, hprod] at hU
  have hcop₁ := hm₁.1.2
  have hcop₂ := hm₂.1.2
  change p.val.Coprime (N * parentProduct old) at hcop₁
  change s.val.Coprime (N * parentProduct (singleWord old p.val)) at hcop₂
  rw [hprod] at hcop₁
  rw [parentProduct, (singleWord_history old p.val).2.2, hprod] at hcop₂
  exact feedbackTheta_eq (p := (p.val, s.val)) hm₁.2.1.1 he hB hU hm₁.1.1 hm₂.1.1 hcop₁ hcop₂

end

end ImbalancedChen.P5U6CausalLevelGeometry
