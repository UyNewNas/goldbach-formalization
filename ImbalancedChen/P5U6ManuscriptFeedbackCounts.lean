import ImbalancedChen.P5U6ManuscriptFeedbackMass

/-! Finite substitution of the seven actual feedback families in the
original W2 count. Every complementary occurrence keeps its cutoff. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Filter Finset Wu2008DoubleSieve
open scoped Classical BigOperators Topology
open P2EnhancedLowerPrimeChildCarriers
open P2EnhancedSeedSingletonPrimitive (parameters profile a0 s0)
open P2EnhancedTwentyOneSameQWeighted (Theta)
open P2EnhancedTwentyOneTrimError (cleanCarrier cleanCount)
open P2EnhancedLiteralSieveError (literalCount mem_literalCarrier_iff)
open P2EnhancedTwentyOneManuscript (manuscriptSingle manuscriptPair manuscriptLocal)
open P2EnhancedTwentyOneManuscriptWords (manuscriptGamma manuscriptSwitched manuscriptTuples)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

def manuscriptWSeedSingletonFeedbackParents (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) :
    Finset (Fin (N + 1)) :=
  (manuscriptWSeedFeedbackSingles N t q j).image Prod.fst

/-- The actual second primes above the original Buchstab comparison cutoff. -/
def manuscriptWSeedSingletonFeedbackSeconds (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) (r : Fin (N + 1)) :
    Finset ℕ :=
  ((manuscriptWSeedFeedbackSingles N t q j).filter (fun p => p.1 = r)).image (fun p => p.2.val)

private theorem singletonPairs_members {N : ℕ} {t : ℕ × ℕ} {q : ℕ} {j : Fin 3}
    {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ manuscriptWSeedFeedbackSingles N t q j) :
    let Q := manuscriptPrimeLevel N t
    let old := [t.2, t.1, q]
    let parent := singleWord old r.1.val
    r.1 ∈ singleChildren (.w2 0 j) N Q old (physicalPrime N q) ∧
    r.2 ∈ singleChildren (.buchstab false (profile (relativePrime Q old r.1.val))) N Q
      parent (physicalPrime N r.1.val) ∧
    buchstabArgument Q parent r.2.val ≤ 11 / 5 := by
  rw [manuscriptWSeedFeedbackSingles, Finset.mem_map] at hr
  obtain ⟨⟨p, s⟩, hpair, rfl⟩ := hr
  obtain ⟨hp, hs⟩ := Finset.mem_sigma.mp hpair
  exact ⟨hp, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.1⟩

/-- The selected outer primes belong to the original coprime window. -/
theorem manuscriptWSeed_singleton_feedback_parents_subset {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (j : Fin 3) :
    let B := t.1 * t.2 * q
    let cut := seedCutoff (manuscriptPrimeLevel N t) B
    (manuscriptWSeedSingletonFeedbackParents N t q j).map Fin.valEmbedding ⊆
      primeWindow (B * N) (cut (227 / 50)) (cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) j)) := by
  intro B cut p hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨pair, hpair, rfl⟩ := Finset.mem_image.mp hr
  exact manuscriptWSeed_gamma234_child_window hN ht hq j (singletonPairs_members hpair).1

theorem manuscriptWSeed_singleton_feedback_window {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) {j : Fin 3}
    {r : Fin (N + 1) × Fin (N + 1)} (hr : r ∈ manuscriptWSeedFeedbackSingles N t q j) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    profile (relativePrime Q [t.2, t.1, q] r.1.val) ≤ 16 / 5 ∧
      r.2.val ∈ primeWindow 1 (seedCutoff Q (B * r.1.val) (16 / 5))
        (seedCutoff Q B (227 / 50)) := by
  intro B Q
  let U := Q / (B : ℝ)
  let x := pairPointAt U (r.1.val, r.2.val)
  let u := x 0
  let v := x 1
  have hm := (mem_manuscriptWSeedFeedbackSingles hN ht hq j r).mp hr
  have hU : 1 < U := (manuscriptWSeed_comparison_admitted hN ht hq).2.1
  have hU0 := zero_lt_one.trans hU
  have hlogU := Real.log_pos hU
  have hr₁ : (0 : ℝ) < r.1.val := Nat.cast_pos.mpr hm.1.1.pos
  have hr₂ : (0 : ℝ) < r.2.val := Nat.cast_pos.mpr hm.2.1.1.pos
  have hlo : (1 - u) / (16 / 5) ≤ v := hm.2.2.2.1
  have hhi : v < a0 := hm.2.2.2.2
  have hprofile : profile u ≤ 16 / 5 := by
    dsimp only [profile, s0]
    have hc := (div_le_iff₀ (by norm_num : (0 : ℝ) < 16 / 5)).mp hlo
    change v < (50 / 227 : ℝ) at hhi
    linarith only [hc, hhi]
  have hp : parentProduct [t.2, t.1, q] = B := by simp [B, parentProduct]; ac_rfl
  have hu : relativePrime Q [t.2, t.1, q] r.1.val = u := by
    simp only [relativePrime, residualLevel, hp, U, u, x, pairPointAt, Matrix.cons_val_zero]
  rw [hu]
  refine ⟨hprofile, mem_primeWindow.mpr ⟨hm.2.1.1, Nat.coprime_one_right _, ?_, ?_⟩⟩
  · change (Q / ((B * r.1.val : ℕ) : ℝ)) ^ (1 / (16 / 5 : ℝ)) ≤ (r.2.val : ℝ)
    rw [show Q / ((B * r.1.val : ℕ) : ℝ) = U / (r.1.val : ℝ) by
      simp only [U, Nat.cast_mul, div_div]]
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos hU0 hr₁) _) hr₂).mp
    rw [Real.log_rpow (div_pos hU0 hr₁), Real.log_div hU0.ne' hr₁.ne']
    have huLog : u * Real.log U = Real.log (r.1.val : ℝ) := div_mul_cancel₀ _ hlogU.ne'
    have hvLog : v * Real.log U = Real.log (r.2.val : ℝ) := div_mul_cancel₀ _ hlogU.ne'
    have hh := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by norm_num : (0 : ℝ) < 16 / 5)).mp hlo) hlogU.le
    nlinarith only [hh, huLog, hvLog]
  · change (r.2.val : ℝ) < U ^ (1 / (227 / 50 : ℝ))
    apply (Real.log_lt_log_iff hr₂ (Real.rpow_pos_of_pos hU0 _)).mp
    rw [Real.log_rpow hU0]
    change Real.log (r.2.val : ℝ) / Real.log U < a0 at hhi
    have h := (div_lt_iff₀ hlogU).mp hhi
    simpa only [a0, show (1 / (227 / 50 : ℝ)) = 50 / 227 by norm_num] using h

def manuscriptWSeedSingletonFeedbackRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let z := seedCutoff Q B (227 / 50)
  let u := seedCutoff Q B ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) j)
  let w (r : Fin (N + 1)) := seedCutoff Q (B * r.val) (16 / 5)
  let A := manuscriptWSeedSingletonFeedbackParents N t q j
  (-(∑ r ∈ A, cleanCount N B (B * r.val) (w r))) +
    (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z \ manuscriptWSeedSingletonFeedbackSeconds N t q j r,
      cleanCount N B (B * r.val * s) (s : ℝ)) -
    (∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N B (B * p) z)

theorem manuscriptWSeed_singleton_feedback_seconds_eq {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (j : Fin 3)
    {r : Fin (N + 1)} (hr : r ∈ manuscriptWSeedSingletonFeedbackParents N t q j) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    manuscriptWSeedSingletonFeedbackSeconds N t q j r =
      primeWindow (N * (B * r.val)) (seedCutoff Q (B * r.val) (16 / 5)) (seedCutoff Q B (227 / 50)) := by
  intro B Q
  obtain ⟨p, hp, hp₁⟩ := Finset.mem_image.mp hr
  have hmem := (mem_manuscriptWSeedFeedbackSingles hN ht hq j p).mp hp
  ext s
  constructor
  · intro hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hk, hk₁⟩ := Finset.mem_filter.mp hk
    have hsWin := mem_primeWindow.mp (manuscriptWSeed_singleton_feedback_window hN ht hq hk).2
    have hcop := ((mem_manuscriptWSeedFeedbackSingles hN ht hq j k).mp hk).2.1.2
    rw [hk₁] at hcop hsWin
    exact mem_primeWindow.mpr ⟨hsWin.1, hcop, hsWin.2.2⟩
  · intro hs
    obtain ⟨hsP, hsC, hsLo, hsHi⟩ := mem_primeWindow.mp hs
    have hU : 1 < Q / (B : ℝ) := (manuscriptWSeed_comparison_admitted hN ht hq).2.1
    have hU0 := zero_lt_one.trans hU
    have hlog := Real.log_pos hU
    have hrP : r.val.Prime := hp₁ ▸ hmem.1.1
    have hr0 : (0 : ℝ) < r.val := Nat.cast_pos.mpr hrP.pos
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hsP.pos
    let u := Real.log (r.val : ℝ) / Real.log (Q / (B : ℝ))
    let v := Real.log (s : ℝ) / Real.log (Q / (B : ℝ))
    have hu : u ∈ Set.Ioo a0 (P2EnhancedSeedSingletonPrimitive.cap j) := by
      simpa only [pairPointAt, Matrix.cons_val_zero, hp₁, u, Q, B] using hmem.2.2.1
    have hvHi : v < a0 := by
      change (s : ℝ) < (Q / (B : ℝ)) ^ (1 / (227 / 50 : ℝ)) at hsHi
      have h := Real.log_lt_log hs0 hsHi
      rw [Real.log_rpow hU0] at h
      apply (div_lt_iff₀ hlog).mpr
      exact (show (1 / (227 / 50) : ℝ) = a0 by norm_num [a0]) ▸ h
    have hsLt : s < r.val := by
      have h := (div_lt_div_iff_of_pos_right hlog).mp (hvHi.trans hu.1)
      exact_mod_cast (Real.log_lt_log_iff hs0 hr0).mp h
    let sFin : Fin (N + 1) := ⟨s, hsLt.trans r.isLt⟩
    have hvLo : (1 - u) / (16 / 5) ≤ v := by
      change (Q / ((B * r.val : ℕ) : ℝ)) ^ (1 / (16 / 5 : ℝ)) ≤ (s : ℝ) at hsLo
      rw [Nat.cast_mul, ← div_div] at hsLo
      have h := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hU0 hr0) _) hsLo
      rw [Real.log_rpow (div_pos hU0 hr0), Real.log_div hU0.ne' hr0.ne'] at h
      apply (le_div_iff₀ hlog).mpr
      have huLog : u * Real.log (Q / (B : ℝ)) = Real.log (r.val : ℝ) :=
        div_mul_cancel₀ _ hlog.ne'
      linarith only [h, huLog]
    have hpair := (mem_manuscriptWSeedFeedbackSingles hN ht hq j (r, sFin)).mpr
      ⟨hp₁ ▸ hmem.1, ⟨hsP, hsC⟩, hu, hvLo, hvHi⟩
    exact Finset.mem_image.mpr ⟨(r, sFin), Finset.mem_filter.mpr ⟨hpair, rfl⟩, rfl⟩

/-- The ordinary mass of the selected inner Buchstab window is paid by
the difference between the ordinary lower means at its two cutoffs. -/
theorem eventually_manuscriptWSeed_singleton_feedback_fibre_theta_le
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t, ∀ (j : Fin 3) (r : Fin (N + 1)),
      r ∈ manuscriptWSeedSingletonFeedbackParents N t q j →
      let B := t.1 * t.2 * q
      let D := B * r.val
      let Q := manuscriptPrimeLevel N t
      let g := profile (relativePrime Q [t.2, t.1, q] r.val)
      (∑ s ∈ manuscriptWSeedSingletonFeedbackSeconds N t q j r, Theta N Q {D * s} (fun _ => 1)) ≤
        (Real.log ((11 / 5 : ℝ) / (g - 1)) + epsilon) * Theta N Q {D} (fun _ => 1) := by
  obtain ⟨R₀, hR₀, hsum⟩ := primeCoefficient_source_log_uniform (B := 1) zero_le_one heps
  let eta : ℝ := a / (227 / 50)
  have heta : 0 < eta := by norm_num [eta, a]
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ eta) atTop atTop :=
    (tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually (eventually_ge_atTop R₀), eventually_ge_atTop (4 : ℕ)]
    with N hNlarge hN
  intro he E t ht q hq j r hr
  let B := t.1 * t.2 * q
  let D := B * r.val
  let Q := manuscriptPrimeLevel N t
  let U := Q / (B : ℝ)
  let R := Q / (D : ℝ)
  let z := seedCutoff Q B (227 / 50)
  let g := profile (relativePrime Q [t.2, t.1, q] r.val)
  have hN1 : 1 < N := by omega
  obtain ⟨hB, hU, hQN, _, hzN, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  obtain ⟨p, hp, hp₁⟩ := Finset.mem_image.mp hr
  have hmem := (mem_manuscriptWSeedFeedbackSingles hN1 ht hq j p).mp hp
  have hrP : r.val.Prime := hp₁ ▸ hmem.1.1
  have hd : 0 < D := Nat.mul_pos hB hrP.pos
  have hx : relativePrime Q [t.2, t.1, q] r.val =
      Real.log (r.val : ℝ) / Real.log U := by
    have hprod : parentProduct [t.2, t.1, q] = B := by simp [parentProduct, B]; ac_rfl
    simp only [relativePrime, residualLevel, hprod, U]
  have hgLo : 2 < g := by
    apply P2EnhancedSeedSingletonPrimitive.profile_gt_two
    rw [hx, ← hp₁]
    exact hmem.2.2.1.2.le.trans (P2EnhancedSeedSingletonPrimitive.literal_bounds j).2.2.2.1
  have hgHi : g ≤ 16 / 5 := by
    simpa only [g, hp₁] using (manuscriptWSeed_singleton_feedback_window hN1 ht hq hp).1
  have hU0 := zero_lt_one.trans hU
  have hR0 : 0 < R := by
    change 0 < Q / ((B * r.val : ℕ) : ℝ)
    rw [Nat.cast_mul, ← div_div]
    exact div_pos hU0 (Nat.cast_pos.mpr hrP.pos)
  have hz0 : 0 < z := Real.rpow_pos_of_pos hU0 _
  have hlogz : Real.log z = Real.log U / (227 / 50) := by
    change Real.log (U ^ (1 / (227 / 50 : ℝ))) = _
    rw [Real.log_rpow hU0]
    ring
  have hlogR : Real.log R = g * Real.log z := by
    change Real.log (Q / ((B * r.val : ℕ) : ℝ)) = _
    rw [Nat.cast_mul, ← div_div, Real.log_div hU0.ne' (Nat.cast_pos.mpr hrP.pos).ne', hlogz]
    change Real.log U - Real.log (r.val : ℝ) = g * (Real.log U / (227 / 50))
    dsimp only [g]
    rw [hx]
    unfold profile s0
    calc
      _ = (1 - Real.log (r.val : ℝ) / Real.log U) * Real.log U := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (Real.log_pos hU).ne']
      _ = _ := by ring
  have hzR : z ≤ R := by
    apply (Real.log_le_log_iff hz0 hR0).mp
    have hpos : 0 < Real.log z := hlogz ▸ div_pos (Real.log_pos hU) (by norm_num)
    rw [hlogR]
    nlinarith only [mul_pos (show 0 < g - 1 by linarith only [hgLo]) hpos]
  have hRlarge : R₀ ≤ R := hNlarge.trans (hzN.trans hzR)
  have hR := hR₀.trans_le hRlarge
  have hz : z = R ^ (1 / g) := by
    apply (Real.log_injOn_pos hz0 (Real.rpow_pos_of_pos hR0 _))
    rw [Real.log_rpow hR0, hlogR, ← mul_assoc, one_div_mul_cancel (by linarith only [hgLo]), one_mul]
  have hquad := hsum R hRlarge (fun _ => 1) (fun _ _ _ _ _ => le_rfl) (by simp)
    g (16 / 5) hgLo.le hgHi (by norm_num)
  have hquad' := (abs_le.mp hquad).2
  rw [show (16 / 5 : ℝ) - 1 = 11 / 5 by norm_num] at hquad'
  simp_rw [one_div] at hquad'
  rw [integral_inv_of_pos (show 0 < g - 1 by linarith only [hgLo])
    (by norm_num : (0 : ℝ) < 11 / 5)] at hquad'
  have hf (s : ℕ) (hs : s ∈ primeWindow 1 (R ^ (1 / (16 / 5 : ℝ))) z) :
      0 ≤ wuPrimeCoefficientWeight (fun _ => 1) R s := by
    have hsp := (mem_primeWindow.mp hs).1
    have hsR : (s : ℝ) < R := (mem_primeWindow.mp hs).2.2.2.trans_le hzR
    have hcoef := (div_lt_one (Real.log_pos hR)).mpr (Real.log_lt_log (Nat.cast_pos.mpr hsp.pos) hsR)
    exact div_nonneg zero_le_one (mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast hsp.two_le)) (sub_nonneg.mpr hcoef.le))
  have hsub : manuscriptWSeedSingletonFeedbackSeconds N t q j r ⊆
      primeWindow 1 (R ^ (1 / (16 / 5 : ℝ))) z := by
    rw [manuscriptWSeed_singleton_feedback_seconds_eq hN1 ht hq j hr]
    intro s hs
    obtain ⟨hsp, _, hlo, hhi⟩ := mem_primeWindow.mp hs
    exact mem_primeWindow.mpr ⟨hsp, Nat.coprime_one_right _, hlo, hhi⟩
  have hweight (s : ℕ) (hs : s ∈ manuscriptWSeedSingletonFeedbackSeconds N t q j r) :
      Theta N Q {D * s} (fun _ => 1) =
        Theta N Q {D} (fun _ => 1) * wuPrimeCoefficientWeight (fun _ => 1) R s := by
    rw [manuscriptWSeed_singleton_feedback_seconds_eq hN1 ht hq j hr] at hs
    obtain ⟨hsp, hsc, _, _⟩ := mem_primeWindow.mp hs
    obtain ⟨hscN, hscD⟩ := Nat.coprime_mul_iff_right.mp hsc
    have hs2 : 2 < s := by
      refine lt_of_le_of_ne hsp.two_le ?_
      intro h
      exact (hsp.coprime_iff_not_dvd.mp hscN) (h ▸ even_iff_two_dvd.mp he)
    have h := wu_inserted_theta_weight (by omega : 0 < N) hd hsp hs2 hscN hR
    rw [if_neg (hsp.coprime_iff_not_dvd.mp hscD)] at h
    have hw : 1 / ((s : ℝ) - 2) / (1 - Real.log s / Real.log R) =
        wuPrimeCoefficientWeight (fun _ => 1) R s := by
      unfold wuPrimeCoefficientWeight
      rw [div_div]
    change _ = _ * (1 / ((s : ℝ) - 2) / (1 - Real.log s / Real.log R)) at h
    rw [hw] at h
    simp only [Theta, Finset.sum_singleton, one_mul, Nat.cast_mul]
    rw [h]
    simp only [mul_assoc]
  have hth : 0 ≤ Theta N Q {D} (fun _ => 1) := by
    exact (P2EnhancedTwentyOneSameQWeighted.Theta_pos hN Q {D} (fun _ => 1)
      (fun _ hm => (Finset.mem_singleton.mp hm).symm ▸ hd) (fun _ _ => zero_le_one)
      (fun _ hm => (Finset.mem_singleton.mp hm).symm ▸ hR)
      ⟨D, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hmain : (∑ s ∈ manuscriptWSeedSingletonFeedbackSeconds N t q j r,
      wuPrimeCoefficientWeight (fun _ => 1) R s) ≤ Real.log ((11 / 5 : ℝ) / (g - 1)) + epsilon := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s hs _ => hf s hs)).trans
    rw [hz]
    simp only [one_div]
    linarith only [hquad']
  change _ ≤ (Real.log ((11 / 5 : ℝ) / (g - 1)) + epsilon) * Theta N Q {D} (fun _ => 1)
  rw [show (∑ s ∈ manuscriptWSeedSingletonFeedbackSeconds N t q j r, Theta N Q {D * s} (fun _ => 1)) =
      ∑ s ∈ manuscriptWSeedSingletonFeedbackSeconds N t q j r,
        Theta N Q {D} (fun _ => 1) * wuPrimeCoefficientWeight (fun _ => 1) R s from Finset.sum_congr rfl hweight,
    ← Finset.mul_sum, mul_comm (Real.log ((11 / 5 : ℝ) / (g - 1)) + epsilon) (Theta N Q {D} (fun _ => 1))]
  exact mul_le_mul_of_nonneg_left hmain hth

/-- The positive inner terms in the exact negative-window complement
can only count prime divisors of N. The entire inner complement is
paid by the centre error, with both negative counts kept at their cutoffs. -/
theorem eventually_manuscriptWSeed_negative_feedback_inner_paid (delta : ℝ) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ j : Fin 3, manuscriptWSeedSingletonFeedbackRemainder N t q j) ≤
        -(∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ∑ j : Fin 3,
            let B := t.1 * t.2 * q
            let cut := seedCutoff (manuscriptPrimeLevel N t) B
            let z := cut (227 / 50)
            let u := cut ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) j)
            let A := manuscriptWSeedSingletonFeedbackParents N t q j
            (∑ r ∈ A, cleanCount N B (B * r.val)
              (seedCutoff (manuscriptPrimeLevel N t) (B * r.val) (16 / 5))) +
            ∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N B (B * p) z) +
        delta * singularNormalization N := by
  let C : ℝ := 3 / Real.log 2 ^ 6
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨T, hT, hreserve⟩ := P2EnhancedCollisionThetaPayment.power_log_error_budget 6
    (C := C) (α := 1) (ε := delta * twinPrimeConstant)
    (by unfold C; positivity) zero_lt_one (mul_pos hdelta twinPrimeConstant_pos)
  filter_upwards [eventually_ge_atTop T] with N hNT
  intro he E
  have hN := hT.trans hNT
  have hN1 : 1 < N := by omega
  have hN4 : 4 ≤ N := by omega
  let A := manuscriptWSeedSingletonFeedbackParents N
  let P (t : ℕ × ℕ) (q : ℕ) (j : Fin 3) (r : Fin (N + 1)) :=
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    primeWindow 1 (seedCutoff Q (B * r.val) (16 / 5)) (seedCutoff Q B (227 / 50)) \
      manuscriptWSeedSingletonFeedbackSeconds N t q j r
  let O (t : ℕ × ℕ) (q : ℕ) (r : Fin (N + 1)) (s : ℕ) :=
    let B := t.1 * t.2 * q
    cleanCarrier N B (B * r.val * s) (s : ℝ)
  let X (j : Fin 3) :=
    (manuscriptRows N E).sigma fun t => (manuscriptWSeedPrimes N t).sigma fun q =>
      (A t q j).sigma fun r => (P t q j r).sigma (O t q r)
  let W (n : ℕ) := (N - n).primeFactors
  let Y := N.primeFactors.sigma fun n => W n ×ˢ (W n ×ˢ (W n ×ˢ (W n ×ˢ W n)))
  let L := Real.log (N : ℝ) / Real.log 2
  have hL : 0 ≤ L := by unfold L; positivity
  have hNf : (N.primeFactors.card : ℝ) ≤ L :=
    (le_div_iff₀ h2).mpr (primeFactors_card_mul_log_two_le N (by omega))
  have hY : (Y.card : ℝ) ≤ L ^ 6 := by
    have hW (n : ℕ) (hn : n ∈ N.primeFactors) : ((W n).card : ℝ) ≤ L := by
      have hnLt : n < N := (Nat.le_of_dvd (by omega)
        (Nat.mem_primeFactors.mp hn).2.1).lt_of_ne (by
          intro h; subst n
          exact (omega3_prime_output_lt hN4 he (Nat.mem_primeFactors.mp hn).1 (by omega)).false)
      apply (le_div_iff₀ h2).mpr
      exact (primeFactors_card_mul_log_two_le (N - n) (Nat.sub_pos_of_lt hnLt)).trans
        (Real.log_le_log (by exact_mod_cast Nat.sub_pos_of_lt hnLt) (by exact_mod_cast Nat.sub_le N n))
    unfold Y
    simp only [Finset.card_sigma, Finset.card_product, Nat.cast_sum, Nat.cast_mul]
    calc
      _ ≤ ∑ _n ∈ N.primeFactors, L ^ 5 := by
        apply Finset.sum_le_sum
        intro n hn
        have hnW := hW n hn
        have hnon : (0 : ℝ) ≤ (W n).card := Nat.cast_nonneg _
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
          (mul_le_mul hnW (mul_le_mul hnW (mul_le_mul hnW (mul_le_mul hnW hnW hnon hL) (by positivity) hL)
            (by positivity) hL) (by positivity) hL)
      _ ≤ L ^ 6 := by
        simp only [Finset.sum_const, nsmul_eq_mul, pow_succ _ 5]
        rw [mul_comm (L ^ 5) L]
        exact mul_le_mul_of_nonneg_right hNf (pow_nonneg hL _)
  have hX (j : Fin 3) : (X j).card ≤ Y.card := by
    let f (x : Σ _ : ℕ × ℕ, Σ _ : ℕ, Σ _ : Fin (N + 1), Σ _ : ℕ, ℕ) :
        Σ _ : ℕ, ℕ × ℕ × ℕ × ℕ × ℕ :=
      ⟨x.2.2.2.2, x.1.1, x.1.2, x.2.1, x.2.2.1.val, x.2.2.2.1⟩
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨t, q, r, s, n⟩ hx
      obtain ⟨ht, hx⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hq, hx⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hr, hx⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hs, hn⟩ := Finset.mem_sigma.mp hx
      let B := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      change r ∈ A t q j at hr
      change s ∈ P t q j r at hs
      change n ∈ O t q r s at hn
      have hsWin := mem_primeWindow.mp (Finset.mem_sdiff.mp hs).1
      have hsMiss := (Finset.mem_sdiff.mp hs).2
      rw [manuscriptWSeed_singleton_feedback_seconds_eq hN1 ht hq j hr] at hsMiss
      obtain ⟨hn, hclean⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnLt, hnP, hd, _⟩ := (mem_literalCarrier_iff hN4 he).mp hn
      have hrChild := Finset.mem_image.mp hr
      obtain ⟨p, hp, hp₁⟩ := hrChild
      have hpM := (mem_manuscriptWSeedFeedbackSingles hN1 ht hq j p).mp hp
      have hrP : r.val.Prime := hp₁ ▸ hpM.1.1
      have hrZ : seedCutoff Q B (227 / 50) < (r.val : ℝ) := by
        have hU : 1 < Q / (B : ℝ) := (manuscriptWSeed_comparison_admitted hN1 ht hq).2.1
        have hu := hpM.2.2.1.1
        change a0 < Real.log (p.1.val : ℝ) / Real.log (Q / (B : ℝ)) at hu
        rw [hp₁] at hu
        apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hU) _) (Nat.cast_pos.mpr hrP.pos)).mp
        rw [Real.log_rpow (zero_lt_one.trans hU)]
        exact (show a0 = (1 / (227 / 50) : ℝ) by norm_num [a0]) ▸ (lt_div_iff₀ (Real.log_pos hU)).mp hu
      have hsr : s < r.val := by exact_mod_cast hsWin.2.2.2.trans hrZ
      have hcopR : s.Coprime r.val :=
        hsWin.1.coprime_iff_not_dvd.mpr (fun h =>
          hsr.ne (((Nat.dvd_prime hrP).mp h).resolve_left hsWin.1.ne_one))
      have hd' : (r.val * s) ∣ (N - n) / B := by
        apply (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right B r.val).trans (dvd_mul_right _ _) |>.trans hd)).mpr
        simpa only [← mul_assoc] using hd
      have hcopB : s.Coprime B :=
        ((hclean.2.coprime_dvd_right ((dvd_mul_left s r.val).trans hd')).symm)
      have hsn : ¬ s.Coprime N := by
        intro hnC
        apply hsMiss
        exact mem_primeWindow.mpr ⟨hsWin.1, Nat.coprime_mul_iff_right.mpr
          ⟨hnC, Nat.coprime_mul_iff_right.mpr ⟨hcopB, hcopR⟩⟩, hsWin.2.2⟩
      have hsN : s ∣ N := Not.imp_symm hsWin.1.coprime_iff_not_dvd.mpr hsn
      have hsDiv := (dvd_mul_left s (B * r.val)).trans hd
      have hsnEq : s = n := ((Nat.dvd_prime hnP).mp (by
        have h := Nat.dvd_sub hsN hsDiv
        rwa [show N - (N - n) = n by omega] at h)).resolve_left hsWin.1.ne_one
      have hd0 : N - n ≠ 0 := (Nat.sub_pos_of_lt hnLt).ne'
      have hmarked (x : ℕ) (hxP : x.Prime) (hxD : x ∣ B * r.val * s) :
          x ∈ W n := Nat.mem_primeFactors.mpr ⟨hxP, hxD.trans hd, hd0⟩
      have hBdiv : B ∣ B * r.val * s := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
      have h₁ := hmarked t.1 (manuscriptWSeed_prefix_prime_coprime hN1 ht hq 0).1
        (((dvd_mul_right t.1 t.2).trans (dvd_mul_right _ _)).trans hBdiv)
      have h₂ := hmarked t.2 (manuscriptWSeed_prefix_prime_coprime hN1 ht hq 1).1
        (((dvd_mul_left t.2 t.1).trans (dvd_mul_right _ _)).trans hBdiv)
      have h₃ := hmarked q (manuscriptWSeed_prefix_prime_coprime hN1 ht hq 2).1
        ((dvd_mul_left q (t.1 * t.2)).trans hBdiv)
      have h₄ := hmarked r.val hrP ((dvd_mul_left r.val B).trans (dvd_mul_right _ _))
      have h₅ := hmarked s hsWin.1 (dvd_mul_left _ _)
      exact Finset.mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr ⟨hnP, hsnEq ▸ hsN, by omega⟩,
        Finset.mem_product.mpr ⟨h₁, Finset.mem_product.mpr ⟨h₂, Finset.mem_product.mpr
          ⟨h₃, Finset.mem_product.mpr ⟨h₄, h₅⟩⟩⟩⟩⟩
    · rintro ⟨⟨x, y⟩, q, r, s, n⟩ _ ⟨⟨x', y'⟩, q', r', s', n'⟩ _ h
      simp only [f, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, Fin.val_inj] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
  have hinner : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, ∑ j : Fin 3,
      ∑ r ∈ A t q j, ∑ s ∈ P t q j r, ((O t q r s).card : ℝ)) ≤ delta * singularNormalization N := by
    calc
      _ = ∑ j : Fin 3, ((X j).card : ℝ) := by
        simp only [X, Finset.card_sigma, Nat.cast_sum]
        simp_rw [Finset.sum_comm (s := manuscriptWSeedPrimes N _) (t := (Finset.univ : Finset (Fin 3)))]
        exact Finset.sum_comm
      _ ≤ ∑ _j : Fin 3, L ^ 6 := Finset.sum_le_sum (fun j _ => (Nat.cast_le.mpr (hX j)).trans hY)
      _ = C * (N : ℝ) * Real.log N ^ 6 / (N : ℝ) ^ (1 : ℝ) := by
        simp only [C, L, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, div_pow, Real.rpow_one]
        field_simp [(by positivity : (N : ℝ) ≠ 0)]
      _ ≤ delta * twinPrimeConstant * N / Real.log N ^ 2 := hreserve N hNT
      _ = delta * (twinPrimeConstant * N / Real.log N ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (singularNormalization_lower N) hdelta.le
  unfold manuscriptWSeedSingletonFeedbackRemainder cleanCount
  dsimp only [A, P, O] at hinner
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith only [hinner]

private theorem singleton_count_split {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) (j : Fin 3) :
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let z := seedCutoff Q B (227 / 50)
    let u := seedCutoff Q B ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) j)
    (-manuscriptSingle N B z u) = manuscriptWSeedSingletonFeedbackRemainder N t q j +
      (∑ r ∈ manuscriptWSeedFeedbackSingles N t q j,
        cleanCount N B (B * r.1.val * r.2.val) (r.2.val : ℝ)) := by
  intro B Q z u
  let F := manuscriptWSeedFeedbackSingles N t q j
  let A := manuscriptWSeedSingletonFeedbackParents N t q j
  let w (r : Fin (N + 1)) := seedCutoff Q (B * r.val) (16 / 5)
  let C (r : Fin (N + 1)) (s : ℕ) := cleanCount N B (B * r.val * s) (s : ℝ)
  have hA : A ⊆ singleChildren (.w2 0 j) N Q [t.2, t.1, q] (physicalPrime N q) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact (singletonPairs_members hp).1
  have hsup (r : Fin (N + 1)) (hr : r ∈ A) :
      profile (relativePrime Q [t.2, t.1, q] r.val) ≤ 16 / 5 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact (manuscriptWSeed_singleton_feedback_window hN ht hq hp).1
  have hsec (r : Fin (N + 1)) : manuscriptWSeedSingletonFeedbackSeconds N t q j r ⊆ primeWindow 1 (w r) z := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hpF, hp₁⟩ := Finset.mem_filter.mp hp
    rw [← hp₁]
    exact (manuscriptWSeed_singleton_feedback_window hN ht hq hpF).2
  have hsum :
      (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z, C r s) =
      (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z \ manuscriptWSeedSingletonFeedbackSeconds N t q j r, C r s) +
      (∑ r ∈ F, C r.1 r.2.val) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := A) (g := Prod.fst)
      (fun p hp => Finset.mem_image_of_mem Prod.fst hp) (fun r => C r.1 r.2.val)
    rw [← hfib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have himg : (∑ s ∈ manuscriptWSeedSingletonFeedbackSeconds N t q j r, C r s) =
        ∑ p ∈ F.filter (fun p => p.1 = r), C p.1 p.2.val := by
      unfold manuscriptWSeedSingletonFeedbackSeconds
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
      · intro p hp p' hp' heq
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm)
          (Fin.ext heq)
    rw [← himg]
    exact (Finset.sum_sdiff (hsec r)).symm
  have h := manuscriptWSeed_gamma234_buchstab hN ht hq j A hA hsup
  change -manuscriptSingle N B z u =
    (-(∑ r ∈ A, cleanCount N B (B * r.val) (w r))) +
      (∑ r ∈ A, ∑ s ∈ primeWindow 1 (w r) z, C r s) -
      (∑ p ∈ primeWindow 1 z u \ A.map Fin.valEmbedding, cleanCount N B (B * p) z) at h
  rw [h, hsum]
  dsimp only [manuscriptWSeedSingletonFeedbackRemainder, B, z, u, w, Q, A, F, C]
  ring

private def pairFeedbackCount {N : ℕ} (t : ℕ × ℕ) (q : ℕ) (j : Fin 4)
    (r : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  cleanCount N B (B * r.1.val * r.2.val)
    (if j.val < 2 then seedCutoff Q B (227 / 50) else (r.1.val : ℝ))

private def singletonFeedbackCount {N : ℕ} (t : ℕ × ℕ) (q : ℕ)
    (r : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  let B := t.1 * t.2 * q
  cleanCount N B (B * r.1.val * r.2.val) (r.2.val : ℝ)

def manuscriptWSeedOrdinaryFeedbackRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 2) : ℝ :=
  let B := t.1 * t.2 * q
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  let z := cut (227 / 50)
  let u := cut ((![29 / 10, 353 / 100] : Fin 2 → ℝ) j)
  let v := cut ((![227 / 50, 29 / 10] : Fin 2 → ℝ) j)
  let w := cut ((![29 / 10, 61 / 25] : Fin 2 → ℝ) j)
  let A := (primeWindow 1 v w ×ˢ primeWindow 1 z u).filter (fun p : ℕ × ℕ =>
    p.2 < p.1 ∧ z < (p.2 : ℝ) ∧ v < (p.1 : ℝ))
  ∑ p ∈ A \ (manuscriptWSeedFeedbackPairs N t q (j.castLE (by decide : 2 ≤ 4))).image
    (fun r => (r.2.val, r.1.val)), cleanCount N B (B * p.2 * p.1) z

def manuscriptWSeedMovingFeedbackRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (j : Fin 2) : ℝ :=
  let B := t.1 * t.2 * q
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  let A := manuscriptTuples (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
    (cut (61 / 25)) (cut (11 / 5)) (7 + j.val)
  ∑ l ∈ A \ (manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j)).image
    (fun r => [r.1.val, r.2.val]), cleanCount N B (B * l.prod) (l.getD (l.length - 2) 0)

def manuscriptWSeedFeedbackTail (N B : ℕ) (cut : ℝ → ℝ) : ℝ :=
  ((secondFunctionalMotherPrefixIndices.drop 2).map
    (manuscriptGamma N B (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
      (cut (61 / 25)) (cut (11 / 5)))).sum

/-- The signed cost left after extracting the seven actual feedback sets.
This includes the original anchors, untouched switched tail, and each
explicit complementary finite sum from the earlier occurrences. -/
def manuscriptWSeedFeedbackRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let B := t.1 * t.2 * q
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  4 * cleanCount N B B (cut (227 / 50)) + cleanCount N B B (cut (353 / 100)) +
    (∑ j : Fin 3, manuscriptWSeedSingletonFeedbackRemainder N t q j) +
    (∑ j : Fin 2, manuscriptWSeedOrdinaryFeedbackRemainder N t q j) +
    (∑ j : Fin 2, manuscriptWSeedMovingFeedbackRemainder N t q j) + manuscriptWSeedFeedbackTail N B cut

/-- The seven positive child counts, with the original window labels
and all cofactor cutoffs retained. -/
def manuscriptWSeedFeedbackCount (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  (∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j, singletonFeedbackCount t q r) +
    (∑ j : Fin 4, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j, pairFeedbackCount t q j r)

/-- The original positive and negative occurrences give seven positive
child counts with the genuine complementary signed cost. -/
theorem manuscriptWSeed_twentyOne_feedback_split {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    manuscriptWSeedTwentyOne N t q = manuscriptWSeedFeedbackRemainder N t q +
      manuscriptWSeedFeedbackCount N t q := by
  let B := t.1 * t.2 * q
  let cut := seedCutoff (manuscriptPrimeLevel N t) B
  let z₀ := cut (227 / 50)
  let z₁ := cut (353 / 100)
  let z₂ := cut (29 / 10)
  let z₃ := cut (61 / 25)
  let z₄ := cut (11 / 5)
  have hs₀ := singleton_count_split hN ht hq 0
  have hs₁ := singleton_count_split hN ht hq 1
  have hs₂ := singleton_count_split hN ht hq 2
  have hOrd (j : Fin 2) := manuscriptWSeed_gamma56_split hN ht hq j
    (manuscriptWSeedFeedbackPairs N t q (j.castLE (by decide : 2 ≤ 4))) (Finset.filter_subset _ _)
  have hMov (j : Fin 2) := manuscriptWSeed_gamma78_split hN ht hq j
    (manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j)) (Finset.filter_subset _ _)
  have h5 : manuscriptPair N B z₀ z₂ z₀ z₂ =
      (∑ r ∈ manuscriptWSeedFeedbackPairs N t q 0, pairFeedbackCount t q 0 r) +
        manuscriptWSeedOrdinaryFeedbackRemainder N t q 0 := hOrd 0
  have h6 : manuscriptPair N B z₀ z₁ z₂ z₃ =
      (∑ r ∈ manuscriptWSeedFeedbackPairs N t q 1, pairFeedbackCount t q 1 r) +
        manuscriptWSeedOrdinaryFeedbackRemainder N t q 1 := hOrd 1
  have h7 : manuscriptGamma N B z₀ z₁ z₂ z₃ z₄ 7 =
      (∑ r ∈ manuscriptWSeedFeedbackPairs N t q 2, pairFeedbackCount t q 2 r) +
        manuscriptWSeedMovingFeedbackRemainder N t q 0 := hMov 0
  have h8 : manuscriptGamma N B z₀ z₁ z₂ z₃ z₄ 8 =
      (∑ r ∈ manuscriptWSeedFeedbackPairs N t q 3, pairFeedbackCount t q 3 r) +
        manuscriptWSeedMovingFeedbackRemainder N t q 1 := hMov 1
  have hsw : manuscriptSwitched N B z₀ z₁ z₂ z₃ z₄ =
      manuscriptGamma N B z₀ z₁ z₂ z₃ z₄ 7 +
        (manuscriptGamma N B z₀ z₁ z₂ z₃ z₄ 8 + manuscriptWSeedFeedbackTail N B cut) := rfl
  change -manuscriptSingle N B z₀ z₄ = manuscriptWSeedSingletonFeedbackRemainder N t q 0 +
    (∑ r ∈ manuscriptWSeedFeedbackSingles N t q 0, singletonFeedbackCount t q r) at hs₀
  change -manuscriptSingle N B z₀ z₂ = manuscriptWSeedSingletonFeedbackRemainder N t q 1 +
    (∑ r ∈ manuscriptWSeedFeedbackSingles N t q 1, singletonFeedbackCount t q r) at hs₁
  change -manuscriptSingle N B z₀ z₃ = manuscriptWSeedSingletonFeedbackRemainder N t q 2 +
    (∑ r ∈ manuscriptWSeedFeedbackSingles N t q 2, singletonFeedbackCount t q r) at hs₂
  change 4 * cleanCount N B B z₀ + cleanCount N B B z₁ -
    manuscriptSingle N B z₀ z₄ - manuscriptSingle N B z₀ z₂ - manuscriptSingle N B z₀ z₃ +
    manuscriptPair N B z₀ z₂ z₀ z₂ + manuscriptPair N B z₀ z₁ z₂ z₃ +
    manuscriptSwitched N B z₀ z₁ z₂ z₃ z₄ = _
  simp only [sub_eq_add_neg, hs₀, hs₁, hs₂, h5, h6, hsw, h7, h8,
    manuscriptWSeedFeedbackRemainder, manuscriptWSeedFeedbackCount,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
  dsimp only [B, cut, z₀, z₁]
  ring


/-- The preceding short-seed counts on the seven actual tagged
children, with the same total level and their own enlarged moduli. -/
def manuscriptWSeedFeedbackSeedCount (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let C (r : Fin (N + 1) × Fin (N + 1)) :=
    let D := B * r.1.val * r.2.val
    literalCount N D (seedCutoff Q D (11 / 5))
  (∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j, C r) +
    ∑ j : Fin 4, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j, C r

/-- Each occurrence uses its preceding short-seed count at the same
actual prefix. Cutoff monotonicity includes all of its cleaned outputs. -/
theorem manuscriptWSeed_feedback_count_le_seed_count {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    manuscriptWSeedFeedbackCount N t q ≤ manuscriptWSeedFeedbackSeedCount N t q := by
  have hN1 : 1 < N := by omega
  unfold manuscriptWSeedFeedbackCount manuscriptWSeedFeedbackSeedCount
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨hr₁, hr₂, hshort⟩ := singletonPairs_members hr
    exact cleanCount_le_literalCount_of_cutoff_le hN he
      (manuscriptWSeed_singleton_feedback_admitted hN1 ht hq j r.1 r.2 hr₁ hr₂ hshort).2.2.1
  · apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨hpair, hshort⟩ := Finset.mem_filter.mp hr
    exact cleanCount_le_literalCount_of_cutoff_le hN he
      (manuscriptWSeed_pair_feedback_admitted hN1 ht hq j r hpair hshort).2.2.1

/-- The same-level mass of the seven actual tagged feedback families. -/
def manuscriptWSeedFeedbackTheta (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  (∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j,
    Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)) +
  ∑ j : Fin 4, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j,
    Theta N Q {B * r.1.val * r.2.val} (fun _ => 1)

/-- The next twenty-one-term cost and its finite correction, summed over
the same seven families and on the same physical level Q. -/
def manuscriptWSeedFeedbackChildBudget (epsilon : ℝ) (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let C (r : Fin (N + 1) × Fin (N + 1)) :=
    let D := B * r.1.val * r.2.val
    manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1)
  (∑ j : Fin 3, ∑ r ∈ manuscriptWSeedFeedbackSingles N t q j, C r) +
    (∑ j : Fin 4, ∑ r ∈ manuscriptWSeedFeedbackPairs N t q j, C r)

/-- One actual substitution of the next counts into Gamma2–Gamma8. The
remainder is the explicit complement and the child comparison has its
original factor 1/5. -/
theorem eventually_manuscriptWSeed_feedback_substitute (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop) (t : ℕ × ℕ),
      t ∈ manuscriptRows N E → ∀ q ∈ manuscriptWSeedPrimes N t,
      manuscriptWSeedTwentyOne N t q ≤ manuscriptWSeedFeedbackRemainder N t q +
        manuscriptWSeedFeedbackChildBudget epsilon N t q / 5 := by
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    eventually_manuscriptWSeed_pair_feedback_comparison epsilon heps,
    eventually_manuscriptWSeed_singleton_feedback_comparison epsilon heps] with N hN hp hs
  intro he E t ht q hq
  have hPair (j : Fin 4) (r : Fin (N + 1) × Fin (N + 1))
      (hr : r ∈ manuscriptWSeedFeedbackPairs N t q j) :
      5 * pairFeedbackCount t q j r ≤
        (let D := t.1 * t.2 * q * r.1.val * r.2.val
         let Q := manuscriptPrimeLevel N t
         manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1)) := by
    obtain ⟨hr, hpSupport⟩ := Finset.mem_filter.mp hr
    exact hp he E t ht q hq j r hr hpSupport
  have hSingle (j : Fin 3) (r : Fin (N + 1) × Fin (N + 1))
      (hr : r ∈ manuscriptWSeedFeedbackSingles N t q j) :
      5 * singletonFeedbackCount t q r ≤
        (let D := t.1 * t.2 * q * r.1.val * r.2.val
         let Q := manuscriptPrimeLevel N t
         manuscriptWSeedChildTwentyOne N D Q + epsilon * Theta N Q {D} (fun _ => 1)) := by
    obtain ⟨hr₁, hr₂, hw⟩ := singletonPairs_members hr
    exact hs he E t ht q hq j r.1 r.2 hr₁ hr₂ hw
  have hscaled : 5 * manuscriptWSeedFeedbackCount N t q ≤
      manuscriptWSeedFeedbackChildBudget epsilon N t q := by
    unfold manuscriptWSeedFeedbackCount manuscriptWSeedFeedbackChildBudget
    simp only [mul_add, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (hSingle j)))
      (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (hPair j)))
  rw [manuscriptWSeed_twentyOne_feedback_split hN ht hq]
  linarith only [hscaled]

/-- The substitution is available in the actual sixth-row lower count.
The parent and child corrections are measured at their respective
prefixes, on the same Q, before each division by five. -/
theorem eventually_manuscriptRows_lower_of_feedback_children (epsilon eta delta : ℝ)
    (heps : 0 < epsilon) (heta : 0 < eta) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E,
        let B := t.1 * t.2
        let Q := manuscriptPrimeLevel N t
        (sourceSieveCount N B (B * N) (manuscriptSeedParentCutoff N t) : ℝ) -
          (∑ q ∈ manuscriptWSeedPrimes N t,
            (manuscriptWSeedFeedbackRemainder N t q +
              manuscriptWSeedFeedbackChildBudget eta N t q / 5 +
              epsilon * Theta N Q {B * q} (fun _ => 1))) / 5) -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  filter_upwards [eventually_manuscriptRows_lower_of_clean_seed epsilon delta heps hdelta,
    eventually_manuscriptWSeed_feedback_substitute eta heta] with N hclean hchild
  intro he E
  refine le_trans (sub_le_sub_right (Finset.sum_le_sum fun t ht => ?_) _) (hclean he E)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro q hq
  exact add_le_add_left (hchild he E t ht q hq) _


end

end ImbalancedChen.P5U6CausalLevelGeometry
