import ImbalancedChen.P5U6ManuscriptPairAnalytic
import ImbalancedChen.P4BLogSavingBudget

/-! The original ordinary pair carrier needs one global classical payment.
The non-coprime marks can only count prime outputs dividing the target. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical BigOperators
open P5CausalPrimeCorrectionPayment (cutoff)
open P2EnhancedTwentyOneTrimError (cleanCount cleanCarrier)
open P2EnhancedLiteralSieveError (mem_literalCarrier_iff)
open P2EnhancedTwentyOneSameQWeighted (Theta)
open P2EnhancedSingletonSignedAP (largePrimeDivisors_card_le)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

private abbrev PairLabel := Σ _ : ℕ × ℕ, Σ _ : ℕ, Σ _ : Fin 2, ℕ × ℕ

private def pairLabels (N : ℕ) (E : ℕ × ℕ → Prop) : Finset PairLabel :=
  (manuscriptRows N E).sigma fun t => (manuscriptWSeedPrimes N t).sigma fun q =>
    (Finset.univ : Finset (Fin 2)).sigma fun i => manuscriptWSeedOrdinaryPairs N t q i

private def pairBase (j : PairLabel) : ℕ := j.1.1 * j.1.2 * j.2.1

private def pairPrefix (j : PairLabel) : ℕ := pairBase j * j.2.2.2.1 * j.2.2.2.2

private def pairSlot (j : PairLabel) : Fin 5 → ℕ := ![j.1.1, j.1.2, j.2.1, j.2.2.2.1, j.2.2.2.2]

private theorem pairPrefix_eq (j : PairLabel) : (∏ i, pairSlot j i) = pairPrefix j := by
  simp only [pairSlot, pairPrefix, pairBase, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_one, mul_assoc]

/-- The three physical seed marks are prime and exceed the common
large-prime floor used by both ordinary pair families. -/
theorem manuscriptWSeed_parent_slot_prime_floor {N q : ℕ} {E : ℕ × ℕ → Prop} {t : ℕ × ℕ}
    (hN : 1 < N) (ht : t ∈ manuscriptRows N E) (hq : q ∈ manuscriptWSeedPrimes N t)
    (k : Fin 3) :
    let p := (![t.1, t.2, q] : Fin 3 → ℕ) k
    p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ p := by
  obtain ⟨hb, _, _, hf, _, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  have hp := (manuscriptWSeed_prefix_prime_coprime hN ht hq k).1
  refine ⟨hp, hf _ (Nat.mem_primeFactors.mpr ⟨hp, ?_, hb.ne'⟩)⟩
  fin_cases k
  · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  · exact dvd_mul_left _ _

private theorem pairLabel_prime_floor {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {j : PairLabel} (hj : j ∈ pairLabels N E) (i : Fin 5) :
    (pairSlot j i).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ pairSlot j i := by
  obtain ⟨ht, hrest⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hq, hpair⟩ := Finset.mem_sigma.mp hrest
  have hp := (Finset.mem_filter.mp (Finset.mem_sigma.mp hpair).2).1
  have hp' := Finset.mem_filter.mp hp
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp'.1
  have hx' := mem_primeWindow.mp hx
  have hy' := mem_primeWindow.mp hy
  have hz := (manuscriptWSeed_comparison_admitted hN ht hq).2.2.2.2.1
  fin_cases i
  · exact manuscriptWSeed_parent_slot_prime_floor hN ht hq 0
  · exact manuscriptWSeed_parent_slot_prime_floor hN ht hq 1
  · exact manuscriptWSeed_parent_slot_prime_floor hN ht hq 2
  · exact ⟨hx'.1, hz.trans hx'.2.2.1⟩
  · exact ⟨hy'.1, (hz.trans hx'.2.2.1).trans (by exact_mod_cast hp'.2.1.le)⟩

private theorem pairPrefix_pos {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {j : PairLabel} (hj : j ∈ pairLabels N E) : 0 < pairPrefix j := by
  rw [← pairPrefix_eq]
  exact Finset.prod_pos fun i _ => (pairLabel_prime_floor hN hj i).1.pos

private def pairMultiplicity : ℕ := 2 * ⌊1 / (a / (227 / 50))⌋₊ ^ 5

private theorem prime_prefix_count_le {ι : Type*} {rank : ℕ} {N m : ℕ} {eta : ℝ}
    (hN : 1 < N) (hm : 0 < m) (hmN : m ≤ N) (heta : 0 < eta)
    (S : Finset ι) (baseModulus : ι → ℕ) (tag : ι → Fin 2) (slot : ι → Fin rank → ℕ)
    (hprod : ∀ j, (∏ i, slot j i) = baseModulus j)
    (hinjective : ∀ ⦃j k⦄, j ∈ S → k ∈ S → tag j = tag k → slot j = slot k → j = k)
    (hfloor : ∀ j ∈ S, ∀ i, (slot j i).Prime ∧ (N : ℝ) ^ eta ≤ slot j i)
    (hd : ∀ j ∈ S, baseModulus j ∣ m) : S.card ≤ 2 * ⌊1 / eta⌋₊ ^ rank := by
  let P := m.primeFactors.filter (fun p : ℕ => (N : ℝ) ^ eta ≤ p)
  have hmem (j : S) (i : Fin rank) : slot j.val i ∈ P := by
    have h := hfloor j.val j.property i
    have hi : slot j.val i ∣ baseModulus j.val := by
      rw [← hprod]
      exact dvd_prod_of_mem (slot j.val) (Finset.mem_univ i)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.1, hi.trans (hd _ j.property), hm.ne'⟩, h.2⟩
  let encode (j : S) : Fin 2 × (Fin rank → P) := (tag j.val, fun i => ⟨slot j.val i, hmem j i⟩)
  have hinj : Function.Injective encode := by
    intro j k h
    apply Subtype.ext
    apply hinjective j.property k.property
    · exact congrArg Prod.fst h
    · funext i
      exact congrArg (fun w : Fin 2 × (Fin rank → P) => (w.2 i).val) h
  have hcard : S.card ≤ 2 * P.card ^ rank := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi_const, Fintype.card_coe] using
      Fintype.card_le_of_injective encode hinj
  exact hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (largePrimeDivisors_card_le hN hm hmN heta) _))

private theorem pairLabel_eq_of_tag_slot {j k : PairLabel}
    (hi : j.2.2.1 = k.2.2.1) (h : pairSlot j = pairSlot k) : j = k := by
  have hs (i : Fin 5) := congrFun h i
  have ht : j.1 = k.1 := Prod.ext (hs 0) (hs 1)
  have hq : j.2.1 = k.2.1 := hs 2
  have hp : j.2.2.2 = k.2.2.2 := Prod.ext (hs 3) (hs 4)
  exact Sigma.ext ht (heq_of_eq (Sigma.ext hq (heq_of_eq (Sigma.ext hi (heq_of_eq hp)))))

private theorem pairLabels_card_le {N m : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    (hm : 0 < m) (hmN : m ≤ N) (S : Finset PairLabel) (hS : S ⊆ pairLabels N E)
    (hd : ∀ j ∈ S, pairPrefix j ∣ m) : S.card ≤ pairMultiplicity :=
  prime_prefix_count_le hN hm hmN (by norm_num [a]) S pairPrefix
    (fun j => j.2.2.1) pairSlot pairPrefix_eq
    (by
      intro j k _ _ ht hs
      exact pairLabel_eq_of_tag_slot ht hs)
    (fun _ hj => pairLabel_prime_floor hN (hS hj)) hd

private def pairCount (N : ℕ) (j : PairLabel) : ℝ :=
  cleanCount N (pairBase j) (pairPrefix j) (seedCutoff (manuscriptPrimeLevel N j.1) (pairBase j) (227 / 50))

private theorem pair_bad_counts_le {N : ℕ} (hN : 4 ≤ N) (he : Even N) (E : ℕ × ℕ → Prop) :
    (∑ j ∈ (pairLabels N E).filter (fun j => ¬ (pairPrefix j).Coprime N), pairCount N j) ≤
      (pairMultiplicity : ℝ) * N.primeFactors.card := by
  let S := (pairLabels N E).filter (fun j => ¬ (pairPrefix j).Coprime N)
  let R := N.primeFactors.filter (fun r => r < N)
  have hN1 : 1 < N := by omega
  have hterm (j : PairLabel) (hj : j ∈ S) : pairCount N j ≤
      ∑ r ∈ R, if pairPrefix j ∣ N - r then (1 : ℝ) else 0 := by
    obtain ⟨l, hl, hld, hlN⟩ := Nat.Prime.not_coprime_iff_dvd.mp (Finset.mem_filter.mp hj).2
    rw [← Finset.sum_filter]
    change ((cleanCarrier N (pairBase j) (pairPrefix j)
      (seedCutoff (manuscriptPrimeLevel N j.1) (pairBase j) (227 / 50))).card : ℝ) ≤ _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_card (fun r hr => by
      obtain ⟨hrN, hprime, hrdiv, _⟩ := (mem_literalCarrier_iff hN he).mp (Finset.mem_filter.mp hr).1
      have hlr := Nat.dvd_sub hlN (hld.trans hrdiv)
      rw [show N - (N - r) = r by omega] at hlr
      have h := (Nat.dvd_prime hprime).mp hlr
      have hrl : l = r := h.resolve_left hl.ne_one
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hprime, hrl ▸ hlN, by omega⟩, hrN⟩, hrdiv⟩))
  calc
    _ ≤ ∑ j ∈ S, ∑ r ∈ R, if pairPrefix j ∣ N - r then (1 : ℝ) else 0 := Finset.sum_le_sum hterm
    _ = ∑ r ∈ R, ∑ j ∈ S, if pairPrefix j ∣ N - r then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _r ∈ R, (pairMultiplicity : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast pairLabels_card_le hN1 (Nat.sub_pos_of_lt (Finset.mem_filter.mp hr).2)
        (Nat.sub_le N r) _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun j hj => (Finset.mem_filter.mp hj).2)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)

private def pairR (N : ℕ) (j : PairLabel) : ℝ := manuscriptPrimeLevel N j.1 / (pairPrefix j : ℝ)

private def pairY (N : ℕ) (j : PairLabel) : ℝ := manuscriptWSeedPairUpperCutoff N j.1 j.2.1 j.2.2.2

/-- The native upper pair remainder on a chosen range of the full modulus. -/
def manuscriptNativePairAPPart (N d cap : ℕ) (y R : ℝ)
    (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  ∑ k ∈ actualSmallRosserSupport (d * N) cap y,
    if d.Coprime N ∧ keep (d * k) then
      actualSmallRosserPlus (d * N) cap y R k * primeAPError N (d * k) N else 0

theorem manuscriptNativePairAPPart_all (N d cap : ℕ) (y R : ℝ) :
    manuscriptNativePairAPPart N d cap y R (fun _ => True) =
      if d.Coprime N then nativeUpperRemainder N d cap y R else 0 := by
  simp only [manuscriptNativePairAPPart, nativeUpperRemainder, and_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem manuscriptNativePairAPPart_split (N d cap X : ℕ) (y R : ℝ) :
    manuscriptNativePairAPPart N d cap y R (fun _ => True) =
      manuscriptNativePairAPPart N d cap y R (fun m => m ≤ X) +
        manuscriptNativePairAPPart N d cap y R (fun m => X < m) := by
  simp only [manuscriptNativePairAPPart, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hc : d.Coprime N
  · by_cases hs : d * k ≤ X
    · simp [hs, not_lt_of_ge hs]
    · simp [hs, lt_of_not_ge hs]
  · simp [hc]

private def pairAPPart (N : ℕ) (j : PairLabel) (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  manuscriptNativePairAPPart N (pairPrefix j) (Nat.ceil (cutoff N)) (pairY N j) (pairR N j) keep

/-- The ordinary positive doubletons retain the original native upper
coefficient and complete modulus on their target-coprime long range. -/
def manuscriptWSeedPairLong (N : ℕ) (D : ℝ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i,
    pairAPPart N ⟨t, q, i, p⟩ (fun m => panModulusCutoff N D < m)

/-- A single classical BV payment for two kinds of native upper pair
occurrences, each marked by the primes in its physical prefix. -/
theorem exists_native_pair_short_paid {ι : Type*} {rank : ℕ}
    (labels : ℕ → (ℕ × ℕ → Prop) → Finset ι) (baseModulus : ι → ℕ)
    (tag : ι → Fin 2) (slot : ι → Fin rank → ℕ)
    (cap : ℕ → ι → ℕ) (cut level : ℕ → ι → ℝ)
    (hprod : ∀ j, (∏ i, slot j i) = baseModulus j)
    (hinjective : ∀ N E ⦃j k⦄, j ∈ labels N E → k ∈ labels N E →
      tag j = tag k → slot j = slot k → j = k)
    (hfloor : ∀ N E, 1 < N → ∀ j ∈ labels N E, ∀ i,
      (slot j i).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ slot j i)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      |∑ j ∈ labels N E, manuscriptNativePairAPPart N (baseModulus j) (cap N j) (cut N j) (level N j)
          (fun m => m ≤ panModulusCutoff N D)| ≤ delta * singularNormalization N := by
  obtain ⟨D, hD, C, hC, hBV⟩ := richert418 (3 : ℝ) (by norm_num)
  let multiplicity : ℕ := 2 * ⌊1 / (a / (227 / 50))⌋₊ ^ rank
  let M : ℝ := (multiplicity : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨D, hD, ?_⟩
  filter_upwards [hBV, hlogTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_logSaving_le_singularNormalization (M * C) (mul_nonneg hM.le hC.le) 3 le_rfl delta hdelta]
    with N hBVN hlog hpaid
  intro E
  let X := panModulusCutoff N D
  have hN1 : 1 < N := by have := hpaid.1; omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
  have hXN : X ≤ N := by
    apply Nat.floor_le_of_le
    exact (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.one_le_rpow hlog hD.le)).trans
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hNr (by norm_num : (1 / 2 : ℝ) ≤ 1))
  let support (n : ℕ) (j : ι) := actualSmallRosserSupport (baseModulus j * n) (cap n j) (cut n j)
  let coeff (n : ℕ) (j : ι) (k : ℕ) :=
    actualSmallRosserPlus (baseModulus j * n) (cap n j) (cut n j) (level n j) k
  have hprefix_pos {j : ι} (hj : j ∈ labels N E) : 0 < baseModulus j := by
    rw [← hprod j]
    exact Finset.prod_pos (fun i _ => (hfloor N E hN1 j hj i).1.pos)
  let modulus (u : Σ _ : ι, ℕ) := baseModulus u.1 * u.2
  let f (u : Σ _ : ι, ℕ) := (coeff N) u.1 u.2 * primeAPError N (modulus u) N
  let A := (labels N E).sigma ((support N))
  let S := A.filter (fun u => (baseModulus u.1).Coprime N ∧ modulus u ≤ X)
  let T := S.image modulus
  have hmod (m : ℕ) (hm : m ∈ T) : 0 < m ∧ m ≤ X ∧ m.Coprime N := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨huA, huN, huX⟩ := Finset.mem_filter.mp hu
    obtain ⟨huJ, huK⟩ := Finset.mem_sigma.mp huA
    have hpos := (actualSmallRosserSupport_squarefree _ _ _ huK).ne_zero
    have hcop := (actualSmallRosserSupport_coprime_target _ _ _ huK).of_dvd_right (dvd_mul_left N _)
    exact ⟨Nat.mul_pos (hprefix_pos huJ) (Nat.pos_of_ne_zero hpos), huX, huN.mul_left hcop⟩
  have hmass (m : ℕ) (hm : m ∈ T) :
      (∑ u ∈ S.filter (fun u => modulus u = m), |(coeff N) u.1 u.2|) ≤ M := by
    let F := S.filter (fun u => modulus u = m)
    have hlabel (u : Σ _ : ι, ℕ) (hu : u ∈ F) : u.1 ∈ labels N E :=
      (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
    have hfull (u : Σ _ : ι, ℕ) (hu : u ∈ F) : baseModulus u.1 * u.2 = m :=
      (Finset.mem_filter.mp hu).2
    have hinj : Set.InjOn (fun u : Σ _ : ι, ℕ => u.1) (F : Set (Σ _ : ι, ℕ)) := by
      intro u hu v hv h
      change u.1 = v.1 at h
      have hk : u.2 = v.2 := by
        apply Nat.eq_of_mul_eq_mul_left (hprefix_pos (hlabel u hu))
        rw [hfull u hu, h, hfull v hv]
      exact Sigma.ext h (heq_of_eq hk)
    have hF : F.card ≤ multiplicity := by
      rw [← Finset.card_image_of_injOn hinj]
      apply prime_prefix_count_le hN1 (hmod m hm).1 ((hmod m hm).2.1.trans hXN)
        (by norm_num [a]) _ baseModulus tag slot hprod
      · intro j k hj hk ht hs
        apply hinjective N E ?_ ?_ ht hs
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
          exact hlabel u hu
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
          exact hlabel u hu
      · intro j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        exact hfloor N E hN1 _ (hlabel u hu)
      · intro j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        rw [← hfull u hu]
        exact dvd_mul_right _ _
    calc
      _ ≤ ∑ _u ∈ F, (1 : ℝ) := Finset.sum_le_sum (fun u _ => actualSmallRosserPlus_abs_le_one _ _ _ _ _)
      _ = (F.card : ℝ) := by simp
      _ ≤ M := (show (F.card : ℝ) ≤ multiplicity by exact_mod_cast hF).trans
        (le_add_of_nonneg_right zero_le_one)
  have hmaps (u : Σ _ : ι, ℕ) (hu : u ∈ S) : modulus u ∈ T := Finset.mem_image_of_mem _ hu
  have hsum : (∑ u ∈ S, f u) = ∑ j ∈ labels N E, manuscriptNativePairAPPart N (baseModulus j) (cap N j) (cut N j) (level N j) (fun m => m ≤ X) := by
    simp only [S, A, f, modulus, Finset.sum_filter, Finset.sum_sigma, manuscriptNativePairAPPart, support, coeff]
  rw [← hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun u => |f u|)]
  calc
    _ ≤ ∑ m ∈ T, M * primeAPPrefixMaxError N m := by
      apply Finset.sum_le_sum
      intro m hm
      have hfactor : (∑ u ∈ S.filter (fun u => modulus u = m), |f u|) =
          (∑ u ∈ S.filter (fun u => modulus u = m), |(coeff N) u.1 u.2|) * |primeAPError N m N| := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun u hu => by simp only [f, abs_mul, (Finset.mem_filter.mp hu).2])
      rw [hfactor]
      exact mul_le_mul (hmass m hm) (abs_primeAPError_le_prefix N m hpaid.1 (hmod m hm).1 (hmod m hm).2.2.symm)
        (abs_nonneg _) hM.le
    _ ≤ M * ∑ m ∈ Finset.Icc 1 X, primeAPPrefixMaxError N m := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_Icc.mpr ⟨(hmod m hm).1, (hmod m hm).2.1⟩)
        (fun m _ _ => primeAPPrefixMaxError_nonneg N m)) hM.le
    _ ≤ M * (C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hBVN hpaid.1) hM.le
    _ = M * C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) := by rw [Real.rpow_ofNat]; ring
    _ ≤ _ := hpaid.2

theorem exists_manuscriptWSeed_native_pair_short_paid {ι : Type*}
    (labels : ℕ → (ℕ × ℕ → Prop) → Finset ι) (baseModulus : ι → ℕ)
    (tag : ι → Fin 2) (slot : ι → Fin 5 → ℕ)
    (cap : ℕ → ℕ) (cut level : ℕ → ι → ℝ)
    (hprod : ∀ j, (∏ i, slot j i) = baseModulus j)
    (hinjective : ∀ N E ⦃j k⦄, j ∈ labels N E → k ∈ labels N E →
      tag j = tag k → slot j = slot k → j = k)
    (hfloor : ∀ N E, 1 < N → ∀ j ∈ labels N E, ∀ i,
      (slot j i).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ slot j i)
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      |∑ j ∈ labels N E, manuscriptNativePairAPPart N (baseModulus j) (cap N) (cut N j) (level N j)
          (fun m => m ≤ panModulusCutoff N D)| ≤ delta * singularNormalization N :=
  exists_native_pair_short_paid labels baseModulus tag slot (fun N _ => cap N) cut level hprod
    hinjective hfloor delta hdelta

/-- The native ordinary mean at one target-coprime physical prefix. -/
def manuscriptWSeedOrdinaryPairThetaTerm (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (p : ℕ × ℕ) : ℝ :=
  let d := t.1 * t.2 * q * p.1 * p.2
  if d.Coprime N then Theta N (manuscriptPrimeLevel N t) {d} (fun _ => 1) else 0

private def pairCoprimeTheta (N : ℕ) (j : PairLabel) : ℝ :=
  manuscriptWSeedOrdinaryPairThetaTerm N j.1 j.2.1 j.2.2.2

/-- The ordinary pair mean over the same target-coprime prefixes that
occur in the long remainder. The other outputs are charged separately. -/
def manuscriptWSeedCoprimePairTheta (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i,
    pairCoprimeTheta N ⟨t, q, i, p⟩

/-- One classical payment and one centre payment cover all ordinary
pair counts. The only AP term on the right is the actual signed long sum. -/
theorem exists_manuscriptWSeedOrdinaryPairSubfamily_upper
    (S : ℕ → (ℕ × ℕ) → ℕ → Fin 2 → Finset (ℕ × ℕ))
    (hS : ∀ N t q i, S N t q i ⊆ manuscriptWSeedOrdinaryPairs N t q i)
    (epsilon delta : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ i : Fin 2, ∑ p ∈ S N t q i,
          let b := t.1 * t.2 * q
          cleanCount N b (b * p.1 * p.2) (seedCutoff (manuscriptPrimeLevel N t) b (227 / 50))) ≤
        (1 + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ∑ i : Fin 2, ∑ p ∈ S N t q i, manuscriptWSeedOrdinaryPairThetaTerm N t q p) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ∑ i : Fin 2, ∑ p ∈ S N t q i,
            let d := t.1 * t.2 * q * p.1 * p.2
            manuscriptNativePairAPPart N d (Nat.ceil (cutoff N))
              (manuscriptWSeedPairUpperCutoff N t q p)
              (manuscriptPrimeLevel N t / (d : ℝ)) (fun m => panModulusCutoff N D < m)) +
        delta * singularNormalization N := by
  let labels (N : ℕ) (E : ℕ × ℕ → Prop) : Finset PairLabel :=
    (manuscriptRows N E).sigma fun t => (manuscriptWSeedPrimes N t).sigma fun q =>
      (Finset.univ : Finset (Fin 2)).sigma fun i => S N t q i
  have hlabels (N : ℕ) (E : ℕ × ℕ → Prop) : labels N E ⊆ pairLabels N E := by
    intro j hj
    obtain ⟨ht, hj⟩ := Finset.mem_sigma.mp hj
    obtain ⟨hq, hj⟩ := Finset.mem_sigma.mp hj
    obtain ⟨hi, hp⟩ := Finset.mem_sigma.mp hj
    exact Finset.mem_sigma.mpr ⟨ht, Finset.mem_sigma.mpr
      ⟨hq, Finset.mem_sigma.mpr ⟨hi, hS _ _ _ _ hp⟩⟩⟩
  obtain ⟨D, hD, hshort⟩ :=
    exists_manuscriptWSeed_native_pair_short_paid labels pairPrefix (fun j => j.2.2.1)
      pairSlot (fun N => Nat.ceil (cutoff N)) pairY pairR pairPrefix_eq
      (fun _ _ _ _ _ _ => pairLabel_eq_of_tag_slot)
      (fun N E hN _ hj => pairLabel_prime_floor hN (hlabels N E hj)) (delta / 2) (half_pos hdelta)
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hshort, eventually_manuscriptWSeedOrdinaryPair_upper epsilon heps, eventually_ge_atTop (4 : ℕ),
    eventually_powerLog_le_singularNormalization ((pairMultiplicity : ℝ) / Real.log 2) 0 1 (by norm_num)
      (delta / 2) (half_pos hdelta)] with N hshortN hu hN hcentre
  intro he E
  let A := labels N E
  let th := pairCoprimeTheta N
  let short (j : PairLabel) := pairAPPart N j (fun m => m ≤ panModulusCutoff N D)
  let long (j : PairLabel) := pairAPPart N j (fun m => panModulusCutoff N D < m)
  have hpay : (∑ j ∈ A.filter (fun j => ¬ (pairPrefix j).Coprime N), pairCount N j) ≤
      delta / 2 * singularNormalization N := by
    have hc := (le_div_iff₀ hlog2).mpr (primeFactors_card_mul_log_two_le N (by omega))
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (hlabels N E)) (fun j _ _ => ?_)).trans
      ((pair_bad_counts_le hN he E).trans ((mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_))
    · unfold pairCount cleanCount
      positivity
    ·
      calc
        _ = (pairMultiplicity : ℝ) / Real.log 2 * Real.log N := by ring
        _ ≤ _ := by simpa only [Real.rpow_zero, mul_one, pow_one] using hcentre
  have hsplit (j : PairLabel) : pairAPPart N j (fun _ => True) = short j + long j :=
    manuscriptNativePairAPPart_split N (pairPrefix j) (Nat.ceil (cutoff N))
      (panModulusCutoff N D) (pairY N j) (pairR N j)
  have hth (j : PairLabel) : th j =
      (if (pairPrefix j).Coprime N then Theta N (manuscriptPrimeLevel N j.1) {pairPrefix j}
        (fun _ => 1) else 0) := rfl
  have hwhole (j : PairLabel) (hj : j ∈ A) : pairCount N j ≤
      (1 + epsilon) * th j + short j + long j +
        if ¬ (pairPrefix j).Coprime N then pairCount N j else 0 := by
    by_cases hc : (pairPrefix j).Coprime N
    · obtain ⟨ht, hq'⟩ := Finset.mem_sigma.mp hj
      obtain ⟨hq, hp'⟩ := Finset.mem_sigma.mp hq'
      have hp := (Finset.mem_sigma.mp hp').2
      have h := hu he E j.1 ht j.2.1 hq j.2.2.1 j.2.2.2 (hS _ _ _ _ hp)
      have hrem : nativeUpperRemainder N (pairPrefix j) (Nat.ceil (cutoff N)) (pairY N j) (pairR N j) =
          pairAPPart N j (fun _ => True) := by
        rw [pairAPPart, manuscriptNativePairAPPart_all, if_pos hc]
      change pairCount N j ≤ (1 + epsilon) * Theta N (manuscriptPrimeLevel N j.1) {pairPrefix j} (fun _ => 1) +
        nativeUpperRemainder N (pairPrefix j) (Nat.ceil (cutoff N)) (pairY N j) (pairR N j) at h
      rw [hrem, hsplit] at h
      rw [hth, if_pos hc, if_neg (fun h => h hc), add_zero]
      linarith only [h]
    · have hz (keep : ℕ → Prop) [DecidablePred keep] : pairAPPart N j keep = 0 := by
        unfold pairAPPart manuscriptNativePairAPPart
        exact Finset.sum_eq_zero (fun _ _ => if_neg (fun h => hc h.1))
      unfold short long
      rw [hth, if_neg hc, if_pos hc, hz, hz, mul_zero, add_zero, add_zero, zero_add]
  have hall := Finset.sum_le_sum hwhole
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at hall
  have hbound : (∑ j ∈ A, pairCount N j) ≤
      (1 + epsilon) * (∑ j ∈ A, th j) + (∑ j ∈ A, long j) + delta * singularNormalization N := by
    have hs := (abs_le.mp (hshortN E)).2
    change (∑ j ∈ A, short j) ≤ delta / 2 * singularNormalization N at hs
    linarith only [hall, hpay, hs]
  dsimp only
  simpa only [A, labels, Finset.sum_sigma, pairCount, pairBase, pairPrefix, th, long,
    pairCoprimeTheta, pairAPPart, pairY, pairR] using hbound

/-- Pay the centre and short terms on a subfamily of the ordinary pair
occurrences. The long sum uses only those same labels and coefficients. -/
theorem exists_manuscriptWSeedOrdinaryPairs_upper_with_long_remainder (epsilon delta : ℝ)
    (heps : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i,
          let b := t.1 * t.2 * q
          cleanCount N b (b * p.1 * p.2) (seedCutoff (manuscriptPrimeLevel N t) b (227 / 50))) ≤
        (1 + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          manuscriptWSeedCoprimePairTheta N t q) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedPairLong N D t q) +
        delta * singularNormalization N := by
  have h := exists_manuscriptWSeedOrdinaryPairSubfamily_upper manuscriptWSeedOrdinaryPairs
    (fun _ _ _ _ => subset_rfl) epsilon delta heps hdelta
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, ?_⟩
  filter_upwards [h] with N h
  intro he E
  simpa only [manuscriptWSeedCoprimePairTheta, manuscriptWSeedPairLong, pairCoprimeTheta,
    pairAPPart, pairBase, pairPrefix, pairY, pairR] using h he E

open P2EnhancedSingletonBaseIntegral (singletonBase) in
/-- The original sixth count with ordinary pair centre and short costs
paid. All three remaining ordinary AP sums keep their own signed weights. -/
theorem exists_manuscriptRows_lower_of_ordinary_seed_with_long_remainders
    (epsilon delta betaMax : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (227 / 50) ∧
    ∃ Dneg Dpos Dpair : ℝ, 0 < Dneg ∧ 0 < Dpos ∧ 0 < Dpair ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
      let base := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
        (∑ i, singletonBase (227 / 50) (args i))
      (∑ t ∈ manuscriptRows N E,
        (sourceSieveCount N (t.1 * t.2) (t.1 * t.2 * N) (manuscriptSeedParentCutoff N t) : ℝ)) -
      ((base + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ((1 + epsilon) * manuscriptWSeedCoprimePairTheta N t q + manuscriptWSeedPairLong N Dpair t q +
            manuscriptWSeedCornerAndSwitched N t q + manuscriptWSeedBaseLong N Dpos t q -
            manuscriptWSeedSingletonLong N beta Dneg t q))) / 5 -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  obtain ⟨beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, hDneg, hDpos, hseed⟩ :=
    exists_manuscriptRows_lower_of_ordinary_seed_means epsilon (delta / 2) betaMax heps (half_pos hdelta) hMax
  obtain ⟨Dpair, hDpair, hpair⟩ := exists_manuscriptWSeedOrdinaryPairs_upper_with_long_remainder
    epsilon (5 * delta / 2) heps (by positivity)
  refine ⟨beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, Dpair, hDneg, hDpos, hDpair, ?_⟩
  filter_upwards [hseed, hpair] with N hseedN hpairN
  intro he E
  have hsplit : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        manuscriptWSeedPositiveNonbase N t q) =
      (∑ j ∈ pairLabels N E, pairCount N j) +
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedCornerAndSwitched N t q) := by
    simp only [pairLabels, Finset.sum_sigma, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro q _
    have h0 := manuscriptWSeed_pair_terms_split N t q 0
    have h1 := manuscriptWSeed_pair_terms_split N t q 1
    have hsubset : manuscriptWSeedOrdinaryPairs N t q 1 = manuscriptWSeedPairPrimes N t q 1 := by
      unfold manuscriptWSeedOrdinaryPairs
      exact Finset.filter_true_of_mem (fun _ _ => Or.inl rfl)
    have hn : manuscriptWSeedPairPrimes N t q 1 \ manuscriptWSeedOrdinaryPairs N t q 1 = ∅ := by
      rw [hsubset, Finset.sdiff_self]
    simp only [hn, Finset.sum_empty, add_zero] at h1
    simp only [manuscriptWSeedPositiveNonbase, pairCount, pairBase, pairPrefix, manuscriptWSeedCornerAndSwitched]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at h0 h1 ⊢
    linarith only [h0, h1]
  have hs := hseedN he E
  have hp := hpairN he E
  dsimp only at hs hp ⊢
  simp only [hsplit, pairLabels, Finset.sum_sigma, pairCount, pairPrefix, pairBase] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs ⊢
  linarith only [hs, hp]

end

end ImbalancedChen.P5U6CausalLevelGeometry
