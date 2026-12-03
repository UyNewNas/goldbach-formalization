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
  have ⟨hb, _, _, hf, hz, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  have hpref (k : Fin 3) :
      let p := (![j.1.1, j.1.2, j.2.1] : Fin 3 → ℕ) k
      p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ p := by
    have hh := (manuscriptWSeed_prefix_prime_coprime hN ht hq k).1
    refine ⟨hh, hf _ (Nat.mem_primeFactors.mpr ⟨hh, ?_, hb.ne'⟩)⟩
    fin_cases k
    · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact dvd_mul_left _ _
  fin_cases i
  · exact hpref 0
  · exact hpref 1
  · exact hpref 2
  · exact ⟨hx'.1, hz.trans hx'.2.2.1⟩
  · exact ⟨hy'.1, (hz.trans hx'.2.2.1).trans (by exact_mod_cast hp'.2.1.le)⟩

private theorem pairPrefix_pos {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {j : PairLabel} (hj : j ∈ pairLabels N E) : 0 < pairPrefix j := by
  rw [← pairPrefix_eq]
  exact Finset.prod_pos fun i _ => (pairLabel_prime_floor hN hj i).1.pos

private def pairMultiplicity : ℕ := 2 * ⌊1 / (a / (227 / 50))⌋₊ ^ 5

private theorem pairLabels_card_le {N m : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    (hm : 0 < m) (hmN : m ≤ N) (S : Finset PairLabel) (hS : S ⊆ pairLabels N E)
    (hd : ∀ j ∈ S, pairPrefix j ∣ m) : S.card ≤ pairMultiplicity := by
  let P := m.primeFactors.filter (fun p : ℕ => (N : ℝ) ^ (a / (227 / 50)) ≤ p)
  have hmem (j : S) (i : Fin 5) : pairSlot j.val i ∈ P := by
    have h := pairLabel_prime_floor hN (hS j.property) i
    have hi : pairSlot j.val i ∣ pairPrefix j.val := by
      rw [← pairPrefix_eq]
      exact dvd_prod_of_mem (pairSlot j.val) (Finset.mem_univ i)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.1, hi.trans (hd _ j.property), hm.ne'⟩, h.2⟩
  let encode (j : S) : Fin 2 × (Fin 5 → P) := (j.val.2.2.1, fun i => ⟨pairSlot j.val i, hmem j i⟩)
  have hinj : Function.Injective encode := by
    intro j k h
    have hi := congrArg Prod.fst h
    have hs (i : Fin 5) := congrArg (fun w : Fin 2 × (Fin 5 → P) => (w.2 i).val) h
    have ht : j.val.1 = k.val.1 := Prod.ext (hs 0) (hs 1)
    have hq : j.val.2.1 = k.val.2.1 := hs 2
    have hp : j.val.2.2.2 = k.val.2.2.2 := Prod.ext (hs 3) (hs 4)
    apply Subtype.ext
    exact Sigma.ext ht (heq_of_eq (Sigma.ext hq (heq_of_eq (Sigma.ext hi (heq_of_eq hp)))))
  have hcard : S.card ≤ 2 * P.card ^ 5 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi_const, Fintype.card_coe] using
      Fintype.card_le_of_injective encode hinj
  exact hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (largePrimeDivisors_card_le hN hm hmN (by norm_num [a] : 0 < a / (227 / 50))) _))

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

private def pairSupport (N : ℕ) (j : PairLabel) : Finset ℕ :=
  actualSmallRosserSupport (pairPrefix j * N) (Nat.ceil (cutoff N)) (pairY N j)

private def pairCoefficient (N : ℕ) (j : PairLabel) (k : ℕ) : ℝ :=
  actualSmallRosserPlus (pairPrefix j * N) (Nat.ceil (cutoff N)) (pairY N j) (pairR N j) k

private def pairAPPart (N : ℕ) (j : PairLabel) (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  ∑ k ∈ pairSupport N j, if (pairPrefix j).Coprime N ∧ keep (pairPrefix j * k) then
    pairCoefficient N j k * primeAPError N (pairPrefix j * k) N else 0

/-- The ordinary positive doubletons retain the original native upper
coefficient and complete modulus on their target-coprime long range. -/
def manuscriptWSeedPairLong (N : ℕ) (D : ℝ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i,
    pairAPPart N ⟨t, q, i, p⟩ (fun m => panModulusCutoff N D < m)

private theorem eventually_pairShort_paid (delta : ℝ) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      |∑ j ∈ pairLabels N E, pairAPPart N j (fun m => m ≤ panModulusCutoff N D)| ≤
        delta * singularNormalization N := by
  obtain ⟨D, hD, C, hC, hBV⟩ := richert418 (3 : ℝ) (by norm_num)
  let M : ℝ := (pairMultiplicity : ℝ) + 1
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
  let modulus (u : Σ _ : PairLabel, ℕ) := pairPrefix u.1 * u.2
  let f (u : Σ _ : PairLabel, ℕ) := pairCoefficient N u.1 u.2 * primeAPError N (modulus u) N
  let A := (pairLabels N E).sigma (pairSupport N)
  let S := A.filter (fun u => (pairPrefix u.1).Coprime N ∧ modulus u ≤ X)
  let T := S.image modulus
  have hmod (m : ℕ) (hm : m ∈ T) : 0 < m ∧ m ≤ X ∧ m.Coprime N := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨huA, huN, huX⟩ := Finset.mem_filter.mp hu
    obtain ⟨huJ, huK⟩ := Finset.mem_sigma.mp huA
    have hpos := (actualSmallRosserSupport_squarefree _ _ _ huK).ne_zero
    have hcop := (actualSmallRosserSupport_coprime_target _ _ _ huK).of_dvd_right (dvd_mul_left N _)
    exact ⟨Nat.mul_pos (pairPrefix_pos hN1 huJ) (Nat.pos_of_ne_zero hpos), huX, huN.mul_left hcop⟩
  have hmass (m : ℕ) (hm : m ∈ T) :
      (∑ u ∈ S.filter (fun u => modulus u = m), |pairCoefficient N u.1 u.2|) ≤ M := by
    let F := S.filter (fun u => modulus u = m)
    have hlabel (u : Σ _ : PairLabel, ℕ) (hu : u ∈ F) : u.1 ∈ pairLabels N E :=
      (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
    have hfull (u : Σ _ : PairLabel, ℕ) (hu : u ∈ F) : pairPrefix u.1 * u.2 = m :=
      (Finset.mem_filter.mp hu).2
    have hinj : Set.InjOn (fun u : Σ _ : PairLabel, ℕ => u.1) (F : Set (Σ _ : PairLabel, ℕ)) := by
      intro u hu v hv h
      change u.1 = v.1 at h
      have hk : u.2 = v.2 := by
        apply Nat.eq_of_mul_eq_mul_left (pairPrefix_pos hN1 (hlabel u hu))
        rw [hfull u hu, h, hfull v hv]
      exact Sigma.ext h (heq_of_eq hk)
    have hF : F.card ≤ pairMultiplicity := by
      rw [← Finset.card_image_of_injOn hinj]
      apply pairLabels_card_le hN1 (hmod m hm).1 ((hmod m hm).2.1.trans hXN)
      · intro j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        exact hlabel u hu
      · intro j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        rw [← hfull u hu]
        exact dvd_mul_right _ _
    calc
      _ ≤ ∑ _u ∈ F, (1 : ℝ) := Finset.sum_le_sum (fun u _ => actualSmallRosserPlus_abs_le_one _ _ _ _ _)
      _ = (F.card : ℝ) := by simp
      _ ≤ M := (show (F.card : ℝ) ≤ pairMultiplicity by exact_mod_cast hF).trans
        (le_add_of_nonneg_right zero_le_one)
  have hmaps (u : Σ _ : PairLabel, ℕ) (hu : u ∈ S) : modulus u ∈ T := Finset.mem_image_of_mem _ hu
  have hsum : (∑ u ∈ S, f u) = ∑ j ∈ pairLabels N E, pairAPPart N j (fun m => m ≤ X) := by
    simp only [S, A, f, modulus, Finset.sum_filter, Finset.sum_sigma, pairAPPart]
  rw [← hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun u => |f u|)]
  calc
    _ ≤ ∑ m ∈ T, M * primeAPPrefixMaxError N m := by
      apply Finset.sum_le_sum
      intro m hm
      have hfactor : (∑ u ∈ S.filter (fun u => modulus u = m), |f u|) =
          (∑ u ∈ S.filter (fun u => modulus u = m), |pairCoefficient N u.1 u.2|) * |primeAPError N m N| := by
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

private def pairCoprimeTheta (N : ℕ) (j : PairLabel) : ℝ :=
  if (pairPrefix j).Coprime N then Theta N (manuscriptPrimeLevel N j.1) {pairPrefix j} (fun _ => 1) else 0

/-- The ordinary pair mean over the same target-coprime prefixes that
occur in the long remainder. The other outputs are charged separately. -/
def manuscriptWSeedCoprimePairTheta (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i,
    pairCoprimeTheta N ⟨t, q, i, p⟩

/-- One classical payment and one centre payment cover all ordinary
pair counts. The only AP term on the right is the actual signed long sum. -/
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
  obtain ⟨D, hD, hshort⟩ := eventually_pairShort_paid (delta / 2) (half_pos hdelta)
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hshort, eventually_manuscriptWSeedOrdinaryPair_upper epsilon heps, eventually_ge_atTop (4 : ℕ),
    eventually_powerLog_le_singularNormalization ((pairMultiplicity : ℝ) / Real.log 2) 0 1 (by norm_num)
      (delta / 2) (half_pos hdelta)] with N hshortN hu hN hcentre
  intro he E
  let A := pairLabels N E
  let th := pairCoprimeTheta N
  let short (j : PairLabel) := pairAPPart N j (fun m => m ≤ panModulusCutoff N D)
  let long (j : PairLabel) := pairAPPart N j (fun m => panModulusCutoff N D < m)
  have hpay : (∑ j ∈ A.filter (fun j => ¬ (pairPrefix j).Coprime N), pairCount N j) ≤
      delta / 2 * singularNormalization N := by
    have hc := (le_div_iff₀ hlog2).mpr (primeFactors_card_mul_log_two_le N (by omega))
    refine (pair_bad_counts_le hN he E).trans ((mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_)
    calc
      _ = (pairMultiplicity : ℝ) / Real.log 2 * Real.log N := by ring
      _ ≤ _ := by simpa only [Real.rpow_zero, mul_one, pow_one] using hcentre
  have hsplit (j : PairLabel) : pairAPPart N j (fun _ => True) = short j + long j := by
    simp only [short, long, pairAPPart, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hc : (pairPrefix j).Coprime N
    · by_cases hs : pairPrefix j * k ≤ panModulusCutoff N D
      · rw [if_pos ⟨hc, trivial⟩, if_pos ⟨hc, hs⟩, if_neg (fun h => (not_lt_of_ge hs) h.2), add_zero]
      · rw [if_pos ⟨hc, trivial⟩, if_neg (fun h => hs h.2), if_pos ⟨hc, lt_of_not_ge hs⟩, zero_add]
    · rw [if_neg (fun h => hc h.1), if_neg (fun h => hc h.1), if_neg (fun h => hc h.1), add_zero]
  have hwhole (j : PairLabel) (hj : j ∈ A) : pairCount N j ≤
      (1 + epsilon) * th j + short j + long j +
        if ¬ (pairPrefix j).Coprime N then pairCount N j else 0 := by
    by_cases hc : (pairPrefix j).Coprime N
    · obtain ⟨ht, hq'⟩ := Finset.mem_sigma.mp hj
      obtain ⟨hq, hp'⟩ := Finset.mem_sigma.mp hq'
      have hp := (Finset.mem_sigma.mp hp').2
      have h := hu he E j.1 ht j.2.1 hq j.2.2.1 j.2.2.2 hp
      have hrem : nativeUpperRemainder N (pairPrefix j) (Nat.ceil (cutoff N)) (pairY N j) (pairR N j) =
          pairAPPart N j (fun _ => True) := by
        unfold pairAPPart
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos ⟨hc, trivial⟩]
        rfl
      change pairCount N j ≤ (1 + epsilon) * Theta N (manuscriptPrimeLevel N j.1) {pairPrefix j} (fun _ => 1) +
        nativeUpperRemainder N (pairPrefix j) (Nat.ceil (cutoff N)) (pairY N j) (pairR N j) at h
      rw [hrem, hsplit] at h
      unfold th pairCoprimeTheta
      rw [if_pos hc, if_neg (fun h => h hc), add_zero]
      linarith only [h]
    · have hz (keep : ℕ → Prop) [DecidablePred keep] : pairAPPart N j keep = 0 := by
        unfold pairAPPart
        exact Finset.sum_eq_zero (fun _ _ => if_neg (fun h => hc h.1))
      unfold th short long pairCoprimeTheta
      rw [if_neg hc, if_pos hc, hz, hz, mul_zero, add_zero, add_zero, zero_add]
  have hall := Finset.sum_le_sum hwhole
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at hall
  have hbound : (∑ j ∈ A, pairCount N j) ≤
      (1 + epsilon) * (∑ j ∈ A, th j) + (∑ j ∈ A, long j) + delta * singularNormalization N := by
    linarith only [hall, hpay, (abs_le.mp (hshortN E)).2]
  simpa only [A, pairLabels, Finset.sum_sigma, pairCount, pairBase, pairPrefix, th, long,
    manuscriptWSeedCoprimePairTheta, manuscriptWSeedPairLong] using hbound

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
