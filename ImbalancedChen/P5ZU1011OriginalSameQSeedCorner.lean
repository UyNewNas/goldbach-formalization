import ImbalancedChen.P5ZU1011OriginalSameQSeedPairs
import ImbalancedChen.P5U6ManuscriptSwitchedPositive
import ImbalancedChen.P5U6ManuscriptCornerMass
import ImbalancedChen.ChenQuotientCentreBudget

/-! The Γ5 corner labels on an actual four-prefix cell. -/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section

open Finset Filter U11Integral Wu2008DoubleSieve LiLiuPrereqBuchstab
open scoped Classical BigOperators Topology
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta)
open P2SeedOmegaLiteralFibre (omegaCap)
open P2SeedOmegaGlobalEnvelope (omegaCap_positive)
open P2SeedOmegaLiteralFunctional (badMassLog)
open P5OriginalCoefficientArithmetic (K0)
open P5U6CausalLevelGeometry (a prime_prefix_count_le manuscript_marked_word_rank_product_sum
  eventually_marked_switch_auxiliary_costs manuscript_compactUpper_active_scope
  seed_pair_wall_iff exists_cornerHarmonic_upper manuscriptWSeedCornerIntegral_eq_badMassLog
  eventually_corner_roughCount_le eventually_corner_parent_scale_le_theta)

/-- The exact unsifted quotient after the six marked primes, with strict product
cutoff at N and with the cofactor one retained. -/
def seedCornerCofactors (N : ℕ) (Q : ℝ) (b : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  let m := b * p.1 * p.2
  (roughNumbers ((N : ℝ) / (m : ℝ)) (cutoff Q b (227 / 50))).filter (fun r => m * r < N)

private def cornerPrefixes (N : ℕ) (Q : ℝ) (S : Finset Four) : Finset PairLabel :=
  S.sigma fun t => ({0} : Finset (Fin 2)).sigma fun _ => seedCornerPairPrimes N Q (fullPrefix t)

private def cornerLabels (N : ℕ) (Q : ℝ) (S : Finset Four) : Finset (Σ _ : PairLabel, ℕ) :=
  (cornerPrefixes N Q S).sigma fun u => seedCornerCofactors N Q (fullPrefix u.1) u.2.2

private def cornerWord (u : Σ _ : PairLabel, ℕ) : List ℕ :=
  List.ofFn (pairSlot u.1) ++ u.2.primeFactorsList

private theorem cornerPrefix_data {N : ℕ} {Q : ℝ} {S : Finset Four} {u : PairLabel}
    (hu : u ∈ cornerPrefixes N Q S) :
    u.1 ∈ S ∧ u.2.1 = 0 ∧ u.2.2 ∈ seedCornerPairPrimes N Q (fullPrefix u.1) := by
  obtain ⟨ht, hu⟩ := Finset.mem_sigma.mp hu
  obtain ⟨hi, hp⟩ := Finset.mem_sigma.mp hu
  exact ⟨ht, Finset.mem_singleton.mp hi, hp⟩

private theorem cornerPrefix_prime_floor {N : ℕ} {Q : ℝ} {S : Finset Four}
    {E : ℕ × ℕ → Prop} (hN : 1 < N) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t)
    {u : PairLabel} (hu : u ∈ cornerPrefixes N Q S) (i : Fin 6) :
    (pairSlot u i).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (pairSlot u i : ℝ) := by
  obtain ⟨ht, _, hp⟩ := cornerPrefix_data hu
  exact pairSlot_prime_floor hN (hS ht) (hU _ ht) (Finset.mem_filter.mp hp).1 i

private theorem cornerWord_prod (u : Σ _ : PairLabel, ℕ) (hpos : 0 < u.2) :
    (cornerWord u).prod = pairModulus u.1 * u.2 := by
  rw [cornerWord, List.prod_append, List.prod_ofFn, pairModulus_eq_prod, Nat.prod_primeFactorsList hpos.ne']

private theorem cornerLabel_admitted {N : ℕ} {Q : ℝ} {S : Finset Four}
    {E : ℕ × ℕ → Prop} (hN : 1 < N) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t)
    {u : Σ _ : PairLabel, ℕ} (hu : u ∈ cornerLabels N Q S) :
    (cornerWord u).prod < N ∧
      (∀ p ∈ cornerWord u, p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (p : ℝ)) ∧
      (cornerWord u).length < 55 := by
  obtain ⟨hp, hr⟩ := Finset.mem_sigma.mp hu
  obtain ⟨hr', hlt⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr0, _, hrough⟩ := mem_roughNumbers.mp hr'
  have hprod : (cornerWord u).prod < N := (cornerWord_prod u hr0).symm ▸ hlt
  have hfloor : ∀ p ∈ cornerWord u, p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (p : ℝ) := by
    intro p hp'
    rcases List.mem_append.mp hp' with hm | hm
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact cornerPrefix_prime_floor hN hS hU hp i
    · have hprime := Nat.prime_of_mem_primeFactorsList hm
      exact ⟨hprime, (pairCutoff_floor hN (hU _ (cornerPrefix_data hp).1)).trans
        (hrough _ hprime (Nat.dvd_of_mem_primeFactorsList hm))⟩
  have hlen := P2MarkedSourceRankCore.list_length_le_floor_inv (by exact_mod_cast hN)
    (by norm_num [a] : 0 < a / (227 / 50)) (cornerWord u) (fun p hp => (hfloor p hp).2)
    (by exact_mod_cast hprod.le)
  have hcap : ⌊(a / (227 / 50))⁻¹⌋₊ < 55 := (Nat.floor_lt (by norm_num [a])).mpr (by norm_num [a])
  exact ⟨hprod, hfloor, hlen.trans_lt hcap⟩

private theorem cornerWord_injOn (N : ℕ) (Q : ℝ) (S : Finset Four) :
    Set.InjOn cornerWord (cornerLabels N Q S : Set (Σ _ : PairLabel, ℕ)) := by
  intro u hu v hv heq
  obtain ⟨hu, hru⟩ := Finset.mem_sigma.mp hu
  obtain ⟨hv, hrv⟩ := Finset.mem_sigma.mp hv
  have hslot : pairSlot u.1 = pairSlot v.1 := List.ofFn_injective (by
    have h := congrArg (List.take 6) heq
    have hx (j : Σ _ : PairLabel, ℕ) : (cornerWord j).take 6 = List.ofFn (pairSlot j.1) :=
      List.take_left' List.length_ofFn
    rwa [hx, hx] at h)
  have hfirst : u.1 = v.1 := pairLabel_eq_of_tag_slot
    ((cornerPrefix_data hu).2.1.trans (cornerPrefix_data hv).2.1.symm) hslot
  have hr : u.2 = v.2 := by
    have h := congrArg (fun w : List ℕ => (w.drop 6).prod) heq
    have hu0 := (mem_roughNumbers.mp (Finset.mem_filter.mp hru).1).1
    have hv0 := (mem_roughNumbers.mp (Finset.mem_filter.mp hrv).1).1
    have hx (j : Σ _ : PairLabel, ℕ) : (cornerWord j).drop 6 = j.2.primeFactorsList :=
      List.drop_left' List.length_ofFn
    simpa only [hx, Nat.prod_primeFactorsList hu0.ne', Nat.prod_primeFactorsList hv0.ne'] using h
  exact Sigma.ext hfirst (heq_of_eq hr)

/-- Rank weights of the actual six-position corner labels and their cofactors. -/
def seedCornerRankWeight (N : ℕ) (Q : ℝ) (S : Finset Four) (k : ℕ) (u : Fin k → Fin (N + 1)) : ℝ :=
  if ∃ j ∈ cornerLabels N Q S, cornerWord j = List.ofFn (fun i => (u i).val) then 1 else 0

theorem seedCornerRankWeight_support {N : ℕ} {Q : ℝ} {S : Finset Four}
    {E : ℕ × ℕ → Prop} (hN : 1 < N) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t)
    {k : ℕ} {u : Fin k → Fin (N + 1)} (hu : seedCornerRankWeight N Q S k u ≠ 0) :
    seedCornerRankWeight N Q S k u = 1 ∧ Part3.labelledProduct u < N ∧
      (∀ i, (u i).val.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ ((u i).val : ℝ)) ∧ k < 55 := by
  unfold seedCornerRankWeight at hu ⊢
  split_ifs with h
  · obtain ⟨j, hj, hword⟩ := h
    obtain ⟨hp, hs, hk⟩ := cornerLabel_admitted hN hS hU hj
    rw [hword, List.prod_ofFn] at hp
    rw [hword, List.length_ofFn] at hk
    exact ⟨rfl, hp, fun i => hs _ (hword.symm ▸ List.mem_ofFn.mpr ⟨i, rfl⟩), hk⟩
  · exact (hu (if_neg h)).elim

/-- Reindexing preserves every test of the actual full product. -/
theorem seedCorner_rank_product_sum {N : ℕ} {Q : ℝ} {S : Finset Four}
    {E : ℕ × ℕ → Prop} (hN : 1 < N) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range 55, ∑ u ∈ Part3.labelledPrimeTuples k N,
      seedCornerRankWeight N Q S k u * F (Part3.labelledProduct u)) =
      ∑ t ∈ S, ∑ p ∈ seedCornerPairPrimes N Q (fullPrefix t), ∑ r ∈ seedCornerCofactors N Q (fullPrefix t) p,
        F (fullPrefix t * p.1 * p.2 * r) := by
  have hrank (k : ℕ) :
      (∑ u ∈ Part3.labelledPrimeTuples k N, seedCornerRankWeight N Q S k u * F (Part3.labelledProduct u)) =
        ∑ j ∈ (cornerLabels N Q S).filter (fun j => (cornerWord j).length = k), F (cornerWord j).prod :=
    manuscript_marked_word_rank_product_sum _ cornerWord F
      (fun _ hj => (cornerLabel_admitted hN hS hU hj).1)
      (fun _ hj p hp => ((cornerLabel_admitted hN hS hU hj).2.1 p hp).1)
      (cornerWord_injOn N Q S)
  simp only [hrank]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ hj => Finset.mem_range.mpr (cornerLabel_admitted hN hS hU hj).2.2)]
  simp only [cornerLabels, cornerPrefixes, Finset.sum_sigma, Finset.sum_singleton]
  exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r hr =>
    congrArg F (cornerWord_prod _ (mem_roughNumbers.mp (Finset.mem_filter.mp hr).1).1))))

private theorem cornerGood_le_complements {N b : ℕ} {Q : ℝ} {p : ℕ × ℕ}
    (hN : 4 ≤ N) (he : Even N) (hm : 0 < b * p.1 * p.2)
    (hb : ∀ s : ℕ, s.Prime → s ∣ b → cutoff Q b (227 / 50) ≤ s) :
    let m := b * p.1 * p.2
    let z := cutoff Q b (227 / 50)
    let A := (sourceSieveCarrier N m (b * N) z).filter (fun P => P.Coprime N)
    A.card ≤ ((seedCornerCofactors N Q b p).filter (fun r => (N - m * r).Prime)).card := by
  intro m z A
  let f (P : ℕ) := (N - P) / m
  have hnprime := chen_not_prime_of_even_four_le he hN
  have hdata {P : ℕ} (hP : P ∈ A) :
      P < N ∧ P.Prime ∧ m ∣ N - P ∧ Sifted (b * N) (N - P) z ∧ P.Coprime N := by
    obtain ⟨hP, hPN⟩ := Finset.mem_filter.mp hP
    obtain ⟨hR, hp, hd, hs⟩ := Finset.mem_filter.mp hP
    have hlen := Finset.mem_range.mp hR
    have hne : P ≠ N := fun hh => hnprime (hh ▸ hp)
    exact ⟨by omega, hp, hd, hs, hPN⟩
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro P hP P' hP' h
    obtain ⟨hlt, _, hd, _⟩ := hdata hP
    obtain ⟨hlt', _, hd', _⟩ := hdata hP'
    have hh := congrArg (m * ·) h
    change m * ((N - P) / m) = m * ((N - P') / m) at hh
    rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd'] at hh
    omega
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro r hr
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hlt, hp, hd, hs, hPN⟩ := hdata hP
  have hmul : m * f P = N - P := Nat.mul_div_cancel' hd
  have hf : 0 < f P := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hmul; omega)
  have hprod : m * f P < N := hmul.symm ▸ Nat.sub_lt (by omega) hp.pos
  have hrX : (f P : ℝ) ≤ N / (m : ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr
    rw [mul_comm, ← Nat.cast_mul]
    exact_mod_cast hprod.le
  have hrough : Rough z (f P) := by
    apply rough_iff_no_small_prime.mpr
    intro s hsp hsz hsd
    have hnP : s ∣ N - P := hsd.trans (Nat.div_dvd_of_dvd hd)
    have hsb : s.Coprime b := hsp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hsz) (hb s hsp h))
    have hsN : s.Coprime N := hsp.coprime_iff_not_dvd.mpr (fun h =>
      (Nat.Prime.coprime_iff_not_dvd hp).mp hPN (by
        have hsP : s ∣ P := by
          have hh := Nat.dvd_sub h hnP
          rwa [show N - (N - P) = P by omega] at hh
        simpa only [(Nat.prime_dvd_prime_iff_eq hsp hp).mp hsP] using h))
    exact hs s hsp (hsb.mul_right hsN) hsz hnP
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_roughNumbers.mpr ⟨hf, hrX, hrough⟩,
    hprod⟩, ?_⟩
  rwa [hmul, show N - (N - P) = P by omega]

private def cornerMultiplicity : ℕ := 2 * ⌊1 / (a / (227 / 50))⌋₊ ^ 6

/-- The actual corner count is bounded by its prime-product sum and the
fixed multiplicity charge for prime outputs dividing the target. -/
theorem gammaFiveCorner_le_product_add_centre {N : ℕ} {Q : ℝ} {S : Finset Four}
    {E : ℕ × ℕ → Prop} (hN : 4 ≤ N) (he : Even N) (hS : S ⊆ P5U1011JointOverlap.jointSelector N E)
    (hU : ∀ t ∈ S, (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix t)
    (hwall : ∀ t ∈ S, cutoff Q (fullPrefix t) (227 / 50) ≤ (t.1.1 : ℝ)) :
    gammaFiveCorner N Q (S.image fullPrefix) ≤
      (∑ k ∈ Finset.range 55, ∑ u ∈ Part3.labelledPrimeTuples k N,
        seedCornerRankWeight N Q S k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0)) +
        (cornerMultiplicity : ℝ) * N.primeFactors.card := by
  have hN1 : 1 < N := by omega
  have hnprime := chen_not_prime_of_even_four_le he hN
  have hinj := prefix_injOn_joint.mono hS
  let J := cornerPrefixes N Q S
  let C (u : PairLabel) := sourceSieveCarrier N (pairModulus u) (fullPrefix u.1 * N)
    (cutoff Q (fullPrefix u.1) (227 / 50))
  let good (u : PairLabel) : ℝ :=
    ((seedCornerCofactors N Q (fullPrefix u.1) u.2.2).filter
      (fun r => (N - pairModulus u * r).Prime)).card
  let bad (u : PairLabel) : ℝ :=
    ∑ P ∈ N.primeFactors, if pairModulus u ∣ N - P then (1 : ℝ) else 0
  have hlocal (u : PairLabel) (hu : u ∈ J) : ((C u).card : ℝ) ≤ good u + bad u := by
    have ht := (cornerPrefix_data hu).1
    have hm : 0 < pairModulus u := by
      rw [← pairModulus_eq_prod]
      exact Finset.prod_pos (fun i _ => (cornerPrefix_prime_floor hN1 hS hU hu i).1.pos)
    have hb (q : ℕ) (hq : q.Prime) (hd : q ∣ fullPrefix u.1) :
        cutoff Q (fullPrefix u.1) (227 / 50) ≤ q := by
      obtain ⟨i, _, hi⟩ := (hq.prime.dvd_finsetProd_iff (slots u.1)).mp hd
      have hmin : u.1.1.1 ≤ slots u.1 i := (slots_strictAnti (hS ht)).antitone (Fin.le_last i)
      rw [(Nat.prime_dvd_prime_iff_eq hq (slots_prime (hS ht) i)).mp hi]
      exact (hwall u.1 ht).trans (by exact_mod_cast hmin)
    have hg := cornerGood_le_complements (p := u.2.2) hN he hm hb
    have hbnd : ((C u).filter (fun P => ¬ P.Coprime N)).card ≤
        (N.primeFactors.filter (fun P => pairModulus u ∣ N - P)).card := by
      apply Finset.card_le_card
      intro P hP
      obtain ⟨hP, hnot⟩ := Finset.mem_filter.mp hP
      obtain ⟨_, hp, hd, _⟩ := Finset.mem_filter.mp hP
      have hpN : P ∣ N := by by_contra hno; exact hnot (hp.coprime_iff_not_dvd.mpr hno)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩, hd⟩
    have hsplit := (C u).card_filter_add_card_filter_not (fun P => P.Coprime N)
    have h : (C u).card ≤
        ((seedCornerCofactors N Q (fullPrefix u.1) u.2.2).filter
          (fun r => (N - pairModulus u * r).Prime)).card +
            (N.primeFactors.filter (fun P => pairModulus u ∣ N - P)).card := by
      rw [← hsplit]
      exact Nat.add_le_add hg hbnd
    have hh := (Nat.cast_le (α := ℝ)).mpr h
    simpa only [Nat.cast_add, good, bad, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using hh
  have hbad : (∑ u ∈ J, bad u) ≤ (cornerMultiplicity : ℝ) * N.primeFactors.card := by
    unfold bad
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _P ∈ N.primeFactors, (cornerMultiplicity : ℝ) := by
        apply Finset.sum_le_sum
        intro P hp
        have hp' := Nat.mem_primeFactors.mp hp
        have hlt : P < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp'.2.1) (fun hh => hnprime (hh ▸ hp'.1))
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (prime_prefix_count_le hN1 (Nat.sub_pos_of_lt hlt) (Nat.sub_le N P)
          (by norm_num [a] : 0 < a / (227 / 50)) (J.filter (fun u => pairModulus u ∣ N - P))
          pairModulus (fun u => u.2.1) pairSlot pairModulus_eq_prod
          (by intro u v _ _ ht hs; exact pairLabel_eq_of_tag_slot ht hs)
          (fun _ hu i => cornerPrefix_prime_floor hN1 hS hU (Finset.mem_filter.mp hu).1 i)
          (fun _ hu => (Finset.mem_filter.mp hu).2))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hC : gammaFiveCorner N Q (S.image fullPrefix) = ∑ u ∈ J, ((C u).card : ℝ) := by
    simp only [gammaFiveCorner, J, cornerPrefixes, Finset.sum_image hinj, Finset.sum_sigma, Finset.sum_singleton]
    rfl
  have hG : (∑ u ∈ J, good u) = ∑ t ∈ S, ∑ p ∈ seedCornerPairPrimes N Q (fullPrefix t),
      ∑ r ∈ seedCornerCofactors N Q (fullPrefix t) p,
        if (N - fullPrefix t * p.1 * p.2 * r).Prime then (1 : ℝ) else 0 := by
    simp only [J, cornerPrefixes, good, pairModulus, Finset.sum_sigma, Finset.sum_singleton,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hC, seedCorner_rank_product_sum hN1 hS hU (fun m => if (N - m).Prime then (1 : ℝ) else 0), ← hG]
  exact (Finset.sum_le_sum hlocal).trans (by rw [Finset.sum_add_distrib]; exact add_le_add_right hbad _)

/-- The unsifted mass of the actual corner product labels. -/
def gammaFiveCornerMass (N : ℕ) (Q : ℝ) (S : Finset Four) : ℝ :=
  ∑ t ∈ S, ∑ p ∈ seedCornerPairPrimes N Q (fullPrefix t),
    ((seedCornerCofactors N Q (fullPrefix t) p).card : ℝ)

/-- The signed PP sum of the same corner labels and actual upper coefficients. -/
def gammaFiveCornerSignedAP (N : ℕ) (Q : ℝ) (S : Finset Four) (M : Finset ℕ) (rho : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range 55, Part3.primeProductSignedError k N N M rho (seedCornerRankWeight N Q S k)

/-- The independent centre and short-output charges are paid in the prescribed
budget. The remaining product distribution uses the actual upper policy. -/
theorem eventually_cell_gammaFiveCorner_le_compact_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision) (hreserve : precision ≤ 2 * e)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let M := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      gammaFiveCorner N Q (S.image fullPrefix) ≤
        gammaFiveCornerMass N Q S * physicalDensitySum (M N) (rho N) +
          gammaFiveCornerSignedAP N Q S (M N) (rho N) + epsilon * singularNormalization N := by
  intro B p level policy M rho hshort
  let Q (N : ℕ) := (N : ℝ) ^ level
  let S (N : ℕ) := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
  let W (N k : ℕ) := seedCornerRankWeight N (Q N) (S N) k
  have hS (N : ℕ) : S N ⊆ P5U1011JointOverlap.jointSelector N E :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hprofile := (cell_level_bounds heta j hordinary).1
  have hdata (N : ℕ) (hN : 1 < N) (t : Four) (ht : t ∈ S N) :=
    cell_row_bounds hN E heta j ht hprofile hshort
  have hU (N : ℕ) (hN : 1 < N) (t : Four) (ht : t ∈ S N) := (hdata N hN t ht).1
  have hW (N k : ℕ) (u : Fin k → Fin (N + 1)) : 0 ≤ W N k u ∧ W N k u ≤ 1 := by
    unfold W seedCornerRankWeight
    split_ifs <;> norm_num
  let d := epsilon / 110
  have hd : 0 < d := by positivity
  have haux := (eventually_all_finset (Finset.range 55)).mpr (fun k _ =>
    eventually_marked_switch_auxiliary_costs k (fun N => W N k) (a / (227 / 50)) d
      (by norm_num [a]) hd (fun N => hW N k)
      (fun N hN u hu => by
        have hs := seedCornerRankWeight_support hN (hS N) (hU N hN) hu
        exact ⟨hs.2.1, hs.2.2.1⟩))
  have hcentre := eventually_powerLog_le_singularNormalization
    ((cornerMultiplicity : ℝ) / Real.log 2) 0 1 (by norm_num) (epsilon / 2) (half_pos hepsilon)
  filter_upwards [haux, hcentre, eventually_ge_atTop (4 : ℕ)] with N hauxN hcentreN hN
  intro hEven
  dsimp only
  have hN1 : 1 < N := by omega
  let T (k : ℕ) := Part3.labelledPrimeTuples k N
  let A := p5z_activeModuli (M N) (rho N)
  let z := ⌈(N : ℝ) ^ thirdPrefixRho⌉₊
  obtain ⟨hA, hrho, hmajor⟩ := manuscript_compactUpper_active_scope
    (h := h) (m := m) he hp hreserve hN
  let cop (k : ℕ) := p5z_labelledCoprimeCorrection (T k) Part3.labelledProduct (W N k) A (rho N)
  let small (k : ℕ) := p5z_labelledSmallPrimeMass (T k) Part3.labelledProduct (W N k) N z
  have hpay : (∑ k ∈ Finset.range 55, (cop k + small k)) ≤ (epsilon / 2) * singularNormalization N := by
    calc
      _ ≤ ∑ _k ∈ Finset.range 55, d * singularNormalization N :=
        Finset.sum_le_sum (fun k hk => (add_le_add (le_abs_self _) le_rfl).trans
          (hauxN k hk A (rho N) hA hrho))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_ofNat, d]; ring
  have hcenter' : (cornerMultiplicity : ℝ) * N.primeFactors.card ≤ (epsilon / 2) * singularNormalization N := by
    have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have h := (le_div_iff₀ hl).mpr (primeFactors_card_mul_log_two_le N (by omega))
    calc
      _ ≤ (cornerMultiplicity : ℝ) * (Real.log (N : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((cornerMultiplicity : ℝ) / Real.log 2) * Real.log (N : ℝ) := by ring
      _ ≤ _ := by simpa only [Real.rpow_zero, mul_one, pow_one] using hcentreN
  have hbound (k : ℕ) :
      p5z_labelledPrimeMass (T k) Part3.labelledProduct (W N k) N ≤
        p5z_labelledMass (T k) (W N k) * physicalDensitySum (M N) (rho N) +
          cop k + Part3.primeProductSignedError k N N (M N) (rho N) (W N k) + small k := by
    have hh := p5z_labelledPrimeMass_le_distance_main_add_errors (T k) Part3.labelledProduct
      (W N k) N z A (rho N) (fun w _ => (hW N k w).1) hmajor
    rw [p5z_active_physicalDensitySum, p5z_labelledDistributionError_eq_primeProductSignedError,
      p5z_active_primeProductSignedError] at hh
    exact hh
  have hcount (k : ℕ) : p5z_labelledPrimeMass (T k) Part3.labelledProduct (W N k) N =
      ∑ u ∈ T k, W N k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0) := by
    unfold p5z_labelledPrimeMass
    apply Finset.sum_congr rfl
    intro w _
    by_cases hprime : (N - Part3.labelledProduct w).Prime
    · simp [hprime, Nat.sub_pos_iff_lt.mp hprime.pos]
    · simp [hprime]
  have hmass : (∑ k ∈ Finset.range 55, p5z_labelledMass (T k) (W N k)) =
      gammaFiveCornerMass N (Q N) (S N) := by
    have hm := seedCorner_rank_product_sum hN1 (hS N) (hU N hN1) (fun _ => 1)
    simpa only [mul_one, p5z_labelledMass, T, W, gammaFiveCornerMass,
      Finset.sum_const, nsmul_eq_mul] using hm
  have hwall (t : Four) (ht : t ∈ S N) : cutoff (Q N) (fullPrefix t) (227 / 50) ≤ (t.1.1 : ℝ) := by
    have hb := hdata N hN1 t ht
    have hbase : 1 ≤ Q N / (fullPrefix t : ℝ) :=
      (Real.one_lt_rpow (by exact_mod_cast hN1) (by norm_num)).le.trans hb.1
    have hh : cutoff (Q N) (fullPrefix t) (227 / 50) ≤ cutoff (Q N) (fullPrefix t) (11 / 5) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
    exact hh.trans (hb.2.2.trans hb.2.1)
  have hc := gammaFiveCorner_le_product_add_centre hN hEven (hS N) (hU N hN1) hwall
  change _ ≤ (∑ k ∈ Finset.range 55, ∑ w ∈ T k,
    W N k w * (if (N - Part3.labelledProduct w).Prime then (1 : ℝ) else 0)) + _ at hc
  simp_rw [← hcount] at hc
  have hab := Finset.sum_le_sum (s := Finset.range 55) (fun k _ => hbound k)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hmass] at hab
  rw [Finset.sum_add_distrib] at hpay
  unfold gammaFiveCornerSignedAP
  linarith only [hc, hab, hpay, hcenter']

private theorem cornerPrime_data {N b : ℕ} {Q : ℝ} {p : ℕ × ℕ} (hU : 1 < Q / (b : ℝ))
    (hp : p ∈ seedCornerPairPrimes N Q b) :
    p.1.Prime ∧ p.2.Prime ∧
      let u := Real.log (p.1 : ℝ) / Real.log (Q / b)
      let v := Real.log (p.2 : ℝ) / Real.log (Q / b)
      50 / 227 ≤ u ∧ u < v ∧ v < 10 / 29 ∧ 1 ≤ v + 2 * u := by
  let U := Q / (b : ℝ)
  have hU0 := zero_lt_one.trans hU
  have hlog := Real.log_pos hU
  obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
  obtain ⟨hwin, hord⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hwin
  obtain ⟨hp₁, _, hlo, _⟩ := mem_primeWindow.mp h₁
  obtain ⟨hp₂, _, _, hhi⟩ := mem_primeWindow.mp h₂
  change U ^ (1 / (227 / 50 : ℝ)) ≤ (p.1 : ℝ) at hlo
  change (p.2 : ℝ) < U ^ (1 / (29 / 10 : ℝ)) at hhi
  have hlo' := Real.log_le_log (Real.rpow_pos_of_pos hU0 _) hlo
  have hhi' := Real.log_lt_log (Nat.cast_pos.mpr hp₂.pos) hhi
  rw [Real.log_rpow hU0] at hlo' hhi'
  refine ⟨hp₁, hp₂, (le_div_iff₀ hlog).mpr ?_, ?_, (div_lt_iff₀ hlog).mpr ?_, ?_⟩
  · simpa only [show (1 / (227 / 50 : ℝ)) = 50 / 227 by norm_num] using hlo'
  · exact div_lt_div_of_pos_right (Real.log_lt_log (Nat.cast_pos.mpr hp₁.pos) (by exact_mod_cast hord)) hlog
  · simpa only [show (1 / (29 / 10 : ℝ)) = 10 / 29 by norm_num] using hhi'
  · exact le_of_not_gt (fun h => (not_lt_of_ge hw) ((seed_pair_wall_iff hp₁.pos hp₂.pos hU).mpr h))

private theorem cornerRough_argument {N b : ℕ} {level : ℝ}
    (hN : 1 < N) (hb : 0 < b) (hlevel : level < 153 / 256)
    {p : ℕ × ℕ} :
    let Q := (N : ℝ) ^ level
    let U := Q / (b : ℝ)
    let z := cutoff Q b (227 / 50)
    let m := b * p.1 * p.2
    let x := (N : ℝ) / (m : ℝ)
    1 < U → p ∈ seedCornerPairPrimes N Q b → 0 < x ∧ x ≤ N ∧ 2 ≤ Real.log x / Real.log z := by
  intro Q U z m x hU hp
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans hNr
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hN0 level
  have hU0 := zero_lt_one.trans hU
  have hlog := Real.log_pos hU
  have hQN : Q ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hUN : U ≤ N := (div_le_self hQ0.le (by exact_mod_cast hb : (1 : ℝ) ≤ b)).trans hQN
  have hlogUN := Real.log_le_log hU0 hUN
  obtain ⟨hp₁, hp₂, _, hord, hhi, _⟩ := cornerPrime_data hU hp
  have hp1 := (div_lt_iff₀ hlog).mp (hord.trans hhi)
  have hp2 := (div_lt_iff₀ hlog).mp hhi
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hb hp₁.pos) hp₂.pos
  have hx0 : 0 < x := div_pos hN0 (Nat.cast_pos.mpr hm)
  have hxN : x ≤ N := div_le_self hN0.le (by exact_mod_cast hm)
  have hlogx : Real.log x = (1 - level) * Real.log (N : ℝ) + Real.log U -
      Real.log (p.1 : ℝ) - Real.log (p.2 : ℝ) := by
    have hx : x = ((N : ℝ) / Q) * U / (p.1 : ℝ) / (p.2 : ℝ) := by
      change (N : ℝ) / (m : ℝ) = ((N : ℝ) / Q) * (Q / (b : ℝ)) / (p.1 : ℝ) / (p.2 : ℝ)
      simp only [m, Nat.cast_mul]
      field_simp [hQ0.ne', (Nat.cast_pos.mpr hb : (0 : ℝ) < b).ne',
        (Nat.cast_pos.mpr hp₁.pos : (0 : ℝ) < p.1).ne', (Nat.cast_pos.mpr hp₂.pos : (0 : ℝ) < p.2).ne']
    have h1 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp₁.pos
    have h2 : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp₂.pos
    have hbase := mul_pos (div_pos hN0 hQ0) hU0
    rw [hx, Real.log_div (div_pos hbase h1).ne' h2.ne', Real.log_div hbase.ne' h1.ne',
      Real.log_mul (div_pos hN0 hQ0).ne' hU0.ne', Real.log_div hN0.ne' hQ0.ne']
    change _ - Real.log ((N : ℝ) ^ level) + _ - _ - _ = _
    rw [Real.log_rpow hN0]
    ring
  have hzlog : Real.log z = (50 / 227 : ℝ) * Real.log U := by
    change Real.log (U ^ (1 / (227 / 50 : ℝ))) = _
    rw [Real.log_rpow hU0]
    norm_num
  have hmargin := mul_le_mul_of_nonneg_right
    (show (103 / 256 : ℝ) ≤ 1 - level by linarith only [hlevel]) (Real.log_pos hNr).le
  refine ⟨hx0, hxN, (le_div_iff₀ (by rw [hzlog]; positivity)).mpr ?_⟩
  rw [hzlog, hlogx]
  linarith only [hp1, hp2, hmargin, hlogUN, hlog]

/-- The actual unsifted corner mass has the original Buchstab and D5- integral
coefficient in the parent Theta normalization. -/
theorem eventually_cell_gammaFiveCornerMass_le_theta {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop,
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      (wuSingularSeries N / Real.log N) * gammaFiveCornerMass N Q S ≤
        (omegaCap * (227 / 50) / 4 * badMassLog + epsilon) * Theta N Q (S.image fullPrefix) (fun _ => 1) := by
  intro B p level hshort
  let f (r : ℝ) := (omegaCap + r) * (badMassLog + r) * (1 + r) * (227 / 50) / 4
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  obtain ⟨R, hR, hnear⟩ := Metric.continuousAt_iff.mp hf epsilon hepsilon
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hbudget : f r ≤ omegaCap * (227 / 50) / 4 * badMassLog + epsilon := by
    have h := hnear (x := r) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact half_lt_self hR)
    have hval : f 0 = omegaCap * (227 / 50) / 4 * badMassLog := by unfold f; ring
    rw [Real.dist_eq, hval] at h
    linarith only [(abs_lt.mp h).2]
  obtain ⟨T, hT, harm⟩ := exists_cornerHarmonic_upper r hr
  rw [manuscriptWSeedCornerIntegral_eq_badMassLog] at harm
  have hI : 0 ≤ badMassLog + r := by simpa only [Finset.sum_empty] using harm T le_rfl ∅ (by simp)
  have hUa : Tendsto (fun N : ℕ => (N : ℝ) ^ (417 / 5000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  filter_upwards [eventually_ge_atTop (4 : ℕ), hUa.eventually (eventually_ge_atTop T),
    eventually_corner_roughCount_le r hr, eventually_corner_parent_scale_le_theta r hr]
    with N hN hNa hrough hscale
  intro Q S
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hS : S ⊆ P5U1011JointOverlap.jointSelector N E :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hinj := prefix_injOn_joint.mono hS
  let norm := wuSingularSeries N / Real.log N
  have hnorm : 0 ≤ norm :=
    div_nonneg (wuSingularSeries_pos _ (by omega)).le (Real.log_pos hNr).le
  have hsum : Theta N Q (S.image fullPrefix) (fun _ => 1) =
      ∑ t ∈ S, Theta N Q {fullPrefix t} (fun _ => 1) := by
    simp only [Theta, Finset.sum_singleton, one_mul, Finset.mul_sum, Finset.sum_image hinj]
  rw [hsum, Finset.mul_sum]
  unfold gammaFiveCornerMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  let b := fullPrefix t
  let U := Q / (b : ℝ)
  let z := cutoff Q b (227 / 50)
  let theta := Theta N Q {b} (fun _ => 1)
  let P := seedCornerPairPrimes N Q b
  have hb : 0 < b := Finset.prod_pos (fun i _ => (slots_prime (hS ht) i).pos)
  have hUfloor := (cell_row_bounds hN1 E heta j ht hprofile hshort).1
  have hTU : T ≤ U := hNa.trans hUfloor
  have hU : 1 < U := hT.trans_le hTU
  have hzfloor := pairCutoff_floor hN1 hUfloor
  have hlogz : Real.log z = Real.log U / (227 / 50) := by
    change Real.log (U ^ (1 / (227 / 50 : ℝ))) = _
    rw [Real.log_rpow (zero_lt_one.trans hU)]
    ring
  have hSpos : 0 ≤ ((N : ℝ) / b / Real.log z) := by
    rw [hlogz]
    exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Real.log_pos hU).le (by norm_num))
  have hw : 0 ≤ omegaCap + r := add_nonneg omegaCap_positive.le hr.le
  have hm : (∑ p ∈ P, ((seedCornerCofactors N Q b p).card : ℝ)) ≤
      (omegaCap + r) * ((N : ℝ) / b / Real.log z) * (badMassLog + r) := by
    calc
      _ ≤ ∑ p ∈ P, (omegaCap + r) * ((N : ℝ) / b / Real.log z) * (1 / ((p.1 : ℝ) * p.2)) := by
        apply Finset.sum_le_sum
        intro p hp
        let x := (N : ℝ) / ((b * p.1 * p.2 : ℕ) : ℝ)
        obtain ⟨hx, hxN, hu⟩ := cornerRough_argument (p := p) hN1 hb hlevel hU hp
        have hc : ((seedCornerCofactors N Q b p).card : ℝ) ≤ roughCount x z := by
          exact_mod_cast Finset.card_filter_le _ _
        refine (hc.trans (hrough x z hzfloor hx hxN hu)).trans_eq ?_
        simp only [x, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, one_mul]
        ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (harm U hTU P (fun _ hp => cornerPrime_data hU hp))
          (mul_nonneg hw hSpos)
  have htheta : 0 ≤ theta := by
    have hli : 0 ≤ AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral N :=
      (by positivity : (0 : ℝ) ≤ N / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN)
    have hBN : 0 < b * N := Nat.mul_pos hb (by omega)
    simp only [theta, Theta, Finset.sum_singleton, one_mul]
    exact mul_nonneg (by positivity) (div_nonneg (wuSingularSeries_pos _ hBN).le
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hU).le))
  calc
    norm * (∑ p ∈ P, ((seedCornerCofactors N Q b p).card : ℝ)) ≤
        norm * ((omegaCap + r) * ((N : ℝ) / b / Real.log z) * (badMassLog + r)) :=
      mul_le_mul_of_nonneg_left hm hnorm
    _ = ((omegaCap + r) * (badMassLog + r) * (227 / 50)) *
          (norm * ((N : ℝ) / b / Real.log U)) := by
      rw [hlogz]
      ring
    _ ≤ f r * theta := by
      convert mul_le_mul_of_nonneg_left (hscale b Q hb hU)
        (mul_nonneg (mul_nonneg hw hI) (by norm_num : (0 : ℝ) ≤ 227 / 50)) using 1 <;>
        first | rfl | unfold f; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget htheta

/-- The short-seed count including the whole Γ5 corner. The A-line density is
for the very coefficient appearing in the surviving corner PP sum. -/
theorem exists_cell_short_seed_with_gammaFiveCorner {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision) (hreserve : precision ≤ 2 * e)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve' : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let M := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    (∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum (M N) (rho N) ≤ K0 * (singularSeries N / Real.log N)) →
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ level + beta < 153 / 256 ∧
      beta ^ 2 ≤ (417 / 5000 : ℝ) / (227 / 50) ∧
      ∃ X₁ X₂ X₃ : ℝ, 0 < X₁ ∧ 0 < X₂ ∧ 0 < X₃ ∧ ∀ᶠ N : ℕ in atTop, Even N →
        let Q := (N : ℝ) ^ level
        let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
        let D := S.image fullPrefix
        5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
          (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
            (∑ i : Fin 3, P2EnhancedSingletonBaseIntegral.singletonBase (227 / 50) (singletonArgs i)) +
            epsilon + (1 + epsilon) * ((∑ i : Fin 2, P5U6CausalLevelGeometry.manuscriptWSeedOrdinaryPairIntegral i) +
              epsilon) + K0 * omegaCap * (227 / 50) / 4 * badMassLog + epsilon) *
              Theta N Q D (fun _ => 1) + gammaSevenTwentyOne N Q D +
            (gammaOneLongAP N Q D X₁ - gammaTwoFourLongAP N Q D beta X₂ + gammaFiveSixLongAP N Q D X₃ +
              gammaFiveCornerSignedAP N Q S (M N) (rho N)) + reserve * singularNormalization N := by
  intro B p level policy M rho hshort hA
  obtain ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, X₃, hX₁, hX₂, hX₃, hseed⟩ :=
    exists_cell_short_seed_with_ordinary_pairs E heta j hordinary epsilon (reserve / 2)
      hepsilon (half_pos hreserve') hshort
  have hcount := eventually_cell_gammaFiveCorner_le_compact_upper E heta j hordinary
    (h := h) (m := m) he hp hreserve (reserve / 2) (half_pos hreserve') hshort
  have hK : 0 < K0 := by norm_num [K0]
  have hmass := eventually_cell_gammaFiveCornerMass_le_theta E heta j hordinary (epsilon / K0)
    (div_pos hepsilon hK) hshort
  refine ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, X₃, hX₁, hX₂, hX₃, ?_⟩
  filter_upwards [hseed, hcount, hmass, hA, eventually_ge_atTop 4] with N hs hc hm hA hN
  intro hEven Q S D
  have hpos : 0 ≤ gammaFiveCornerMass N Q S :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  rw [wuSingularSeries_eq_liu N (by omega), ← currentChen_singularSeries_eq_liuSingularSeries] at hm
  have hmul : gammaFiveCornerMass N Q S * physicalDensitySum (M N) (rho N) ≤
      (K0 * omegaCap * (227 / 50) / 4 * badMassLog + epsilon) * Theta N Q D (fun _ => 1) := by
    calc
      _ ≤ gammaFiveCornerMass N Q S * (K0 * (singularSeries N / Real.log N)) :=
        mul_le_mul_of_nonneg_left (hA hEven) hpos
      _ = K0 * ((singularSeries N / Real.log N) * gammaFiveCornerMass N Q S) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm hK.le).trans_eq (by
      field_simp [hK.ne']
      ring)
  have hs' := hs hEven
  have hc' := hc hEven
  dsimp only at hs' hc' hmul ⊢
  linarith only [hs', hc', hmul]

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
