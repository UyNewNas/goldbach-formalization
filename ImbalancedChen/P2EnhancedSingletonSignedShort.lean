import ImbalancedChen.P2EnhancedSingletonSignedAP
import MathlibNt.Wu2008DoubleSieve.ConvolutionBV

/-!
The classical short-modulus range for the same signed singleton error.
For fixed-rank marked prime tuples, each old slot and the inserted prime
are chosen from the large prime divisors of the physical modulus. Their
number is bounded independently of the target; the native tail is forced.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Filter Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P2EnhancedNegativeSingletonBase P2EnhancedSingletonBaseIntegral P2EnhancedTwentyOneManuscript
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open scoped Classical Topology

theorem largePrimeDivisors_card_le {N m : ℕ} {eta : ℝ}
    (hN : 1 < N) (hm : 0 < m) (hmN : m ≤ N) (heta : 0 < eta) :
    (m.primeFactors.filter (fun p : ℕ => (N : ℝ) ^ eta ≤ p)).card ≤ ⌊1 / eta⌋₊ := by
  let T := m.primeFactors.filter (fun p : ℕ => (N : ℝ) ^ eta ≤ p)
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN'
  have hdiv : (∏ p ∈ T, p) ∣ m :=
    (prod_dvd_prod_of_subset T m.primeFactors id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  have hpow : (N : ℝ) ^ (eta * (T.card : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_mul hN0.le, Real.rpow_natCast, Real.rpow_one, ← prod_const]
    calc
      _ ≤ ∏ p ∈ T, (p : ℝ) := prod_le_prod (fun _ _ => Real.rpow_nonneg hN0.le _)
        (fun _ hp => (mem_filter.mp hp).2)
      _ ≤ (N : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast (Nat.le_of_dvd hm hdiv).trans hmN
  apply (Nat.le_floor_iff (by positivity : 0 ≤ (1 : ℝ) / eta)).mpr
  apply (le_div_iff₀ heta).mpr
  simpa only [mul_comm] using (Real.rpow_le_rpow_left_iff hN').mp hpow

/-- Every labelled occurrence contributes at most its parent weight, and
there are at most `3 * H ^ rank * H` active labels at a given modulus. -/
private theorem marked_atom_fibre_abs_sum_le {ι : Type*} {rank N cap m : ℕ} {eta W Q s0 : ℝ}
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
    (slot : ι → Fin rank → ℕ) (hslots : Set.InjOn slot (E : Set ι))
    (hN : 1 < N) (hm : 0 < m) (hmN : m ≤ N) (heta : 0 < eta) (hW : 0 ≤ W)
    (hprod : ∀ j ∈ E, (∏ i, slot j i) = B j)
    (hprime : ∀ j ∈ E, ∀ i, (slot j i).Prime)
    (hold : ∀ j ∈ E, ∀ i, (N : ℝ) ^ eta ≤ slot j i)
    (hcut : ∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0)
    (hweight : ∀ j ∈ E, |weight j| ≤ W) :
    (∑ a ∈ (singletonAtoms N cap Q s0 t E B).filter (fun a => fullModulus B a = m),
      |signedWeight N cap Q s0 B weight a|) ≤
      W * (3 * ⌊1 / eta⌋₊ ^ rank * ⌊1 / eta⌋₊ : ℕ) := by
  let A := (singletonAtoms N cap Q s0 t E B).filter (fun a => fullModulus B a = m)
  let T := m.primeFactors.filter (fun p : ℕ => (N : ℝ) ^ eta ≤ p)
  have hlabel (a : A) : a.val.1 ∈ E := (mem_sigma.mp (mem_filter.mp a.property).1).1
  have hwindow (a : A) : a.val.2.2.1 ∈ primeWindow (B a.val.1 * N)
      (cutoff Q (B a.val.1) s0) (cutoff Q (B a.val.1) (t a.val.2.1)) := by
    have h := (mem_sigma.mp (mem_filter.mp a.property).1).2
    exact (mem_sigma.mp (mem_sigma.mp h).2).1
  have hfull (a : A) : (B a.val.1 * a.val.2.2.1) * a.val.2.2.2 = m :=
    (mem_filter.mp a.property).2
  have hB (a : A) : 0 < B a.val.1 := by
    rw [← hprod _ (hlabel a)]
    apply prod_pos
    intro i _
    exact (hprime _ (hlabel a) i).pos
  have holdT (a : A) (i : Fin rank) : slot a.val.1 i ∈ T := by
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime _ (hlabel a) i,
      ?_, hm.ne'⟩, hold a.val.1 (hlabel a) i⟩
    rw [← hfull a]
    have hdiv : slot a.val.1 i ∣ B a.val.1 := by
      rw [← hprod _ (hlabel a)]
      exact dvd_prod_of_mem (slot a.val.1) (mem_univ i)
    exact hdiv.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hnewT (a : A) : a.val.2.2.1 ∈ T := by
    obtain ⟨hp, _, hlo, _⟩ := mem_primeWindow.mp (hwindow a)
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, hm.ne'⟩, (hcut _ (hlabel a)).trans hlo⟩
    rw [← hfull a]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  let encode : A → Fin 3 × (Fin rank → T) × T := fun a =>
    ⟨a.val.2.1, fun i => ⟨slot a.val.1 i, holdT a i⟩, ⟨a.val.2.2.1, hnewT a⟩⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    have hj : a.val.1 = b.val.1 := by
      apply hslots (hlabel a) (hlabel b)
      funext i
      exact congrArg (fun v : Fin 3 × (Fin rank → T) × T => (v.2.1 i).val) hab
    have hi : a.val.2.1 = b.val.2.1 := congrArg Prod.fst hab
    have hp : a.val.2.2.1 = b.val.2.2.1 :=
      congrArg (fun v : Fin 3 × (Fin rank → T) × T => v.2.2.val) hab
    have hk : a.val.2.2.2 = b.val.2.2.2 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hB a) (mem_primeWindow.mp (hwindow a)).1.pos)
      rw [hfull a, hj, hp, hfull b]
    apply Subtype.ext
    exact Sigma.ext hj (heq_of_eq (Sigma.ext hi (heq_of_eq (Sigma.ext hp (heq_of_eq hk)))))
  have ht := largePrimeDivisors_card_le hN hm hmN heta
  have hA : A.card ≤ 3 * ⌊1 / eta⌋₊ ^ rank * ⌊1 / eta⌋₊ := by
    have hc := Fintype.card_le_of_injective encode hinj
    have hc' : A.card ≤ 3 * T.card ^ rank * T.card := by
      simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi_const,
        Fintype.card_coe, Nat.mul_assoc] using hc
    exact hc'.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ht rank)) ht)
  change (∑ a ∈ A, |signedWeight N cap Q s0 B weight a|) ≤ _
  calc
    _ ≤ ∑ _a ∈ A, W := by
      apply sum_le_sum
      intro a ha
      rw [signedWeight, abs_mul]
      have hw := hweight a.1 (hlabel ⟨a, ha⟩)
      have hRosser : |atomRosser N (B a.1) cap a.2.2.1 Q (cutoff Q (B a.1) s0) a.2.2.2| ≤ 1 :=
        actualSmallRosserMinus_abs_le_one _ _ _ _ _
      simpa only [mul_one] using mul_le_mul hw hRosser (abs_nonneg _) hW
    _ = W * A.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hA) hW

/-- Every labelled occurrence contributes at most its parent weight, and
there are at most `3 * H ^ rank * H` active labels at a given modulus. -/
theorem groupedCoeff_abs_le_marked {ι : Type*} {rank N cap m : ℕ} {eta W Q s0 : ℝ}
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
    (slot : ι → Fin rank → ℕ) (hslots : Set.InjOn slot (E : Set ι))
    (hN : 1 < N) (hm : 0 < m) (hmN : m ≤ N) (heta : 0 < eta) (hW : 0 ≤ W)
    (hprod : ∀ j ∈ E, (∏ i, slot j i) = B j)
    (hprime : ∀ j ∈ E, ∀ i, (slot j i).Prime)
    (hold : ∀ j ∈ E, ∀ i, (N : ℝ) ^ eta ≤ slot j i)
    (hcut : ∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0)
    (hweight : ∀ j ∈ E, |weight j| ≤ W) :
    |groupedCoeff N cap Q s0 t E B weight m| ≤
      W * (3 * ⌊1 / eta⌋₊ ^ rank * ⌊1 / eta⌋₊ : ℕ) := by
  unfold groupedCoeff
  exact (abs_sum_le_sum_abs _ _).trans
    (marked_atom_fibre_abs_sum_le t E B weight slot hslots hN hm hmN heta hW hprod hprime hold hcut hweight)

/-- The classical estimate holds for the absolute contributions of the
original marked atoms. In particular, a cut depending on the old marks,
the window and the exact rough divisor can be applied after the cutoff
and threshold have been chosen. -/
theorem short_marked_singleton_atom_abs_sum_log_saving {ι : Type*} {rank : ℕ} {eta W U : ℝ}
    (heta : 0 < eta) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
        (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (slot : ι → Fin rank → ℕ),
        Q ≤ (N : ℝ) → Set.InjOn slot (E : Set ι) →
        (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) →
        (∀ j ∈ E, ∀ i, (N : ℝ) ^ eta ≤ slot j i) →
        (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0) →
        (∀ j ∈ E, |weight j| ≤ W) →
        (∑ a ∈ (singletonAtoms N cap Q s0 t E B).filter
              (fun a => fullModulus B a ≤ panModulusCutoff N D),
            |signedWeight N cap Q s0 B weight a * primeAPError N (fullModulus B a) N|) ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U := by
  obtain ⟨D, hD, K, hK, hBV⟩ := richert418 U hU
  let M := W * (3 * ⌊1 / eta⌋₊ ^ rank * ⌊1 / eta⌋₊ : ℕ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨D, hD, M * K, mul_pos hM hK, ?_⟩
  filter_upwards [hBV, eventually_ge_atTop (2 : ℕ)] with N hBVN hN
  intro cap Q s0 t E B weight slot hQN hslots hprod hprime hcop hold hcut hweight
  let A := singletonAtoms N cap Q s0 t E B
  let S := A.filter fun a => fullModulus B a ≤ panModulusCutoff N D
  let T := (A.image (fullModulus B)).filter fun m => m ≤ panModulusCutoff N D
  have hB : ∀ j ∈ E, 0 < B j := by
    intro j hj
    rw [← hprod j hj]
    exact prod_pos (fun i _ => (hprime j hj i).pos)
  have hmod (m : ℕ) (hm : m ∈ T) : 0 < m ∧ m ≤ N ∧ m.Coprime N := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_filter.mp hm).1
    obtain ⟨hpos, hlt, hc⟩ := activeAtom_modulus ha hB hcop
    exact ⟨hpos, by exact_mod_cast hlt.le.trans hQN, hc⟩
  have hsubset : T ⊆ Icc 1 (panModulusCutoff N D) := fun m hm =>
    mem_Icc.mpr ⟨(hmod m hm).1, (mem_filter.mp hm).2⟩
  have hmaps (a : SingletonAtom ι) (ha : a ∈ S) : fullModulus B a ∈ T :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  let f := fun a : SingletonAtom ι =>
    |signedWeight N cap Q s0 B weight a * primeAPError N (fullModulus B a) N|
  change (∑ a ∈ S, f a) ≤ _
  rw [← sum_fiberwise_of_maps_to hmaps f]
  calc
    _ ≤ ∑ m ∈ T, M * primeAPPrefixMaxError N m := by
      apply sum_le_sum
      intro m hm
      have ⟨hpos, hle, hc⟩ := hmod m hm
      have hfibre : S.filter (fun a => fullModulus B a = m) =
          A.filter (fun a => fullModulus B a = m) := by
        ext a
        simp only [S, mem_filter, and_assoc]
        exact ⟨fun h => ⟨h.1, h.2.2⟩,
          fun h => ⟨h.1, h.2 ▸ (mem_filter.mp hm).2, h.2⟩⟩
      rw [hfibre]
      calc
        _ = (∑ a ∈ A.filter (fun a => fullModulus B a = m),
            |signedWeight N cap Q s0 B weight a|) * |primeAPError N m N| := by
          rw [sum_mul]
          exact sum_congr rfl (fun a ha => by simp only [f, abs_mul, (mem_filter.mp ha).2])
        _ ≤ _ := by
          have hmass := marked_atom_fibre_abs_sum_le (cap := cap) t E B weight slot hslots
            (by omega : 1 < N) hpos hle heta hW hprod hprime hold hcut hweight
          exact mul_le_mul (hmass.trans (le_add_of_nonneg_right zero_le_one))
            (abs_primeAPError_le_prefix N m hN hpos hc.symm) (abs_nonneg _) hM.le
    _ ≤ M * ∑ m ∈ Icc 1 (panModulusCutoff N D), primeAPPrefixMaxError N m := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsubset
        (fun m _ _ => primeAPPrefixMaxError_nonneg N m)) hM.le
    _ ≤ M * (K * (N : ℝ) / Real.log (N : ℝ) ^ U) :=
      mul_le_mul_of_nonneg_left (hBVN hN) hM.le
    _ = _ := by ring

/-- Grouping the actual short atoms by physical modulus costs at most
 their original absolute mass, at the same arbitrary cutoff. -/
theorem grouped_short_abs_le_atom_abs_sum {ι : Type*} (N cap X : ℕ) (Q s0 : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) :
    |∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter (fun m => m ≤ X),
      groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N| ≤
      ∑ a ∈ (singletonAtoms N cap Q s0 t E B).filter (fun a => fullModulus B a ≤ X),
        |signedWeight N cap Q s0 B weight a * primeAPError N (fullModulus B a) N| := by
  let A := singletonAtoms N cap Q s0 t E B
  let S := A.filter fun a => fullModulus B a ≤ X
  let T := (A.image (fullModulus B)).filter fun m => m ≤ X
  let f := fun a : SingletonAtom ι =>
    signedWeight N cap Q s0 B weight a * primeAPError N (fullModulus B a) N
  have hmaps (a : SingletonAtom ι) (ha : a ∈ S) : fullModulus B a ∈ T :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  have hfibre (m : ℕ) (hm : m ∈ T) :
      S.filter (fun a => fullModulus B a = m) = A.filter (fun a => fullModulus B a = m) := by
    ext a
    simp only [S, mem_filter, and_assoc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2 ▸ (mem_filter.mp hm).2, h.2⟩⟩
  have heq (m : ℕ) (hm : m ∈ T) :
      groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N =
        ∑ a ∈ S.filter (fun a => fullModulus B a = m), f a := by
    rw [hfibre m hm, groupedCoeff, sum_mul]
    exact sum_congr rfl (fun a ha => by simp only [f, (mem_filter.mp ha).2])
  change |∑ m ∈ T, groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N| ≤ _
  rw [sum_congr rfl heq, sum_fiberwise_of_maps_to hmaps f]
  exact abs_sum_le_sum_abs _ _

/-- Log saving in the classical range for the actual grouped native error.
The threshold and constants precede all finite marked subfamilies, their
windows and the real original level. The Richert remainder uses the same
literal Li centre as the earlier native lower sieve. -/
theorem short_marked_singleton_log_saving {ι : Type*} {rank : ℕ} {eta W U : ℝ}
    (heta : 0 < eta) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
        (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (slot : ι → Fin rank → ℕ),
        Q ≤ (N : ℝ) → Set.InjOn slot (E : Set ι) →
        (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) →
        (∀ j ∈ E, ∀ i, (N : ℝ) ^ eta ≤ slot j i) →
        (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0) →
        (∀ j ∈ E, |weight j| ≤ W) →
        |∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter
              (fun m => m ≤ panModulusCutoff N D),
            groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U := by
  obtain ⟨D, hD, C, hC, hBV⟩ :=
    short_marked_singleton_atom_abs_sum_log_saving (ι := ι) (rank := rank) heta hW hU
  refine ⟨D, hD, C, hC, ?_⟩
  filter_upwards [hBV] with N hN
  intro cap Q s0 t E B weight slot hQN hslots hprod hprime hcop hold hcut hweight
  exact (grouped_short_abs_le_atom_abs_sum N cap (panModulusCutoff N D) Q s0 t E B weight).trans
    (hN cap Q s0 t E B weight slot hQN hslots hprod hprime hcop hold hcut hweight)

/-- The three actual negative singleton lower main terms with the
classical range paid and only the complementary signed sum retained. -/
theorem three_negative_singletons_with_long_remainder {ι : Type*} {rank : ℕ}
    {eta epsilon W U : ℝ} (heta : 0 < eta) (heps : 0 < epsilon) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧
      ∀ N cap : ℕ, T ≤ N → Even N →
        ∀ (Q s0 : ℝ) (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
          (slot : ι → Fin rank → ℕ),
        Q ≤ (N : ℝ) → s0 ≤ 5 →
        (∀ i, 2 ≤ t i ∧ t i ≤ s0 ∧ 2 ≤ s0 * (1 - 1 / t i)) →
        (∀ j ∈ E, 0 < B j ∧ 0 ≤ weight j ∧ 1 < Q / (B j : ℝ)) →
        (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) s0 ∧ cutoff Q (B j) s0 ≤ cap) →
        (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
        Set.InjOn slot (E : Set ι) → (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) → (∀ j ∈ E, weight j ≤ W) →
        ((∑ i : Fin 3, singletonBase s0 (t i)) - epsilon) *
          (4 * logarithmicIntegral N * ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
            ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) +
          (∑ m ∈ ((singletonAtoms N cap Q s0 t E B).image (fullModulus B)).filter
              (fun m => panModulusCutoff N D < m),
            groupedCoeff N cap Q s0 t E B weight m * primeAPError N m N) -
          C * (N : ℝ) / Real.log (N : ℝ) ^ U ≤
        ∑ j ∈ E, weight j * ∑ i : Fin 3,
          manuscriptSingle N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)) := by
  obtain ⟨D, hD, C, hC, hBV⟩ := short_marked_singleton_log_saving (ι := ι) (rank := rank) heta hW hU
  obtain ⟨T₁, hT₁, hcount⟩ := three_negative_singletons_with_signed_remainder (ι := ι) heta heps
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hBV
  refine ⟨D, hD, C, hC, max T₁ T₂, hT₁.trans (le_max_left _ _), ?_⟩
  intro N cap hN he Q s0 t E B weight slot hQN hs05 ht hB hcut hold hslots hprod hp hcop hweight
  have hslotCut (j : ι) (hj : j ∈ E) (i : Fin rank) : (N : ℝ) ^ eta ≤ slot j i := by
    apply hold j hj
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp j hj i, ?_, (hB j hj).1.ne'⟩
    rw [← hprod j hj]
    exact dvd_prod_of_mem (slot j) (mem_univ i)
  have hshort := (abs_le.mp (hT₂ N ((le_max_right _ _).trans hN) cap Q s0 t E B weight slot
    hQN hslots hprod hp hcop hslotCut (fun j hj => (hcut j hj).1) (fun j hj => by
      rw [abs_of_nonneg (hB j hj).2.1]
      exact hweight j hj))).1
  have hmain := hcount N cap ((le_max_left _ _).trans hN) he Q s0 t E B weight hQN hs05 ht hB hcut hold
  rw [grouped_sum_split N cap Q s0 t E B weight (panModulusCutoff N D : ℝ)] at hmain
  simp only [Nat.cast_le, Nat.cast_lt] at hmain
  linarith only [hshort, hmain]

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
