import ImbalancedChen.P2EnhancedSingletonCommonBetaWindows
import ImbalancedChen.P2EnhancedSingletonSignedShort

/-!
The classical short-modulus bound for the common-beta coefficients in the
original three singleton windows. The lower estimate retains the exact
signed sum over the complementary long moduli.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Filter Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P2EnhancedNegativeSingletonBase P2EnhancedSingletonBaseIntegral
open P2EnhancedTwentyOneManuscript (manuscriptSingle)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open scoped Classical Topology

/-- The actual common-beta coefficient has bounded absolute fibre mass
at every classical short modulus; the classical AP estimate therefore
pays the exact short part for the original three windows with a cutoff chosen at each marked prime. -/
theorem common_beta_short_marked_singleton_log_saving_on_windows {ι : Type*} {rank : ℕ}
    {eta beta W U : ℝ} (heta : 0 < eta) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (Q : ι → ℝ) (windows : ι → Fin 3 → Finset ℕ)
        (z : ι → Fin 3 → ℕ → ℝ)
        (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (slot : ι → Fin rank → ℕ),
        let X := panModulusCutoff N D
        let w := (N : ℝ) ^ (beta ^ 2)
        let L := (N : ℝ) ^ beta
        let R := fun j p => Q j / ((B j * p : ℕ) : ℝ)
        let S0 := fun j i p => actualLowerSmallRoughModuli (singletonRetainEven (R j p))
          ((B j * p) * N) cap w (z j i p)
        let rho := fun j i p => actualLowerSmallRoughRho (singletonRetainEven (R j p))
          ((B j * p) * N) cap w (z j i p) L
        Set.InjOn slot (E : Set ι) →
        (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) →
        (∀ j ∈ E, ∀ i, (N : ℝ) ^ eta ≤ slot j i) →
        (∀ j ∈ E, ∀ i : Fin 3, ∀ p ∈ windows j i, p.Prime ∧ p.Coprime (B j * N) ∧ (N : ℝ) ^ eta ≤ p) →
        (∀ j ∈ E, |weight j| ≤ W) →
        |∑ j ∈ E, weight j * ∑ i : Fin 3,
          ∑ p ∈ windows j i,
            ∑ e ∈ S0 j i p, if (B j * p) * e ≤ X then
              rho j i p e * primeAPError N ((B j * p) * e) N else 0| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U := by
  obtain ⟨D, hD, K, hK, hBV⟩ := richert418 U hU
  let M := W * (3 * ⌊1 / eta⌋₊ ^ rank * ⌊1 / eta⌋₊ : ℕ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨D, hD, M * K, mul_pos hM hK, ?_⟩
  have hLog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hBV, eventually_ge_atTop (2 : ℕ),
    hLog.eventually (eventually_ge_atTop (1 : ℝ))] with N hBVN hN hlog
  intro cap Q windows z E B weight slot X w L R S0 rho hslots hprod hprime hcop hold hPwin hweight
  have hXN : X ≤ N := by
    have hden : 1 ≤ Real.log (N : ℝ) ^ D := Real.one_le_rpow hlog hD.le
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hp : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
      calc
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)
        _ = _ := Real.rpow_one _
    have hh : (X : ℝ) ≤ (N : ℝ) := by
      change (panModulusCutoff N D : ℝ) ≤ (N : ℝ)
      unfold panModulusCutoff
      calc
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) ^ D :=
          Nat.floor_le (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (zero_le_one.trans hden))
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := div_le_self (Real.rpow_nonneg (Nat.cast_nonneg N) _) hden
        _ ≤ _ := hp
    exact_mod_cast hh
  let A : Finset (SingletonAtom ι) := E.sigma fun j =>
    (univ : Finset (Fin 3)).sigma fun i =>
      (windows j i).sigma (S0 j i)
  let S := A.filter fun a => fullModulus B a ≤ X
  let T := S.image (fullModulus B)
  let f := fun a : SingletonAtom ι =>
    weight a.1 * rho a.1 a.2.1 a.2.2.1 a.2.2.2 * primeAPError N (fullModulus B a) N
  have hB (j : ι) (hj : j ∈ E) : 0 < B j := by
    rw [← hprod j hj]
    exact prod_pos (fun i _ => (hprime j hj i).pos)
  have hmod (m : ℕ) (hm : m ∈ T) : 0 < m ∧ m ≤ X ∧ m.Coprime N := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    obtain ⟨hA, hX⟩ := mem_filter.mp ha
    obtain ⟨hj, h⟩ := mem_sigma.mp hA
    obtain ⟨_, h⟩ := mem_sigma.mp h
    obtain ⟨hp, he⟩ := mem_sigma.mp h
    obtain ⟨hpp, hc, _⟩ := hPwin _ hj _ _ hp
    have hesf := actualLowerSmallRoughModuli_squarefree (singletonRetainEven (R a.1 a.2.2.1))
      ((B a.1 * a.2.2.1) * N) cap w (z a.1 a.2.1 a.2.2.1) he
    have hecop := actualLowerSmallRoughModuli_coprime_target (singletonRetainEven (R a.1 a.2.2.1))
      ((B a.1 * a.2.2.1) * N) cap w (z a.1 a.2.1 a.2.2.1) he
    refine ⟨Nat.mul_pos (Nat.mul_pos (hB _ hj) hpp.pos) (Nat.pos_of_ne_zero hesf.ne_zero), hX, ?_⟩
    exact ((hcop _ hj).mul_left (hc.of_dvd_right (dvd_mul_left N _))).mul_left
      (hecop.of_dvd_right (dvd_mul_left N _))
  have hsubset : T ⊆ Icc 1 X := fun m hm =>
    mem_Icc.mpr ⟨(hmod m hm).1, (hmod m hm).2.1⟩
  have hmaps (a : SingletonAtom ι) (ha : a ∈ S) : fullModulus B a ∈ T := mem_image_of_mem _ ha
  have hsum : (∑ a ∈ S, f a) = ∑ j ∈ E, weight j * ∑ i : Fin 3,
      ∑ p ∈ windows j i,
        ∑ e ∈ S0 j i p, if (B j * p) * e ≤ X then
          rho j i p e * primeAPError N ((B j * p) * e) N else 0 := by
    simp only [S, sum_filter, A, sum_sigma, f, fullModulus, mul_sum, mul_ite, mul_zero, mul_assoc]
  rw [← hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to hmaps (fun a => |f a|)]
  calc
    _ ≤ ∑ m ∈ T, M * primeAPPrefixMaxError N m := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hmpos, hmX, hmcop⟩ := hmod m hm
      let F := S.filter fun a => fullModulus B a = m
      let P := m.primeFactors.filter (fun p : ℕ => (N : ℝ) ^ eta ≤ p)
      have hA (a : F) : a.val ∈ A := (mem_filter.mp (mem_filter.mp a.property).1).1
      have hlabel (a : F) : a.val.1 ∈ E := (mem_sigma.mp (hA a)).1
      have hwindow (a : F) : a.val.2.2.1 ∈ windows a.val.1 a.val.2.1 := by
        exact (mem_sigma.mp (mem_sigma.mp (mem_sigma.mp (hA a)).2).2).1
      have hfull (a : F) : (B a.val.1 * a.val.2.2.1) * a.val.2.2.2 = m :=
        (mem_filter.mp a.property).2
      have holdP (a : F) (i : Fin rank) : slot a.val.1 i ∈ P := by
        refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime _ (hlabel a) i,
          ?_, hmpos.ne'⟩, hold _ (hlabel a) i⟩
        rw [← hfull a]
        have hdiv : slot a.val.1 i ∣ B a.val.1 := by
          rw [← hprod _ (hlabel a)]
          exact dvd_prod_of_mem (slot a.val.1) (mem_univ i)
        exact hdiv.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      have hnewP (a : F) : a.val.2.2.1 ∈ P := by
        obtain ⟨hp, _, hlo⟩ := hPwin _ (hlabel a) _ _ (hwindow a)
        refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, hmpos.ne'⟩,
          hlo⟩
        rw [← hfull a]
        exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
      let encode : F → Fin 3 × (Fin rank → P) × P := fun a =>
        ⟨a.val.2.1, fun i => ⟨slot a.val.1 i, holdP a i⟩, ⟨a.val.2.2.1, hnewP a⟩⟩
      have hinj : Function.Injective encode := by
        intro a b hab
        have hj : a.val.1 = b.val.1 := by
          apply hslots (hlabel a) (hlabel b)
          funext i
          exact congrArg (fun v : Fin 3 × (Fin rank → P) × P => (v.2.1 i).val) hab
        have hi : a.val.2.1 = b.val.2.1 := congrArg Prod.fst hab
        have hp : a.val.2.2.1 = b.val.2.2.1 :=
          congrArg (fun v : Fin 3 × (Fin rank → P) × P => v.2.2.val) hab
        have he : a.val.2.2.2 = b.val.2.2.2 := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hB _ (hlabel a)) (hPwin _ (hlabel a) _ _ (hwindow a)).1.pos)
          rw [hfull a, hj, hp, hfull b]
        apply Subtype.ext
        exact Sigma.ext hj (heq_of_eq (Sigma.ext hi (heq_of_eq (Sigma.ext hp (heq_of_eq he)))))
      have hP := largePrimeDivisors_card_le (by omega : 1 < N) hmpos (hmX.trans hXN) heta
      have hF : F.card ≤ 3 * ⌊1 / eta⌋₊ ^ rank * ⌊1 / eta⌋₊ := by
        have hc := Fintype.card_le_of_injective encode hinj
        have hc' : F.card ≤ 3 * P.card ^ rank * P.card := by
          simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi_const,
            Fintype.card_coe, Nat.mul_assoc] using hc
        exact hc'.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hP rank)) hP)
      have hmass : (∑ a ∈ F, |weight a.1 * rho a.1 a.2.1 a.2.2.1 a.2.2.2|) ≤ M := by
        calc
          _ ≤ ∑ _a ∈ F, W := by
            apply sum_le_sum
            intro a ha
            rw [abs_mul]
            have hw := hweight a.1 (hlabel ⟨a, ha⟩)
            have hr : |rho a.1 a.2.1 a.2.2.1 a.2.2.2| ≤ 1 :=
              actualLowerSmallRoughRho_abs_le_one _ _ _ _ _ _ _
            simpa only [mul_one] using mul_le_mul hw hr (abs_nonneg _) hW
          _ = W * F.card := by simp [mul_comm]
          _ ≤ W * (3 * ⌊1 / eta⌋₊ ^ rank * ⌊1 / eta⌋₊ : ℕ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hF) hW
          _ ≤ M := le_add_of_nonneg_right zero_le_one
      change (∑ a ∈ F, |f a|) ≤ _
      calc
        _ = (∑ a ∈ F, |weight a.1 * rho a.1 a.2.1 a.2.2.1 a.2.2.2|) * |primeAPError N m N| := by
          rw [sum_mul]
          exact sum_congr rfl (fun a ha => by simp only [f, abs_mul, (mem_filter.mp ha).2])
        _ ≤ _ := mul_le_mul hmass (abs_primeAPError_le_prefix N m hN hmpos hmcop.symm) (abs_nonneg _) hM.le
    _ ≤ M * ∑ m ∈ Icc 1 X, primeAPPrefixMaxError N m := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsubset
        (fun m _ _ => primeAPPrefixMaxError_nonneg N m)) hM.le
    _ ≤ M * (K * (N : ℝ) / Real.log (N : ℝ) ^ U) :=
      mul_le_mul_of_nonneg_left (hBVN hN) hM.le
    _ = _ := by ring

/-- The actual common-beta coefficient has bounded absolute fibre mass
at every classical short modulus; the classical AP estimate therefore
pays the exact short part even when the physical level varies with the
marked label. -/
theorem common_beta_short_marked_singleton_log_saving_varying_level {ι : Type*} {rank : ℕ}
    {eta beta W U : ℝ} (heta : 0 < eta) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (Q : ι → ℝ) (s0 : ℝ) (t : Fin 3 → ℝ)
        (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (slot : ι → Fin rank → ℕ),
        let X := panModulusCutoff N D
        let w := (N : ℝ) ^ (beta ^ 2)
        let L := (N : ℝ) ^ beta
        let z := fun j => cutoff (Q j) (B j) s0
        let R := fun j p => Q j / ((B j * p : ℕ) : ℝ)
        let S0 := fun j p => actualLowerSmallRoughModuli (singletonRetainEven (R j p))
          ((B j * p) * N) cap w (z j)
        let rho := fun j p => actualLowerSmallRoughRho (singletonRetainEven (R j p))
          ((B j * p) * N) cap w (z j) L
        Set.InjOn slot (E : Set ι) →
        (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) →
        (∀ j ∈ E, ∀ i, (N : ℝ) ^ eta ≤ slot j i) →
        (∀ j ∈ E, (N : ℝ) ^ eta ≤ z j) →
        (∀ j ∈ E, |weight j| ≤ W) →
        |∑ j ∈ E, weight j * ∑ i : Fin 3,
          ∑ p ∈ primeWindow (B j * N) (z j) (cutoff (Q j) (B j) (t i)),
            ∑ e ∈ S0 j p, if (B j * p) * e ≤ X then
              rho j p e * primeAPError N ((B j * p) * e) N else 0| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U := by
  obtain ⟨D, hD, C, hC, h⟩ := common_beta_short_marked_singleton_log_saving_on_windows
    (ι := ι) (rank := rank) (beta := beta) heta hW hU
  refine ⟨D, hD, C, hC, ?_⟩
  filter_upwards [h] with N hN
  intro cap Q s0 t E B weight slot X w L z R S0 rho hslots hprod hprime hcop hold hcut hweight
  exact hN cap Q (fun j i => primeWindow (B j * N) (z j) (cutoff (Q j) (B j) (t i)))
    (fun j _ _ => z j) E B weight slot hslots hprod hprime hcop hold (fun j hj i p hp => by
      obtain ⟨hprime, hcop, hlo, _⟩ := mem_primeWindow.mp hp
      exact ⟨hprime, hcop, (hcut j hj).trans hlo⟩) hweight

/-- The common-level estimate is the constant-level instance. -/
theorem common_beta_short_marked_singleton_log_saving {ι : Type*} {rank : ℕ}
    {eta beta W U : ℝ} (heta : 0 < eta) (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (Q s0 : ℝ) (t : Fin 3 → ℝ)
        (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ) (slot : ι → Fin rank → ℕ),
        let X := panModulusCutoff N D
        let w := (N : ℝ) ^ (beta ^ 2)
        let L := (N : ℝ) ^ beta
        let z := fun j => cutoff Q (B j) s0
        let R := fun j p => Q / ((B j * p : ℕ) : ℝ)
        let S0 := fun j p => actualLowerSmallRoughModuli (singletonRetainEven (R j p))
          ((B j * p) * N) cap w (z j)
        let rho := fun j p => actualLowerSmallRoughRho (singletonRetainEven (R j p))
          ((B j * p) * N) cap w (z j) L
        Set.InjOn slot (E : Set ι) →
        (∀ j ∈ E, (∏ i, slot j i) = B j) →
        (∀ j ∈ E, ∀ i, (slot j i).Prime) →
        (∀ j ∈ E, (B j).Coprime N) →
        (∀ j ∈ E, ∀ i, (N : ℝ) ^ eta ≤ slot j i) →
        (∀ j ∈ E, (N : ℝ) ^ eta ≤ z j) →
        (∀ j ∈ E, |weight j| ≤ W) →
        |∑ j ∈ E, weight j * ∑ i : Fin 3,
          ∑ p ∈ primeWindow (B j * N) (z j) (cutoff Q (B j) (t i)),
            ∑ e ∈ S0 j p, if (B j * p) * e ≤ X then
              rho j p e * primeAPError N ((B j * p) * e) N else 0| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ U := by
  obtain ⟨D, hD, C, hC, h⟩ := common_beta_short_marked_singleton_log_saving_varying_level
    (ι := ι) (rank := rank) (beta := beta) heta hW hU
  refine ⟨D, hD, C, hC, ?_⟩
  filter_upwards [h] with N hN
  intro cap Q s0 t E B weight slot
  exact hN cap (fun _ => Q) s0 t E B weight slot

/-- Pay the short terms of the original three-window lower estimate and
carry the remaining signed terms with the same common-beta coefficients. -/
theorem exists_three_negative_singletons_common_beta_with_long_remainder
    {ι : Type*} {rank : ℕ} {eta epsilon epsilonMax W U : ℝ}
    (heta : 0 < eta) (heps : 0 < epsilon) (hMax : 0 < epsilonMax)
    (hW : 0 ≤ W) (hU : 0 < U) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < epsilonMax ∧ beta ^ 2 ≤ eta ∧
      ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧
      ∀ N cap : ℕ, T ≤ N → Even N →
      ∀ (Q s0 : ℝ) (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
        (slot : ι → Fin rank → ℕ),
      let X := panModulusCutoff N D
      let w := (N : ℝ) ^ (beta ^ 2)
      let L := (N : ℝ) ^ beta
      let z := fun j => cutoff Q (B j) s0
      let R := fun j p => Q / ((B j * p : ℕ) : ℝ)
      let S0 := fun j p => actualLowerSmallRoughModuli (singletonRetainEven (R j p))
        ((B j * p) * N) cap w (z j)
      let rho := fun j p => actualLowerSmallRoughRho (singletonRetainEven (R j p))
        ((B j * p) * N) cap w (z j) L
      let long := ∑ j ∈ E, weight j * ∑ i : Fin 3,
        ∑ p ∈ primeWindow (B j * N) (z j) (cutoff Q (B j) (t i)),
          ∑ e ∈ S0 j p, if X < (B j * p) * e then
            rho j p e * primeAPError N ((B j * p) * e) N else 0
      Q ≤ (N : ℝ) → s0 ≤ 5 →
      (∀ i, 2 ≤ t i ∧ t i ≤ s0 ∧ 2 ≤ s0 * (1 - 1 / t i)) →
      (∀ j ∈ E, 0 < B j ∧ 0 ≤ weight j ∧ 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ z j ∧ z j ≤ cap) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      Set.InjOn slot (E : Set ι) →
      (∀ j ∈ E, (∏ i, slot j i) = B j) →
      (∀ j ∈ E, ∀ i, (slot j i).Prime) →
      (∀ j ∈ E, (B j).Coprime N) →
      (∀ j ∈ E, weight j ≤ W) →
      ((∑ i : Fin 3, singletonBase s0 (t i)) - epsilon) *
        (4 * logarithmicIntegral N * ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
          ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) + long -
        C * (N : ℝ) / Real.log (N : ℝ) ^ U ≤
      ∑ j ∈ E, weight j * ∑ i : Fin 3,
        manuscriptSingle N (B j) (z j) (cutoff Q (B j) (t i)) := by
  obtain ⟨beta, hb, hb8, hbMax, hbEta, T₁, hT₁, hcount⟩ :=
    exists_three_negative_singletons_common_beta (ι := ι) heta heps hMax
  obtain ⟨D, hD, C, hC, hshortEventually⟩ :=
    common_beta_short_marked_singleton_log_saving (ι := ι) (rank := rank) (beta := beta) heta hW hU
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hshortEventually
  refine ⟨beta, hb, hb8, hbMax, hbEta, D, hD, C, hC, max T₁ T₂, hT₁.trans (le_max_left _ _), ?_⟩
  intro N cap hN he Q s0 t E B weight slot X w L z R S0 rho long
    hQN hs05 ht hB hcut hold hslots hprod hp hcop hweight
  have hslotCut (j : ι) (hj : j ∈ E) (i : Fin rank) : (N : ℝ) ^ eta ≤ slot j i := by
    apply hold j hj
    refine Nat.mem_primeFactors.mpr ⟨hp j hj i, ?_, (hB j hj).1.ne'⟩
    rw [← hprod j hj]
    exact dvd_prod_of_mem (slot j) (mem_univ i)
  let short := ∑ j ∈ E, weight j * ∑ i : Fin 3,
    ∑ p ∈ primeWindow (B j * N) (z j) (cutoff Q (B j) (t i)),
      ∑ e ∈ S0 j p, if (B j * p) * e ≤ X then
        rho j p e * primeAPError N ((B j * p) * e) N else 0
  have hshort : -(C * (N : ℝ) / Real.log (N : ℝ) ^ U) ≤ short :=
    (abs_le.mp (hT₂ N ((le_max_right _ _).trans hN) cap Q s0 t E B weight slot
      hslots hprod hp hcop hslotCut (fun j hj => (hcut j hj).1) (fun j hj => by
        rw [abs_of_nonneg (hB j hj).2.1]
        exact hweight j hj))).1
  have hsplit : (∑ j ∈ E, weight j * ∑ i : Fin 3,
      ∑ p ∈ primeWindow (B j * N) (z j) (cutoff Q (B j) (t i)),
        singletonCommonBetaRemainder N (B j * p) cap w (z j) (R j p) L) = short + long := by
    dsimp only [short, long]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_add, ← sum_add_distrib]
    apply congrArg (fun x : ℝ => weight j * x)
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [← sum_add_distrib]
    unfold singletonCommonBetaRemainder
    apply sum_congr rfl
    intro e _
    by_cases h : (B j * p) * e ≤ X
    · simp only [if_pos h, if_neg (not_lt.mpr h), add_zero, rho]
    · simp only [if_neg h, if_pos (lt_of_not_ge h), zero_add, rho]
  have hmain := hcount N cap ((le_max_left _ _).trans hN) he Q s0 t E B weight hQN hs05 ht hB hcut hold
  change _ + (∑ j ∈ E, weight j * ∑ i : Fin 3,
      ∑ p ∈ primeWindow (B j * N) (z j) (cutoff Q (B j) (t i)),
        singletonCommonBetaRemainder N (B j * p) cap w (z j) (R j p) L) ≤
    ∑ j ∈ E, weight j * ∑ i : Fin 3,
      manuscriptSingle N (B j) (z j) (cutoff Q (B j) (t i)) at hmain
  rw [hsplit] at hmain
  apply le_trans ?_ hmain
  rw [sub_eq_add_neg, add_assoc, add_comm long]
  exact add_le_add_right (add_le_add_left hshort long) _

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
