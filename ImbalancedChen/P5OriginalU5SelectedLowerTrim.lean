import ImbalancedChen.P5OriginalU5SelectedEndpoint
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryTauPointwise

/-!
# Lower-prime trim of the original U5 singleton

On the original power cutoff, each congruence term is charged to divisors
of a positive difference `N - p`. The exact primitive mean uses the
reciprocal-totient mass of the same real physical coefficient.
-/

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open Filter
open scoped Classical BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
  (fouvryTau_le_const_rpow fouvryTau_two)
open P2OriginalPairSourceReceiver P2OriginalSelectedPairNativeData
open P2OriginalLowerWholeBoxBranchSelect (CandidateBank)
open P5OriginalPrimeEndpoint P5S1SingletonPP

def originalSingletonLowerCut (κ : ℝ) (N : ℕ) : ℕ :=
  Nat.ceil (2 * (N : ℝ) ^ (1 - κ))

theorem eventually_originalSingletonLowerCut_bounds (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∀ᶠ N : ℕ in atTop, originalSingletonLowerCut κ N < N ∧
      (originalSingletonLowerCut κ N : ℝ) ≤ 3 * (N : ℝ) ^ (1 - κ) := by
  filter_upwards [((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 : ℝ), eventually_ge_atTop (2 : ℕ)] with N hlarge hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hpow : 1 ≤ (N : ℝ) ^ (1 - κ) := Real.one_le_rpow hN1 (by linarith)
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (N : ℝ) ^ (1 - κ))).le
  have hY : (originalSingletonLowerCut κ N : ℝ) ≤ 3 * (N : ℝ) ^ (1 - κ) := by
    unfold originalSingletonLowerCut
    linarith only [hceil, hpow]
  have hprod : (N : ℝ) ^ (1 - κ) * (N : ℝ) ^ κ = N := by
    rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
  change (4 : ℝ) ≤ (N : ℝ) ^ κ at hlarge
  have hbig := mul_le_mul_of_nonneg_left hlarge (zero_le_one.trans hpow)
  rw [hprod] at hbig
  have hlt : (originalSingletonLowerCut κ N : ℝ) < (N : ℝ) := by
    linarith only [hY, hbig, hpow]
  exact ⟨Nat.cast_lt.mp hlt, hY⟩

/-- The trim has a genuine power saving for any subcarrier of the native
physical support. The constant precedes the target, policy and test. -/
theorem exists_originalU5_singletonLowerTrim_power (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (β : ℝ) (P : (ℕ × ℕ) → List ℕ → Bool) (Q : Finset ℕ) (smooth : ℕ → ℝ),
        0 < β → β < 1 / 8 → Q ⊆ physicalModuli N β P →
        (∀ p ∈ chenPrimePrefix (2 * N), 0 ≤ smooth p ∧ smooth p ≤ 1) →
        |Part3.primeProductSignedError 1 (2 * N) N Q (physicalRho N β P)
            (singletonWeight (2 * N) (singletonLowerTrimWeight (originalSingletonLowerCut κ N) smooth))| ≤
          C * (N : ℝ) ^ (1 - κ / 2) := by
  obtain ⟨Cτ, hCτ, htau⟩ := fouvryTau_le_const_rpow (k := 2) (by norm_num) (half_pos hκ)
  obtain ⟨Cρ, hCρ, hmass⟩ := exists_physicalModuli_reciprocal_mass
  refine ⟨3 * (Cτ + Cρ / (κ / 2)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_originalSingletonLowerCut_bounds κ hκ hκ1]
    with N hN hcut
  intro heven β P Q smooth hβ hβ8 hQ hsmooth
  let Y := originalSingletonLowerCut κ N
  let S := chenPrimePrefix Y
  let ρ := physicalRho N β P
  let weight := singletonLowerTrimWeight Y smooth
  have hYN : Y < N := hcut.1
  have hS : S ⊆ chenPrimePrefix (2 * N) := by
    intro p hp
    obtain ⟨hpY, hp⟩ := mem_chenPrimePrefix.mp hp
    exact mem_chenPrimePrefix.mpr ⟨by omega, hp⟩
  have hcard : (S.card : ℝ) ≤ Y := by
    have hsub : S ⊆ Finset.Icc 1 Y := by
      intro p hp
      obtain ⟨hpY, hp⟩ := mem_chenPrimePrefix.mp hp
      exact Finset.mem_Icc.mpr ⟨hp.pos, hpY⟩
    exact_mod_cast (show S.card ≤ Y by simpa [Nat.card_Icc] using Finset.card_le_card hsub)
  have hweight : ∀ p ∈ S, |weight p| ≤ 1 := by
    intro p hp
    have hs := hsmooth p (hS hp)
    rw [show weight p = 1 - smooth p from if_pos (mem_chenPrimePrefix.mp hp).1]
    exact abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hw := (attachment_gates hN hβ hβ8).2.2
  have hrho : ∀ q ∈ Q, |ρ q| ≤ 1 := fun q hq => physicalRho_abs_le_one P hw (hQ hq)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [primeProductSignedError_singleton_eq]
  have hreduce : (∑ q ∈ Q, ρ q * finitePrimitiveDiscrepancy
        (chenPrimePrefix (2 * N)) weight N q) =
      ∑ q ∈ Q, ρ q * finitePrimitiveDiscrepancy S weight N q := by
    apply Finset.sum_congr rfl
    intro q _
    apply congrArg (fun x => ρ q * x)
    apply finitePrimitiveDiscrepancy_eq_of_subset S (chenPrimePrefix (2 * N)) _ N q hS
    intro p hp hnot
    have hn : ¬ p ≤ Y := fun h => hnot (mem_chenPrimePrefix.mpr ⟨h, (mem_chenPrimePrefix.mp hp).2⟩)
    exact if_neg hn
  rw [hreduce]
  have hcong : (∑ q ∈ Q, ρ q * finiteCongruenceMass S weight N q) =
      ∑ p ∈ S, weight p * ∑ q ∈ Q with Nat.ModEq q p N, ρ q := by
    simp only [finiteCongruenceMass, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : Nat.ModEq q p N <;> simp [h, mul_comm]
  have hAP : |∑ q ∈ Q, ρ q * finiteCongruenceMass S weight N q| ≤
      (S.card : ℝ) * (Cτ * (N : ℝ) ^ (κ / 2)) := by
    rw [hcong]
    calc
      _ ≤ ∑ p ∈ S, |weight p * ∑ q ∈ Q with Nat.ModEq q p N, ρ q| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S, Cτ * (N : ℝ) ^ (κ / 2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpN := (mem_chenPrimePrefix.mp hp).1.trans_lt hYN
        have hd := distance_pos hpN.ne
        have hdN : distance N p ≤ N := by
          simp only [distance, if_pos hpN.le]
          omega
        have ht := htau (distance N p) hd
        rw [fouvryTau_two] at ht
        rw [abs_mul]
        calc
          _ ≤ 1 * ∑ q ∈ Q with Nat.ModEq q p N, |ρ q| :=
            mul_le_mul (hweight p hp) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
          _ ≤ ((distance N p).divisors.card : ℝ) := by
            rw [one_mul]
            exact sum_abs_rho_congruence_le_divisors Q ρ N p hpN.ne hrho
          _ ≤ Cτ * (N : ℝ) ^ (κ / 2) := ht.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hdN) (half_pos hκ).le) hCτ.le)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hrec : (∑ q ∈ Q, |ρ q| / (Nat.totient q : ℝ)) ≤
      (Cρ / (κ / 2)) * (N : ℝ) ^ (κ / 2) := by
    calc
      _ ≤ ∑ q ∈ Q, 1 / (Nat.totient q : ℝ) := Finset.sum_le_sum fun q hq =>
        div_le_div_of_nonneg_right (hrho q hq) (Nat.cast_nonneg _)
      _ ≤ ∑ q ∈ physicalModuli N β P, 1 / (Nat.totient q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)
      _ ≤ Cρ * Real.log (N : ℝ) := hmass N hN heven β P hw
      _ ≤ Cρ * ((N : ℝ) ^ (κ / 2) / (κ / 2)) := mul_le_mul_of_nonneg_left
        (Real.log_le_rpow_div (Nat.cast_nonneg N) (half_pos hκ)) hCρ.le
      _ = _ := by ring
  have hmean : |∑ q ∈ Q, ρ q * (finiteCoprimeMass S weight q / (Nat.totient q : ℝ))| ≤
      (S.card : ℝ) * ((Cρ / (κ / 2)) * (N : ℝ) ^ (κ / 2)) :=
    (abs_signed_coprime_mean_le S Q ρ weight hweight).trans
      (mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _))
  simp only [finitePrimitiveDiscrepancy, mul_sub, Finset.sum_sub_distrib]
  calc
    _ ≤ (S.card : ℝ) * (Cτ * (N : ℝ) ^ (κ / 2)) +
        (S.card : ℝ) * ((Cρ / (κ / 2)) * (N : ℝ) ^ (κ / 2)) :=
      (abs_sub _ _).trans (add_le_add hAP hmean)
    _ = (S.card : ℝ) * ((Cτ + Cρ / (κ / 2)) * (N : ℝ) ^ (κ / 2)) := by ring
    _ ≤ (3 * (N : ℝ) ^ (1 - κ)) * ((Cτ + Cρ / (κ / 2)) * (N : ℝ) ^ (κ / 2)) :=
      mul_le_mul_of_nonneg_right (hcard.trans hcut.2) (by positivity)
    _ = 3 * (Cτ + Cρ / (κ / 2)) * ((N : ℝ) ^ (1 - κ) * (N : ℝ) ^ (κ / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hNpos, show 1 - κ + κ / 2 = 1 - κ / 2 by ring]

/-- Both ends of the sharp prefix are paid in the manuscript normalization.
The remaining smooth prime term uses the original selected `physicalRho`. -/
theorem eventually_selected_primitiveComplement_smooth_paid
    (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (R : PairRange) (mesh : ℕ) (bank : CandidateBank mesh)
        (buffer : ℚ) (β B : ℝ) (D : ℕ) (smooth : ℕ → ℝ),
        0 ≤ buffer → buffer ≤ 1 / 1000 → 0 < β → β < 1 / 8 →
        attachmentNu * β ≤ (buffer : ℝ) →
        D ≤ Nat.ceil ((N : ℝ) / Real.log (N : ℝ) ^ 6) →
        (∀ p ∈ chenPrimePrefix (2 * N), 0 ≤ smooth p ∧ smooth p ≤ 1) →
        (∀ p ∈ chenPrimePrefix (2 * N), originalSingletonLowerCut κ N < p → p ≤ N →
          smooth p = 1) →
        (∀ p ∈ chenPrimePrefix (2 * N), N + D < p → smooth p = 0) →
        |primitiveClassicalComplement B N β (selectedPolicy R bank buffer false N) -
          Part3.primeProductSignedError 1 (2 * N) N
            (liveClassicalTailModuli B N β (selectedPolicy R bank buffer false N))
            (physicalRho N β (selectedPolicy R bank buffer false N))
            (singletonWeight (2 * N) smooth)| ≤ δ * singularNormalization N := by
  obtain ⟨C, _hC, htrim⟩ := exists_originalU5_singletonLowerTrim_power κ hκ hκ1
  filter_upwards [eventually_selected_primitiveComplement_endpoint_paid 3,
    eventually_originalSingletonLowerCut_bounds κ hκ hκ1, htrim,
    p5z_eventually_logCube_le_singularNormalization 40 (δ / 2) (half_pos hδ),
    eventually_powerLog_le_singularNormalization C (1 - κ / 2) 0
      (by linarith) (δ / 2) (half_pos hδ)] with N hendpoint hcut htrim hupper hpower
  intro heven R mesh bank buffer β B D smooth hb hb' hβ hβ8 halloc hD hsmooth hmiddle htail
  let P := selectedPolicy R bank buffer false N
  let Q := liveClassicalTailModuli B N β P
  have hQ : Q ⊆ physicalModuli N β P := by
    intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hleft := (hendpoint heven R mesh bank buffer β B D (originalSingletonLowerCut κ N) smooth
    hb hb' hβ hβ8 halloc hcut.1.le hD hsmooth hmiddle htail).trans hupper
  have hright := (htrim heven β P Q smooth hβ hβ8 hQ hsmooth).trans
    (by simpa only [pow_zero, mul_one] using hpower)
  dsimp only [Q, P] at hright
  have hsum := (abs_add_le _ _).trans (add_le_add hleft hright)
  simpa only [sub_add_eq_sub_sub, sub_add_cancel, ← add_mul, add_halves] using hsum

end

end ImbalancedChen.P5OriginalU5CausalFinite
