import ImbalancedChen.P5OriginalU5PhysicalSupport
import ImbalancedChen.P5OriginalU5ProjectionReserve
import ImbalancedChen.Part3PrimeAPDistribution
import ImbalancedChen.ChenQuotientCentreBudget
import ImbalancedChen.P5zElevenErrorTransport
import MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrincipalPNT

/-! Payment of the ordinary BV range on the actual complete U5 moduli.
The exact AP expansion uses the total prime-prefix mass. This incorporates
the modulus-prime part of recentering. The centre-prime loss is paid by
counting divisors of the positive receivers of primes dividing `N`. -/

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open Filter
open scoped Classical BigOperators
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

private abbrev prefixAPError (N q : ℕ) : ℝ :=
  chenQuotientPrimeAPError N ((chenPrimePrefix N).card : ℝ) q

/-- The signed part left after paying the classical range. The cutoff is
applied to the full modulus, including both selected primes. -/
def classicalComplement (B : ℝ) (N : ℕ) (β : ℝ)
    (P : (ℕ × ℕ) → List ℕ → Bool) : ℝ :=
  ∑ q ∈ (physicalModuli N β P).filter (fun q => panModulusCutoff N B < q),
    physicalRho N β P q * prefixAPError N q

private theorem sum_weightedAP_eq {N : ℕ} {β : ℝ}
    (P : (ℕ × ℕ) → List ℕ → Bool) (hw : smallCutoff N β ≤ cutoff N) :
    (∑ t ∈ pairSupport N, rowSignedAP N β ((chenPrimePrefix N).card : ℝ) (P t) t) =
      ∑ q ∈ physicalModuli N β P, physicalRho N β P q * prefixAPError N q := by
  rw [← sum_physicalModuli P hw]
  unfold rowSignedAP
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro k hk
  rw [physicalRho_at_original P hw ht hk]

private theorem lower_at_prime_prefix {N : ℕ} (hN : 2 ≤ N) {β : ℝ}
    (hβ : 0 < β) (hβ8 : β < 1 / 8) (P : (ℕ × ℕ) → List ℕ → Bool) :
    mainSum N β P +
      (∑ q ∈ physicalModuli N β P, physicalRho N β P q * prefixAPError N q) -
      (∑ q ∈ physicalModuli N β P, chenCentrePrimeAPCount N N q) ≤ currentChenUpsilon5 N := by
  have hg := attachment_gates hN hβ hβ8
  rw [← sum_weightedAP_eq P hg.2.2, ← sum_physicalModuli P hg.2.2]
  rw [currentChenUpsilon5_eq_siftedQuotientPrimeSource, mainSum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have hlo := P5CausalRhoQuotientBridge.quotient_signed_sum_le_sifted (P t) N
    (t.1 * t.2) (Nat.ceil (cutoff N)) (smallCutoff N β) (cutoff N)
    (smallLevel N β) hg.1 hg.2.1 hg.2.2 (Nat.le_ceil _)
  change rowDivisorEstimator N β (P t) t ≤ _ at hlo
  rw [rowDivisorEstimator_eq_main_AP hN hβ hβ8 ((chenPrimePrefix N).card : ℝ) (P t) ht] at hlo
  have hcentre : rowSignedCentreCorrection N β (P t) t ≤
      ∑ k ∈ support N β (P t), chenCentrePrimeAPCount N N ((t.1 * t.2) * k) := by
    apply Finset.sum_le_sum
    intro k _
    have h := (le_abs_self (rho N β (P t) k)).trans
      (actualLowerSmallRoughRho_abs_le_one (P t) N (Nat.ceil (cutoff N))
        (smallCutoff N β) (cutoff N) (smallLevel N β) k)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h
      (chenCentrePrimeAPCount_nonneg N N ((t.1 * t.2) * k))
  change rowMain N β (P t) t + _ - _ ≤ _ at hlo
  linarith only [hlo, hcentre]

private theorem card_divisors_le_two_sqrt {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    n.divisors.card ≤ 2 * N.sqrt := by
  classical
  let D := Finset.Icc 1 N.sqrt
  have hsub : n.divisors ⊆ D ∪ D.image (fun d => n / d) := by
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdn := Nat.dvd_of_mem_divisors hd
    by_cases hs : d * d ≤ n
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr
        ⟨hdpos, Nat.le_sqrt.mpr (hs.trans hnN)⟩))
    · have hcompPos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos
      have hcompLt : n / d < d := (Nat.div_lt_iff_lt_mul hdpos).mpr (lt_of_not_ge hs)
      have hcompSq : (n / d) * (n / d) ≤ n := by
        calc
          _ ≤ (n / d) * d := Nat.mul_le_mul_left _ hcompLt.le
          _ = n := Nat.div_mul_cancel hdn
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨n / d, Finset.mem_Icc.mpr ⟨hcompPos, Nat.le_sqrt.mpr (hcompSq.trans hnN)⟩,
          Nat.div_eq_of_eq_mul_left hcompPos (Nat.mul_div_cancel' hdn).symm⟩))
  calc
    _ ≤ (D ∪ D.image (fun d => n / d)).card := Finset.card_le_card hsub
    _ ≤ D.card + (D.image (fun d => n / d)).card := Finset.card_union_le _ _
    _ ≤ D.card + D.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [D, two_mul]

private theorem centre_cost_sublinear {N : ℕ} (hN : 4 ≤ N) (heven : Even N)
    (S : Finset ℕ) :
    (∑ q ∈ S, chenCentrePrimeAPCount N N q) ≤
      (2 / Real.log 2) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
  classical
  have hnprime := chen_not_prime_of_even_four_le heven hN
  have hcard (p : ℕ) (hp : p ∈ chenCentrePrimeCarrier N) :
      ((S.filter (fun q => q ∣ N - p)).card : ℝ) ≤ 2 * (N.sqrt : ℝ) := by
    have hpos := chenCentrePrimeCarrier_sub_pos hnprime hp
    have hsub : S.filter (fun q => q ∣ N - p) ⊆ (N - p).divisors := by
      intro q hq
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, hpos.ne'⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (card_divisors_le_two_sqrt hpos (Nat.sub_le N p))
  have hroots : (N.sqrt : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
  have hprime := chenPrimeDivisorCount_le_log N (by omega : 0 < N)
  have hlog := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  calc
    _ = ∑ p ∈ chenCentrePrimeCarrier N, ((S.filter (fun q => q ∣ N - p)).card : ℝ) := by
      simp_rw [chenCentrePrimeAPCount_eq_filter_dvd, Finset.card_eq_sum_ones,
        Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ p ∈ chenCentrePrimeCarrier N, 2 * (N.sqrt : ℝ) := Finset.sum_le_sum hcard
    _ = chenPrimeDivisorCount N N * (2 * (N.sqrt : ℝ)) := by
      simp [chenCentrePrimeCarrier, chenPrimeDivisorCount]
    _ ≤ (Real.log (N : ℝ) / Real.log 2) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hprime (mul_le_mul_of_nonneg_left hroots (by norm_num))
        (by positivity) (div_nonneg hlog.le (Real.log_nonneg (by norm_num)))
    _ = _ := by ring

private theorem eventually_prefixAP_short_paid (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (panModulusCutoff N B) →
        (∀ q ∈ S, q.Coprime N) → ∀ R : ℕ → ℝ, (∀ q ∈ S, |R q| ≤ 1) →
        |∑ q ∈ S, R q * prefixAPError N q| ≤ δ * singularNormalization N := by
  obtain ⟨B, hB, C, hC, hBV⟩ := part3_sum_abs_primeAPError_log_saving 4 (by norm_num)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hBV, AnalyticNumberTheory.LargeSieve.PanPrincipal.eventually_one_le_panModulusCutoff B,
    eventually_one_le_nat_log, eventually_ge_atTop (2 : ℕ),
    p5z_eventually_logCube_le_singularNormalization (9 * C) δ hδ] with N hBVN hD hlog hN hpaid
  intro S hS hcop R hR
  let D := panModulusCutoff N B
  let L := Real.log (N : ℝ)
  let M := C * (N : ℝ) / L ^ (4 : ℕ)
  have hM : 0 ≤ M := by
    dsimp [M, L]
    positivity
  have hlog' : 0 < L := zero_lt_one.trans_le hlog
  have hDle : D ≤ N := by
    apply Nat.floor_le_of_le
    refine (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.one_le_rpow hlog hB)).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hshort := hBVN D le_rfl S hS N le_rfl (fun _ => N) (fun q hq => (hcop q hq).symm)
  have hshortM : (∑ q ∈ S, |part3PrimeAPError N N q|) ≤ M := by
    simpa only [M, L, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] using hshort
  have hpi := hBVN D le_rfl {1} (by
    intro q hq
    simpa only [Finset.mem_singleton.mp hq] using Finset.mem_Icc.mpr ⟨le_rfl, hD⟩)
    N le_rfl (fun _ => N) (by intro q hq; simp [Finset.mem_singleton.mp hq])
  have hpiM : |part3PrimeAPError N N 1| ≤ M := by
    simpa only [Finset.sum_singleton, M, L, show (4 : ℝ) = (4 : ℕ) by norm_num,
      Real.rpow_natCast] using hpi
  have hrec := sum_reciprocal_totient_subset_le_log S D hS
  have hlogD : Real.log (max 1 (D : ℝ)) ≤ L := by
    apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    have hDN : (D : ℝ) ≤ N := by exact_mod_cast hDle
    exact max_le (by exact_mod_cast (show 1 ≤ N by omega)) hDN
  have hrec' : (∑ q ∈ S, 1 / (Nat.totient q : ℝ)) ≤ 4 * (1 + L) := by linarith
  have hpoint (q : ℕ) (hq : q ∈ S) :
      |R q * prefixAPError N q| ≤
        |part3PrimeAPError N N q| + M * (1 / (Nat.totient q : ℝ)) := by
    have hq1 : chenPrimeAPCount N N 1 = ((chenPrimePrefix N).card : ℝ) := by
      simp [chenPrimeAPCount, Nat.ModEq, Nat.mod_one]
    have heq : prefixAPError N q = part3PrimeAPError N N q -
        part3PrimeAPError N N 1 / (Nat.totient q : ℝ) := by
      unfold prefixAPError part3PrimeAPError chenQuotientPrimeAPError
      rw [hq1, Nat.totient_one, Nat.cast_one, div_one]
      ring
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (hR q hq) (abs_nonneg _)).trans ?_
    rw [one_mul, heq]
    have hshift : |part3PrimeAPError N N 1 / (Nat.totient q : ℝ)| ≤
        M * (1 / (Nat.totient q : ℝ)) := by
      have htot : (0 : ℝ) ≤ (Nat.totient q : ℝ) := Nat.cast_nonneg _
      rw [abs_div, abs_of_nonneg htot, ← mul_one_div]
      exact mul_le_mul_of_nonneg_right hpiM (by positivity)
    exact (abs_sub_le _ 0 _).trans (by
      rw [sub_zero, zero_sub, abs_neg]
      exact add_le_add_right hshift _)
  calc
    _ ≤ ∑ q ∈ S, |R q * prefixAPError N q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ S, (|part3PrimeAPError N N q| + M * (1 / (Nat.totient q : ℝ))) :=
      Finset.sum_le_sum hpoint
    _ ≤ M + M * (4 * (1 + L)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add hshortM (mul_le_mul_of_nonneg_left hrec' hM)
    _ ≤ M * (9 * L) := by nlinarith only [mul_le_mul_of_nonneg_left hlog hM]
    _ = (9 * C) * (N : ℝ) / Real.log (N : ℝ) ^ 3 := by
      dsimp only [M, L]
      field_simp [hlog'.ne']
    _ ≤ _ := hpaid

/-- At arbitrary common small beta the only unpaid AP contribution is
the actual same-coefficient signed sum above the full classical cutoff. -/
theorem eventually_originalU5_lower_classical_paid (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ β : ℝ, 0 < β → β < 1 / 8 → ∀ P : (ℕ × ℕ) → List ℕ → Bool,
        mainSum N β P + classicalComplement B N β P - δ * singularNormalization N ≤
          currentChenUpsilon5 N := by
  obtain ⟨B, hB, hshort⟩ := eventually_prefixAP_short_paid (δ / 2) (half_pos hδ)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hshort, eventually_ge_atTop (4 : ℕ),
    eventually_powerLog_le_singularNormalization (2 / Real.log 2) (1 / 2) 1
      (by norm_num) (δ / 2) (half_pos hδ)] with N hshortN hN hcentre
  intro heven β hβ hβ8 P
  have hN2 : 2 ≤ N := by omega
  have hw := (attachment_gates hN2 hβ hβ8).2.2
  let T := physicalModuli N β P
  let S := T.filter (fun q => q ≤ panModulusCutoff N B)
  let R := physicalRho N β P
  have hsub : S ⊆ Finset.Icc 1 (panModulusCutoff N B) := by
    intro q hq
    obtain ⟨hqT, hle⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨(physicalModuli_data P hw hqT).1, hle⟩
  have hpaid := (abs_le.mp (hshortN S hsub
    (fun q hq => (physicalModuli_data P hw (Finset.mem_filter.mp hq).1).2.2) R
    (fun q hq => physicalRho_abs_le_one P hw (Finset.mem_filter.mp hq).1))).1
  have hctr := (centre_cost_sublinear hN heven T).trans (by simpa only [pow_one] using hcentre)
  have hsum := Finset.sum_filter_add_sum_filter_not (s := T)
    (p := fun q => q ≤ panModulusCutoff N B) (f := fun q => R q * prefixAPError N q)
  have hsplit : (∑ q ∈ T, R q * prefixAPError N q) =
      (∑ q ∈ S, R q * prefixAPError N q) + classicalComplement B N β P := by
    simpa only [S, T, R, classicalComplement, not_le] using hsum.symm
  have hlo := lower_at_prime_prefix hN2 hβ hβ8 P
  change mainSum N β P + (∑ q ∈ T, R q * prefixAPError N q) -
    (∑ q ∈ T, chenCentrePrimeAPCount N N q) ≤ _ at hlo
  rw [hsplit] at hlo
  linarith only [hlo, hpaid, hctr]

/-- The projected U5 lower bound and the classical payment share the same
attachment parameter and every actual retention policy. -/
theorem eventually_originalU5_projected_lower_classical_paid
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ β : ℝ, 0 < β → β < 1 / 8 → β < b →
      ∀ᶠ N : ℕ in atTop, Even N → ∀ P : (ℕ × ℕ) → List ℕ → Bool,
        fullProjectedMainSum N P - projectionReserve N η +
          classicalComplement B N β P - δ * singularNormalization N ≤ currentChenUpsilon5 N := by
  obtain ⟨b, hb, hproj⟩ := projection_for_every_small_beta hη
  obtain ⟨B, hB, hpaid⟩ := eventually_originalU5_lower_classical_paid δ hδ
  refine ⟨b, hb, B, hB, ?_⟩
  intro β hβ hβ8 hβb
  filter_upwards [hproj β hβ hβ8 hβb, hpaid] with N hp hN
  intro heven P
  linarith only [hp heven P, hN heven β hβ hβ8 P]

end

end ImbalancedChen.P5OriginalU5CausalFinite

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open Filter
open scoped Classical BigOperators
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

/-- Public reuse of the existing classical payment, with its literal
total-prime-prefix centre exposed. The proof and uniformity of the
private supplier above are unchanged. -/
theorem eventually_totalPi_short_paid (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (panModulusCutoff N B) →
        (∀ q ∈ S, q.Coprime N) → ∀ R : ℕ → ℝ, (∀ q ∈ S, |R q| ≤ 1) →
        |∑ q ∈ S, R q * (chenPrimeAPCount N N q -
          ((chenPrimePrefix N).card : ℝ) / (Nat.totient q : ℝ))| ≤
            δ * singularNormalization N := by
  simpa only [prefixAPError, chenQuotientPrimeAPError] using
    eventually_prefixAP_short_paid δ hδ

end

end ImbalancedChen.P5OriginalU5CausalFinite
