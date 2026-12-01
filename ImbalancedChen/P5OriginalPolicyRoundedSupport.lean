import ImbalancedChen.P5OriginalStartsRoundedSupport

/-!
F075: lift a proved bound on the SAME policy's raw retained
moduli to its finite-cell rounded coefficient and its actual small-beta rho.

This file changes no accepted provider. The final restored-policy consumer
must supply `hraw` from its proved retained-path/source-cap theorem; these
generic lemmas do not themselves establish that policy-specific premise,
rounding-density payment, or same-rho signed F043 distribution.
-/

namespace ImbalancedChen.P5OriginalStartsCommonBetaCount

noncomputable section
open scoped Classical BigOperators List
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2LowerCanonicalRetainedTrace P2OriginalLowerCompactStartCapConstructor

/-- Equal full labels transfer the logarithmic sum with the positive
presieve factor. This uses the public half-open-bin theorem directly and
does not need either private rank/displacement helper of RoundedSupport. -/
theorem same_label_coordinate_sum_le_mul
    (N : ℕ) (alpha tau : ℝ) (ha : 0 < alpha) (htau : 0 < tau)
    (xs ys : List ℕ)
    (he : xs.map (primeLabel N tau) = ys.map (primeLabel N tau))
    (hlower : ∀ p ∈ ys, alpha ≤ coordinate N p) :
    (xs.map (coordinate N)).sum ≤
      (1 + tau / alpha) * (ys.map (coordinate N)).sum := by
  let upper : ℤ → ℝ := fun j => ((j : ℝ) + 1) * tau
  calc
    _ ≤ (xs.map (fun p => upper (primeLabel N tau p))).sum := by
      apply List.sum_le_sum
      intro p _hp
      exact (primeLabel_halfopen N htau p).2.le
    _ = (ys.map (fun p => upper (primeLabel N tau p))).sum := by
      simpa only [List.map_map, Function.comp_def] using
        congrArg (fun zs : List ℤ => (zs.map upper).sum) he
    _ ≤ (ys.map (fun p => (1 + tau / alpha) * coordinate N p)).sum := by
      apply List.sum_le_sum
      intro p hp
      have hlo : (primeLabel N tau p : ℝ) * tau ≤ coordinate N p :=
        (primeLabel_halfopen N htau p).1
      have hscale := mul_le_mul_of_nonneg_left (hlower p hp)
        (div_nonneg htau.le ha.le)
      rw [div_mul_cancel₀ _ ha.ne'] at hscale
      dsimp only [upper]
      nlinarith only [hlo, hscale]
    _ = _ := by rw [List.sum_map_mul_left]

/-- Any actual policy with a proved raw retained-modulus bound has the
corresponding rounded bound, including the outward-rounded negative ANY
cells. The upper sieve cutoff `z` is arbitrary. -/
theorem rounded_rough_modulus_le_of_raw_bound
    (policy : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (cap : ℕ) (alpha z tau kappa : ℝ) (ha : 0 < alpha) (htau : 0 < tau)
    (hraw : ∀ e ∈ rawSupport policy N cap ((N : ℝ) ^ alpha) z,
      (e : ℝ) ≤ (N : ℝ) ^ kappa)
    {d : ℕ}
    (hd : coefficient policy N cap ((N : ℝ) ^ alpha) z tau d ≠ 0) :
    (d : ℝ) ≤ (N : ℝ) ^ (kappa + kappa * tau / alpha) := by
  obtain ⟨hU, e, he, hlabel⟩ := rounded_nonzero_has_retained_witness
    policy N cap ((N : ℝ) ^ alpha) z tau hd
  have heU := rawSupport_subset_universe policy N cap ((N : ℝ) ^ alpha) z he
  obtain ⟨hesub, _⟩ := canonical_subword_of_universe
    N cap ((N : ℝ) ^ alpha) z heU
  have hdpow := physicalWord_power hN d.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
  have hepow := physicalWord_power hN e.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
  rw [Nat.prod_primeFactorsList (universe_squarefree N cap _ _ hU).ne_zero] at hdpow
  rw [Nat.prod_primeFactorsList (universe_squarefree N cap _ _ heU).ne_zero] at hepow
  have hsumE : (physicalWord N e.primeFactorsList).sum ≤ kappa := by
    apply (Real.rpow_le_rpow_left_iff hN).mp
    rw [hepow]
    exact hraw e he
  have hlower : ∀ p ∈ e.primeFactorsList.reverse, alpha ≤ coordinate N p := by
    intro p hp
    have hpU := hesub.subset hp
    apply (Real.rpow_le_rpow_left_iff hN).mp
    rw [coordinate_power hN (mem_roughPrimeUniverse_prime hpU).pos]
    exact mem_roughPrimeUniverse_lower hpU
  have hdisp := same_label_coordinate_sum_le_mul N alpha tau ha htau
    d.primeFactorsList.reverse e.primeFactorsList.reverse hlabel hlower
  change (physicalWord N d.primeFactorsList).sum ≤
    (1 + tau / alpha) * (physicalWord N e.primeFactorsList).sum at hdisp
  have hfactor : 0 ≤ 1 + tau / alpha := by positivity
  have hsumD : (physicalWord N d.primeFactorsList).sum ≤
      kappa + kappa * tau / alpha := by
    calc
      _ ≤ (1 + tau / alpha) * kappa :=
        hdisp.trans (mul_le_mul_of_nonneg_left hsumE hfactor)
      _ = _ := by ring
  rw [← hdpow]
  exact Real.rpow_le_rpow_of_exponent_le hN.le hsumD

/-- The SAME rounded physical rho has the full modulus bound, with the
strict level of its active small Rosser factor included. No raw-rho
replacement or unproved equality between raw and rounded rho is used. -/
theorem rounded_physical_modulus_lt_of_raw_bound
    (policy : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (cap : ℕ) (alpha z tau beta kappa : ℝ) (ha : 0 < alpha) (htau : 0 < tau)
    (hraw : ∀ e ∈ rawSupport policy N cap ((N : ℝ) ^ alpha) z,
      (e : ℝ) ≤ (N : ℝ) ^ kappa)
    {q : ℕ}
    (hq : P2LowerFiniteCellBetaCompiler.rho policy N cap
      ((N : ℝ) ^ alpha) z tau ((N : ℝ) ^ beta) q ≠ 0) :
    (q : ℝ) < (N : ℝ) ^ (kappa + kappa * tau / alpha + beta) := by
  let z0 := (N : ℝ) ^ alpha
  let L := (N : ℝ) ^ beta
  change P2LowerFiniteCellBetaCompiler.rho policy N cap z0 z tau L q ≠ 0 at hq
  have hmem : q ∈ P2LowerFiniteCellBetaCompiler.support N cap z0 z := by
    by_contra hn
    exact hq (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hn)
  obtain ⟨⟨s, d⟩, hsd, rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨hs, hd⟩ := Finset.mem_product.mp hsd
  rw [P2LowerFiniteCellBetaCompiler.rho_at_product policy N cap z0 z tau L hs hd] at hq
  have hrough : coefficient policy N cap z0 z tau d ≠ 0 :=
    (mul_ne_zero_iff.mp hq).1
  have hsmall : (s : ℝ) < L := by
    have hb := (mul_ne_zero_iff.mp hq).2
    split_ifs at hb
    · exact (actualSmallRosserMinus_active hb).2.1
    · exact (actualSmallRosserPlus_active hb).2.1
  have hdBound := rounded_rough_modulus_le_of_raw_bound policy hN cap
    alpha z tau kappa ha htau hraw hrough
  have hp : 0 < (N : ℝ) ^ (kappa + kappa * tau / alpha) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hN) _
  calc
    ((s * d : ℕ) : ℝ) = (s : ℝ) * (d : ℝ) := Nat.cast_mul _ _
    _ ≤ (s : ℝ) * (N : ℝ) ^ (kappa + kappa * tau / alpha) :=
      mul_le_mul_of_nonneg_left hdBound (Nat.cast_nonneg s)
    _ < L * (N : ℝ) ^ (kappa + kappa * tau / alpha) :=
      mul_lt_mul_of_pos_right hsmall hp
    _ = _ := by
      unfold L
      rw [← Real.rpow_add (zero_lt_one.trans hN)]
      congr 1
      ring

/-- The original common presieve/beta parameters give theta = 299/500
for any policy whose actual raw support satisfies the proved topCap bound.
This specializes the literal rounded rho used in the grouped count. -/
theorem common_rounded_physical_modulus_lt_theta_of_raw_bound
    (policy : List ℕ → Bool) {N : ℕ} (hN : 2 ≤ N)
    (epsilon z tau : ℝ) (he : 0 < epsilon) (heMax : epsilon < 1 / 10000)
    (htau : 0 < tau) (htauMax : tau ≤ ordinaryNu * epsilon ^ 2 / 10000)
    (hraw : ∀ e ∈ rawSupport policy N (commonCap N)
      (commonPresieve epsilon N) z, (e : ℝ) ≤ (N : ℝ) ^ topCap)
    {q : ℕ}
    (hq : P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q ≠ 0) :
    (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ) := by
  have hNr : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNpos : 0 ≤ (N : ℝ) := by positivity
  have hnu : 0 < ordinaryNu := by norm_num [ordinaryNu]
  have ha : 0 < ordinaryNu * epsilon ^ 2 := mul_pos hnu (sq_pos_of_pos he)
  have hpre : commonPresieve epsilon N = (N : ℝ) ^ (ordinaryNu * epsilon ^ 2) := by
    unfold commonPresieve rootLevel
    rw [Real.rpow_mul hNpos]
  have hbeta : commonBetaLevel epsilon N = (N : ℝ) ^ (ordinaryNu * epsilon) := by
    unfold commonBetaLevel rootLevel
    rw [Real.rpow_mul hNpos]
  rw [hpre] at hraw
  rw [hpre, hbeta] at hq
  have hbound := rounded_physical_modulus_lt_of_raw_bound policy hNr (commonCap N)
    (ordinaryNu * epsilon ^ 2) z tau (ordinaryNu * epsilon) topCap ha htau hraw hq
  have hrat : tau / (ordinaryNu * epsilon ^ 2) ≤ 1 / 10000 := by
    apply (div_le_iff₀ ha).mpr
    nlinarith only [htauMax]
  have htop : 0 ≤ topCap := by norm_num [topCap]
  have hdispl := mul_le_mul_of_nonneg_left hrat htop
  have hsmall := mul_lt_mul_of_pos_left heMax hnu
  have htheta : topCap + topCap * tau / (ordinaryNu * epsilon ^ 2) +
      ordinaryNu * epsilon < (299 / 500 : ℝ) := by
    rw [mul_div_assoc]
    norm_num [topCap, ordinaryNu] at hdispl hsmall ⊢
    linarith only [hdispl, hsmall]
  exact hbound.trans ((Real.rpow_lt_rpow_left_iff hNr).mpr htheta)

end
end ImbalancedChen.P5OriginalStartsCommonBetaCount
