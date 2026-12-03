import ImbalancedChen.P5U6ManuscriptCornerMass
import ImbalancedChen.P5zMarkedPrimeFamilyMultiplicity
import ImbalancedChen.RoughSquareException

/-! Exact log-coordinate gates for the original unpaired D5- labels. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve LiLiuPrereqBuchstab
open scoped Classical BigOperators
open P2EnhancedLowerPrimeChildCarriers (physicalPrime residualLevel parentProduct)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

private theorem prime_log_power {N p : ℕ} (hN : 1 < N) (hp : 0 < p) :
    (N : ℝ) ^ physicalPrime N p = p :=
  actualPrimeTupleLog_rpow hN (fun _ : Fin 1 => p) (fun _ => hp) 0

private theorem corner_row_log_iff {N : ℕ} (hN : 1 < N) (t : ℕ × ℕ) :
    t ∈ manuscriptRows N (fun _ => False) ↔
      (t.1.Prime ∧ ¬ t.1 ∣ N) ∧ (t.2.Prime ∧ ¬ t.2 ∣ N) ∧
        currentChenUpsilon6LogCoordinates N t ∈ manuscriptAdoptedDomain := by
  have hp := manuscriptPrimePairs_iff_rows hN ![t.1, t.2]
  change _ ↔ t ∈ manuscriptRows N (fun _ => False) at hp
  rw [← hp, mem_manuscriptPrimePairs_iff hN]
  have hx : actualPrimeTupleLog N ![t.1, t.2] = currentChenUpsilon6LogCoordinates N t := by
    funext i
    fin_cases i <;> rfl
  simp only [hx, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]

private theorem corner_seed_log_iff {N q : ℕ} (hN : 1 < N) {t : ℕ × ℕ}
    (ht : t ∈ manuscriptRows N (fun _ => False)) :
    q ∈ manuscriptWSeedPrimes N t ↔
      q.Prime ∧ q.Coprime ((t.1 * t.2) * N) ∧
        5 / 16 * residual (currentChenUpsilon6LogCoordinates N t) ≤ physicalPrime N q ∧
        physicalPrime N q < a := by
  rw [manuscriptWSeedPrimes_eq_primeWindow hN ht, mem_primeWindow]
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨hp, hc, hlo, hhi⟩
    have hpow := prime_log_power hN hp.pos
    have hlow := (min_le_iff.mp hlo).resolve_left (not_le_of_gt hhi)
    rw [manuscriptPrimeResidualLevel hN ht, ← Real.rpow_mul (zero_lt_one.trans hNr).le, ← hpow] at hlow
    change (q : ℝ) < (N : ℝ) ^ a at hhi
    rw [← hpow] at hhi
    exact ⟨hp, hc, by simpa only [mul_comm] using (Real.rpow_le_rpow_left_iff hNr).mp hlow,
      (Real.rpow_lt_rpow_left_iff hNr).mp hhi⟩
  · rintro ⟨hp, hc, hlo, hhi⟩
    have hpow := prime_log_power hN hp.pos
    refine ⟨hp, hc, ?_, ?_⟩
    · apply (min_le_right _ _).trans
      rw [manuscriptPrimeResidualLevel hN ht, ← Real.rpow_mul (zero_lt_one.trans hNr).le, ← hpow]
      exact (Real.rpow_le_rpow_left_iff hNr).mpr (by simpa only [mul_comm] using hlo)
    · change (q : ℝ) < (N : ℝ) ^ a
      rw [← hpow]
      exact (Real.rpow_lt_rpow_left_iff hNr).mpr hhi

private theorem corner_residual_power {N q : ℕ} (hN : 1 < N) {t : ℕ × ℕ}
    (ht : t ∈ manuscriptRows N (fun _ => False)) (hq : q.Prime) :
    manuscriptPrimeLevel N t / (↑(t.1 * t.2 * q) : ℝ) =
      (N : ℝ) ^ (residual (currentChenUpsilon6LogCoordinates N t) - physicalPrime N q) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Real.rpow_sub hNr, prime_log_power hN hq.pos, ← manuscriptPrimeResidualLevel hN ht]
  simp only [residualLevel, parentProduct, List.prod_cons, List.prod_nil, mul_one, Nat.cast_mul]
  rw [div_div, mul_comm (t.2 : ℝ) (t.1 : ℝ)]

private theorem corner_pair_log_iff {N : ℕ} {t p : ℕ × ℕ} {q : ℕ}
    (hU : 1 < manuscriptPrimeLevel N t / (↑(t.1 * t.2 * q) : ℝ)) :
    p ∈ manuscriptWSeedCornerPairs N t q ↔
      let U := manuscriptPrimeLevel N t / (↑(t.1 * t.2 * q) : ℝ)
      let u := Real.log (p.1 : ℝ) / Real.log U
      let v := Real.log (p.2 : ℝ) / Real.log U
      p.1.Prime ∧ p.2.Prime ∧ 50 / 227 < u ∧ u < v ∧ v < 10 / 29 ∧ 1 ≤ v + 2 * u := by
  let U := manuscriptPrimeLevel N t / (↑(t.1 * t.2 * q) : ℝ)
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hl : 0 < Real.log U := Real.log_pos hU
  constructor
  · intro hp
    obtain ⟨hw, _, _, _⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hw
    exact ⟨(mem_primeWindow.mp h₁).1, (mem_primeWindow.mp h₂).1, manuscriptWSeed_corner_log_domain hp hU⟩
  · rintro ⟨hp, hq, hu, huv, hv, hw⟩
    have hp0 : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp.pos
    have hq0 : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hq.pos
    have hord : p.1 < p.2 := by
      exact_mod_cast (Real.log_lt_log_iff hp0 hq0).mp ((div_lt_div_iff_of_pos_right hl).mp huv)
    have hlo : U ^ (1 / (227 / 50 : ℝ)) < (p.1 : ℝ) := by
      apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hU0 _) hp0).mp
      rw [Real.log_rpow hU0]
      simpa only [one_div_div] using (lt_div_iff₀ hl).mp hu
    have hhi : (p.2 : ℝ) < U ^ (1 / (29 / 10 : ℝ)) := by
      apply (Real.log_lt_log_iff hq0 (Real.rpow_pos_of_pos hU0 _)).mp
      rw [Real.log_rpow hU0]
      simpa only [one_div_div] using (div_lt_iff₀ hl).mp hv
    have hordR : (p.1 : ℝ) < p.2 := by exact_mod_cast hord
    apply Finset.mem_sdiff.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr
        ⟨mem_primeWindow.mpr ⟨hp, Nat.coprime_one_right _, hlo.le, hordR.trans hhi⟩,
          mem_primeWindow.mpr ⟨hq, Nat.coprime_one_right _, (hlo.trans hordR).le, hhi⟩⟩,
        hord, hlo, hlo.trans hordR⟩
    · intro hout
      have htest := ((Finset.mem_filter.mp hout).2).resolve_left (by decide)
      exact (not_lt_of_ge hw) ((manuscriptWSeed_pair_wall_iff hp.pos hq.pos hU).mp htest)

private theorem corner_cofactor_iff {N q r : ℕ} {t p : ℕ × ℕ}
    (hm : 0 < t.1 * t.2 * q * p.1 * p.2) :
    r ∈ manuscriptWSeedCornerCofactors N t q p ↔
      0 < r ∧ t.1 * t.2 * q * p.1 * p.2 * r < N ∧
      (∀ s ∈ r.primeFactorsList, seedCutoff (manuscriptPrimeLevel N t)
        (t.1 * t.2 * q) (227 / 50) ≤ (s : ℝ)) ∧
      Squarefree (p.1 * p.2 * r) ∧ (t.1 * t.2 * q).Coprime (p.1 * p.2 * r) := by
  unfold manuscriptWSeedCornerCofactors
  simp only [Finset.mem_filter, mem_roughNumbers]
  constructor
  · rintro ⟨⟨hpos, _, hr⟩, hlt, hsf, hc⟩
    exact ⟨hpos, hlt, fun s hs => hr s (Nat.prime_of_mem_primeFactorsList hs)
      (Nat.dvd_of_mem_primeFactorsList hs), hsf, hc⟩
  · rintro ⟨hpos, hlt, hr, hsf, hc⟩
    have hfloor : (r : ℝ) ≤ (N : ℝ) / (↑(t.1 * t.2 * q * p.1 * p.2) : ℝ) := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr
      rw [mul_comm, ← Nat.cast_mul]
      exact_mod_cast hlt.le
    exact ⟨⟨hpos, hfloor, fun s hs hd => hr s ((Nat.mem_primeFactorsList hpos.ne').mpr ⟨hs, hd⟩)⟩,
      hlt, hsf, hc⟩

private theorem log_prod_coord {N m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    physicalPrime N (m * n) = physicalPrime N m + physicalPrime N n := by
  simp only [physicalPrime, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne'), add_div]

private theorem log_coord_list_prod (N : ℕ) (l : List ℕ) (h : ∀ p ∈ l, 0 < p) :
    physicalPrime N l.prod = (l.map (physicalPrime N)).sum := by
  induction l with
  | nil => simp [physicalPrime]
  | cons p l ih =>
    have hl : ∀ q ∈ l, 0 < q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons, log_prod_coord (h p (List.mem_cons_self ..)) (List.prod_pos hl),
      List.map_cons, List.sum_cons, ih hl]

/-- The affine tests on the two branches of the original sixth residual.
All coordinates are divided by the same log N. -/
def manuscriptWSeedCornerLogGates (x : Point) (chi u v : ℝ) (suffix : List ℝ) : Prop :=
  let R := min (1 / 2 - x 1 / 2 - x 0) (57 / 64 - 5 / 2 * x 1 - x 0)
  let S := R - chi
  x ∈ currentChenUpsilon6LogRectangle ∧
  2 * a ≤ R ∧ 5 / 16 * R ≤ chi ∧ chi < a ∧
  (50 / 227) * S < u ∧ u < v ∧ v < (10 / 29) * S ∧ S ≤ v + 2 * u ∧
  (∀ y ∈ suffix, (50 / 227) * S ≤ y) ∧
  x 0 + x 1 + chi + u + v + suffix.sum < 1

private theorem corner_slots_log_iff {N q r : ℕ} (hN : 1 < N) {t p : ℕ × ℕ}
    (ht : t ∈ manuscriptRows N (fun _ => False)) (hq : q ∈ manuscriptWSeedPrimes N t)
    (hr : 0 < r) :
    p ∈ manuscriptWSeedCornerPairs N t q ∧ r ∈ manuscriptWSeedCornerCofactors N t q p ↔
      p.1.Prime ∧ p.2.Prime ∧ Squarefree (p.1 * p.2 * r) ∧
      (t.1 * t.2 * q).Coprime (p.1 * p.2 * r) ∧
      manuscriptWSeedCornerLogGates (currentChenUpsilon6LogCoordinates N t)
        (physicalPrime N q) (physicalPrime N p.1) (physicalPrime N p.2)
        (r.primeFactorsList.map (physicalPrime N)) := by
  let x := currentChenUpsilon6LogCoordinates N t
  let chi := physicalPrime N q
  let U := manuscriptPrimeLevel N t / (↑(t.1 * t.2 * q) : ℝ)
  obtain ⟨ht₁, ht₂, hx⟩ := (corner_row_log_iff hN t).mp ht
  obtain ⟨hq₀, _, hchi₁, hchi₂⟩ := (corner_seed_log_iff hN ht).mp hq
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hR := residual_eq_min_of_sixth (mem_currentChenUpsilon6LogRectangle.mp hx.1).1
    (mem_currentChenUpsilon6LogRectangle.mp hx.1).2.2.1
  have hR0 : 2 * a ≤ residual x := (le_div_iff₀ (by norm_num [a] : 0 < a)).mp hx.2
  let S := residual x - chi
  have hUpow : U = (N : ℝ) ^ S := corner_residual_power hN ht hq₀
  have hS : 0 < S := (Real.rpow_lt_rpow_left_iff hNr).mp (by rw [Real.rpow_zero, ← hUpow]; exact hU)
  have hcoord (s : ℕ) : Real.log (s : ℝ) / Real.log U = physicalPrime N s / S := by
    rw [hUpow, Real.log_rpow (zero_lt_one.trans hNr), physicalPrime, div_div, mul_comm]
  have hpair : p ∈ manuscriptWSeedCornerPairs N t q ↔
      p.1.Prime ∧ p.2.Prime ∧
      (50 / 227) * S < physicalPrime N p.1 ∧ physicalPrime N p.1 < physicalPrime N p.2 ∧
      physicalPrime N p.2 < (10 / 29) * S ∧ S ≤ physicalPrime N p.2 + 2 * physicalPrime N p.1 := by
    rw [corner_pair_log_iff hU]
    change (p.1.Prime ∧ p.2.Prime ∧ 50 / 227 < Real.log (p.1 : ℝ) / Real.log U ∧
      Real.log (p.1 : ℝ) / Real.log U < Real.log (p.2 : ℝ) / Real.log U ∧
      Real.log (p.2 : ℝ) / Real.log U < 10 / 29 ∧
      1 ≤ Real.log (p.2 : ℝ) / Real.log U + 2 * (Real.log (p.1 : ℝ) / Real.log U)) ↔ _
    simp only [hcoord, lt_div_iff₀ hS, div_lt_iff₀ hS, div_mul_cancel₀ _ hS.ne',
      ← mul_div_assoc, ← add_div, le_div_iff₀ hS, one_mul]
  have hrough (s : ℕ) (hs : Nat.Prime s) :
      seedCutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q) (227 / 50) ≤ (s : ℝ) ↔
        (50 / 227) * S ≤ physicalPrime N s := by
    change U ^ (1 / (227 / 50 : ℝ)) ≤ (s : ℝ) ↔ _
    rw [hUpow, ← Real.rpow_mul (zero_lt_one.trans hNr).le, ← prime_log_power hN hs.pos,
      Real.rpow_le_rpow_left_iff hNr]
    rw [mul_comm S]
    norm_num
  have hprod (hp₁ : p.1.Prime) (hp₂ : p.2.Prime) :
      t.1 * t.2 * q * p.1 * p.2 * r < N ↔
        x 0 + x 1 + chi + physicalPrime N p.1 + physicalPrime N p.2 +
          (r.primeFactorsList.map (physicalPrime N)).sum < 1 := by
    have hP : 0 < t.1 * t.2 * q * p.1 * p.2 := Nat.mul_pos (Nat.mul_pos hb hp₁.pos) hp₂.pos
    have hlog := log_coord_list_prod N r.primeFactorsList
      (fun s hs => (Nat.prime_of_mem_primeFactorsList hs).pos)
    rw [Nat.prod_primeFactorsList hr.ne'] at hlog
    have hpow := prime_log_power hN (Nat.mul_pos hP hr)
    have hcast : (t.1 * t.2 * q * p.1 * p.2 * r < N) ↔
        ((t.1 * t.2 * q * p.1 * p.2 * r : ℕ) : ℝ) < N := by exact_mod_cast Iff.rfl
    have hcmp : (N : ℝ) ^ physicalPrime N (t.1 * t.2 * q * p.1 * p.2 * r) < N ↔
        physicalPrime N (t.1 * t.2 * q * p.1 * p.2 * r) < 1 := by
      simpa only [Real.rpow_one] using (Real.rpow_lt_rpow_left_iff hNr :
        (N : ℝ) ^ physicalPrime N (t.1 * t.2 * q * p.1 * p.2 * r) < (N : ℝ) ^ (1 : ℝ) ↔ _)
    rw [hcast, ← hpow, hcmp]
    rw [log_prod_coord hP hr, log_prod_coord (Nat.mul_pos hb hp₁.pos) hp₂.pos,
      log_prod_coord hb hp₁.pos, log_prod_coord (Nat.mul_pos ht₁.1.pos ht₂.1.pos) hq₀.pos,
      log_prod_coord ht₁.1.pos ht₂.1.pos, hlog]
    rfl
  have htail :
      (∀ s ∈ r.primeFactorsList, seedCutoff (manuscriptPrimeLevel N t)
        (t.1 * t.2 * q) (227 / 50) ≤ (s : ℝ)) ↔
        ∀ y ∈ r.primeFactorsList.map (physicalPrime N), (50 / 227) * S ≤ y := by
    constructor
    · intro hs y hy
      obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hy
      exact (hrough s (Nat.prime_of_mem_primeFactorsList hsm)).mp (hs s hsm)
    · intro hy s hs
      exact (hrough s (Nat.prime_of_mem_primeFactorsList hs)).mpr
        (hy _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  unfold manuscriptWSeedCornerLogGates
  rw [← hR]
  constructor
  · rintro ⟨hp, hc⟩
    obtain ⟨hp₁, hp₂, hlo, hord, hhi, hw⟩ := hpair.mp hp
    obtain ⟨_, hlt, hs, hsf, hc⟩ :=
      (corner_cofactor_iff (Nat.mul_pos (Nat.mul_pos hb hp₁.pos) hp₂.pos)).mp hc
    exact ⟨hp₁, hp₂, hsf, hc, hx.1, hR0, hchi₁, hchi₂, hlo, hord, hhi, hw,
      htail.mp hs, (hprod hp₁ hp₂).mp hlt⟩
  · rintro ⟨hp₁, hp₂, hsf, hc, _, _, _, _, hlo, hord, hhi, hw, hs, hlt⟩
    exact ⟨hpair.mpr ⟨hp₁, hp₂, hlo, hord, hhi, hw⟩,
      (corner_cofactor_iff (Nat.mul_pos (Nat.mul_pos hb hp₁.pos) hp₂.pos)).mpr
        ⟨hr, (hprod hp₁ hp₂).mpr hlt, htail.mpr hs, hsf, hc⟩⟩

/-- Exact dictionary for the labels of the unpaired corner. The complete
product wall and the switching equality are kept in the log gates. -/
theorem mem_manuscriptWSeedCornerLabels_log_iff {N q r : ℕ} (hN : 1 < N) {t p : ℕ × ℕ} :
    (⟨t, q, p, r⟩ : ManuscriptWSeedCornerLabel) ∈ manuscriptWSeedCornerLabels N (fun _ => False) ↔
      (t.1.Prime ∧ ¬ t.1 ∣ N) ∧ (t.2.Prime ∧ ¬ t.2 ∣ N) ∧
      q.Prime ∧ q.Coprime ((t.1 * t.2) * N) ∧
      p.1.Prime ∧ p.2.Prime ∧ 0 < r ∧ Squarefree (p.1 * p.2 * r) ∧
      (t.1 * t.2 * q).Coprime (p.1 * p.2 * r) ∧
      manuscriptWSeedCornerLogGates (currentChenUpsilon6LogCoordinates N t)
        (physicalPrime N q) (physicalPrime N p.1) (physicalPrime N p.2)
        (r.primeFactorsList.map (physicalPrime N)) := by
  constructor
  · intro h
    obtain ⟨ht, hrest⟩ := Finset.mem_sigma.mp h
    obtain ⟨hq, hrest⟩ := Finset.mem_sigma.mp hrest
    obtain ⟨hp, hc⟩ := Finset.mem_sigma.mp hrest
    obtain ⟨ht₁, ht₂, _⟩ := (corner_row_log_iff hN t).mp ht
    obtain ⟨hq₀, hqc, _, _⟩ := (corner_seed_log_iff hN ht).mp hq
    have hr := (mem_roughNumbers.mp (Finset.mem_filter.mp hc).1).1
    obtain ⟨hp₁, hp₂, hsf, hcop, hg⟩ := (corner_slots_log_iff hN ht hq hr).mp ⟨hp, hc⟩
    exact ⟨ht₁, ht₂, hq₀, hqc, hp₁, hp₂, hr, hsf, hcop, hg⟩
  · rintro ⟨ht₁, ht₂, hq₀, hqc, hp₁, hp₂, hr, hsf, hcop, hg⟩
    have hbox := hg.1
    obtain ⟨hu, _, hv, _⟩ := mem_currentChenUpsilon6LogRectangle.mp hbox
    have hR := residual_eq_min_of_sixth hu hv
    have hgate : 2 ≤ argument (currentChenUpsilon6LogCoordinates N t) := by
      apply (le_div_iff₀ (by norm_num [a] : 0 < a)).mpr
      rw [hR]
      exact hg.2.1
    have ht := (corner_row_log_iff hN t).mpr ⟨ht₁, ht₂, hbox, hgate⟩
    have hq := (corner_seed_log_iff hN ht).mpr
      ⟨hq₀, hqc, hR.symm ▸ hg.2.2.1, hg.2.2.2.1⟩
    obtain ⟨hp, hc⟩ := (corner_slots_log_iff hN ht hq hr).mpr ⟨hp₁, hp₂, hsf, hcop, hg⟩
    exact Finset.mem_sigma.mpr ⟨ht, Finset.mem_sigma.mpr ⟨hq, Finset.mem_sigma.mpr ⟨hp, hc⟩⟩⟩

private theorem squarefree_prod_iff_distinct {l : List ℕ} (hp : ∀ p ∈ l, Nat.Prime p) :
    Squarefree l.prod ↔ l.Nodup := by
  have hpos := List.prod_pos (fun p h => (hp p h).pos)
  exact (Nat.squarefree_iff_nodup_primeFactorsList hpos.ne').trans
    (Nat.primeFactorsList_unique rfl hp).nodup_iff.symm

/-- The literal fixed-rank source has fixed logarithmic geometry and a
target exclusion on the first three slots. Cleanliness is distinctness
of the labelled primes, and the suffix is in its canonical order. -/
theorem manuscriptWSeedCornerRankWeight_eq_log_gates {N k : ℕ} (hN : 1 < N)
    {w : Fin k → Fin (N + 1)} (hw : w ∈ Part3.labelledPrimeTuples k N) :
    manuscriptWSeedCornerRankWeight N (fun _ => False) k w =
      if ∃ (t : ℕ × ℕ) (q : ℕ) (p : ℕ × ℕ) (l : List ℕ),
        List.ofFn (fun i => (w i).val) = [t.1, t.2, q, p.1, p.2] ++ l ∧
        l.SortedLE ∧ (List.ofFn (fun i => (w i).val)).Nodup ∧
        (t.1 * t.2 * q).Coprime N ∧
        manuscriptWSeedCornerLogGates (currentChenUpsilon6LogCoordinates N t)
          (physicalPrime N q) (physicalPrime N p.1) (physicalPrime N p.2) (l.map (physicalPrime N))
      then 1 else 0 := by
  let v := List.ofFn (fun i => (w i).val)
  have hprime (p : ℕ) (hp : p ∈ v) : p.Prime := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (Finset.mem_filter.mp hw).2 i
  change (if ∃ j ∈ manuscriptWSeedCornerLabels N (fun _ => False),
      manuscriptWSeedCornerWord j.1 j.2.1 j.2.2.1 j.2.2.2 = v then 1 else 0) = _
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨t, q, p, r⟩, hj, heq⟩
    change [t.1, t.2, q, p.1, p.2] ++ r.primeFactorsList = v at heq
    obtain ⟨⟨ht₁, ht₁N⟩, ⟨ht₂, ht₂N⟩, hq, hqc, _, _, hr, hsf, hc, hg⟩ :=
      (mem_manuscriptWSeedCornerLabels_log_iff hN).mp hj
    have hbox := mem_currentChenUpsilon6LogRectangle.mp hg.1
    have hlt : physicalPrime N t.1 < physicalPrime N t.2 := hbox.2.1.trans_le hbox.2.2.1
    have htne : t.1 ≠ t.2 := by
      intro h
      rw [h] at hlt
      exact (lt_irrefl _ hlt)
    obtain ⟨hqB, hqN⟩ := Nat.coprime_mul_iff_right.mp hqc
    have hB : Squarefree (t.1 * t.2 * q) :=
      (Nat.squarefree_mul hqB.symm).mpr
        ⟨(Nat.squarefree_mul ((Nat.coprime_primes ht₁ ht₂).mpr htne)).mpr
          ⟨ht₁.squarefree, ht₂.squarefree⟩, hq.squarefree⟩
    have hsf' := (Nat.squarefree_mul hc).mpr ⟨hB, hsf⟩
    have hvs : v.prod = (t.1 * t.2 * q) * (p.1 * p.2 * r) := by
      rw [← heq]
      simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        Nat.prod_primeFactorsList hr.ne', mul_assoc]
    exact ⟨t, q, p, r.primeFactorsList, heq.symm, Nat.primeFactorsList_sorted r,
      (squarefree_prod_iff_distinct hprime).mp (hvs.symm ▸ hsf'),
      (Nat.coprime_mul_iff_left.mpr
        ⟨Nat.coprime_mul_iff_left.mpr ⟨ht₁.coprime_iff_not_dvd.mpr ht₁N, ht₂.coprime_iff_not_dvd.mpr ht₂N⟩,
          hqN⟩), hg⟩
  · rintro ⟨t, q, p, l, heq, hsort, hnd, hBN, hg⟩
    change v = [t.1, t.2, q, p.1, p.2] ++ l at heq
    have hslots : ∀ s ∈ [t.1, t.2, q, p.1, p.2] ++ l, Nat.Prime s :=
      fun s hs => hprime s (heq.symm ▸ hs)
    have ht₁ := hslots t.1 (by simp)
    have ht₂ := hslots t.2 (by simp)
    have hq := hslots q (by simp)
    have hp₁ := hslots p.1 (by simp)
    have hp₂ := hslots p.2 (by simp)
    have hl (s : ℕ) (hs : s ∈ l) := hslots s (List.mem_append_right _ hs)
    have hr := List.prod_pos (fun s hs => (hl s hs).pos)
    have hlr : l = l.prod.primeFactorsList :=
      (Nat.primeFactorsList_unique rfl hl).eq_of_sortedLE hsort (Nat.primeFactorsList_sorted _)
    have hvs : v.prod = (t.1 * t.2 * q) * (p.1 * p.2 * l.prod) := by
      rw [heq]
      simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    have hsf := (squarefree_prod_iff_distinct hprime).mpr hnd
    rw [hvs] at hsf
    obtain ⟨hc, hB, hs⟩ := Nat.squarefree_mul_iff.mp hsf
    obtain ⟨h₁₂N, hqN⟩ := Nat.coprime_mul_iff_left.mp hBN
    obtain ⟨ht₁N, ht₂N⟩ := Nat.coprime_mul_iff_left.mp h₁₂N
    refine ⟨⟨t, q, p, l.prod⟩, (mem_manuscriptWSeedCornerLabels_log_iff hN).mpr ?_, ?_⟩
    · exact ⟨⟨ht₁, ht₁.coprime_iff_not_dvd.mp ht₁N⟩, ⟨ht₂, ht₂.coprime_iff_not_dvd.mp ht₂N⟩,
        hq, Nat.coprime_mul_iff_right.mpr ⟨(Nat.squarefree_mul_iff.mp hB).1.symm, hqN⟩,
        hp₁, hp₂, hr, hs, hc, hlr ▸ hg⟩
    · simpa only [manuscriptWSeedCornerWord, ← hlr] using heq.symm

private theorem corner_geometric_word_bounds {N q : ℕ} (hN : 1 < N) {t p : ℕ × ℕ} {l : List ℕ}
    (hg : manuscriptWSeedCornerLogGates (currentChenUpsilon6LogCoordinates N t)
      (physicalPrime N q) (physicalPrime N p.1) (physicalPrime N p.2) (l.map (physicalPrime N)))
    (hp : ∀ s ∈ [t.1, t.2, q, p.1, p.2] ++ l, Nat.Prime s) :
    let w := [t.1, t.2, q, p.1, p.2] ++ l
    w.prod < N ∧
      (∀ s ∈ w, (N : ℝ) ^ (a / (227 / 50)) ≤ (s : ℝ)) ∧
      ∀ s : ℕ, s = t.1 ∨ s = t.2 ∨ s = q → (N : ℝ) ^ (a / 2) ≤ (s : ℝ) := by
  let w := [t.1, t.2, q, p.1, p.2] ++ l
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hx, hR, hchi, hchia, hu, huv, _, _, htail, hprod⟩ := hg
  obtain ⟨ht₁, _, ht₂, _⟩ := mem_currentChenUpsilon6LogRectangle.mp hx
  have ht₁log : a ≤ physicalPrime N t.1 := ht₁
  have ht₂log : h ≤ physicalPrime N t.2 := ht₂
  have hqlog : a / 2 ≤ physicalPrime N q := by
    linarith only [hchi, hR, (by norm_num [a] : 0 < a)]
  have hprefix (s : ℕ) (hs : s = t.1 ∨ s = t.2 ∨ s = q) : a / 2 ≤ physicalPrime N s := by
    rcases hs with rfl | rfl | rfl
    · linarith only [ht₁log, (by norm_num [a] : 0 < a)]
    · exact (by norm_num [a, h] : a / 2 ≤ h).trans ht₂log
    · exact hqlog
  have hlogprod : physicalPrime N w.prod < 1 := by
    rw [log_coord_list_prod N w (fun s hs => (hp s hs).pos)]
    simp only [w, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    change physicalPrime N t.1 + physicalPrime N t.2 + physicalPrime N q +
      physicalPrime N p.1 + physicalPrime N p.2 + (l.map (physicalPrime N)).sum < 1 at hprod
    linarith only [hprod]
  have hlt := (Real.rpow_lt_rpow_left_iff hNr).mpr hlogprod
  rw [prime_log_power hN (List.prod_pos (fun s hs => (hp s hs).pos)), Real.rpow_one] at hlt
  have hcut : a / (227 / 50) ≤ physicalPrime N p.1 := by linarith only [hR, hchia, hu]
  refine ⟨by exact_mod_cast hlt, ?_, ?_⟩
  · intro s hs
    rw [← prime_log_power hN (hp s hs).pos, Real.rpow_le_rpow_left_iff hNr]
    rcases List.mem_append.mp hs with hs | hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num [a] : a / (227 / 50) ≤ a / 2).trans (hprefix _ (Or.inl rfl))
      · exact (by norm_num [a] : a / (227 / 50) ≤ a / 2).trans (hprefix _ (Or.inr (Or.inl rfl)))
      · exact (by norm_num [a] : a / (227 / 50) ≤ a / 2).trans (hprefix _ (Or.inr (Or.inr rfl)))
      · exact hcut
      · exact hcut.trans huv.le
    · have h := htail _ (List.mem_map_of_mem hs)
      linarith only [hR, hchia, h]
  · intro s hs
    have hmem : s ∈ w := by rcases hs with rfl | rfl | rfl <;> simp [w]
    rw [← prime_log_power hN (hp s hmem).pos, Real.rpow_le_rpow_left_iff hNr]
    exact hprefix s hs

/-- The sharp geometric outer carrier for the positive estimate. Its
conditions are independent of the eventual upper-sieve modulus. -/
def manuscriptWSeedCornerGeometricCarrier (N k : ℕ) :
    Finset (Fin k → Fin (N + 1)) :=
  (Part3.labelledPrimeTuples k N).filter fun w =>
    ∃ (t : ℕ × ℕ) (q : ℕ) (p : ℕ × ℕ) (l : List ℕ),
      List.ofFn (fun i => (w i).val) = [t.1, t.2, q, p.1, p.2] ++ l ∧
      l.SortedLE ∧ (List.ofFn (fun i => (w i).val)).Nodup ∧
      manuscriptWSeedCornerLogGates (currentChenUpsilon6LogCoordinates N t)
        (physicalPrime N q) (physicalPrime N p.1) (physicalPrime N p.2) (l.map (physicalPrime N))

/-- All geometric outer words retain the same product bound, positive
slot powers and absolute rank bound as the original source. -/
theorem manuscriptWSeedCornerGeometricCarrier_support {N k : ℕ} (hN : 1 < N)
    {w : Fin k → Fin (N + 1)} (hw : w ∈ manuscriptWSeedCornerGeometricCarrier N k) :
    Part3.labelledProduct w < N ∧
      (∀ i, (N : ℝ) ^ (a / (227 / 50)) ≤ ((w i).val : ℝ)) ∧
      k ≤ ⌊(a / (227 / 50))⁻¹⌋₊ := by
  obtain ⟨hwT, t, q, p, l, heq, _, _, hg⟩ := Finset.mem_filter.mp hw
  let v := List.ofFn (fun i => (w i).val)
  have hslots (s : ℕ) (hs : s ∈ v) : s.Prime := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact (Finset.mem_filter.mp hwT).2 i
  change v = _ at heq
  have hprime := fun s hs => hslots s (heq.symm ▸ hs)
  obtain ⟨hlt, hlo, _⟩ := corner_geometric_word_bounds hN hg hprime
  rw [← heq] at hlt hlo
  have hprod : v.prod = Part3.labelledProduct w := List.prod_ofFn
  refine ⟨hprod ▸ hlt, fun i => hlo _ (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
  have hr := P2MarkedSourceRankCore.list_length_le_floor_inv (by exact_mod_cast hN)
    (by norm_num [a]) v hlo (by exact_mod_cast hlt.le)
  simpa only [v, List.length_ofFn] using hr

theorem manuscriptWSeedCornerRankSupport_subset_geometric {N k : ℕ} (hN : 1 < N) :
    ((Part3.labelledPrimeTuples k N).filter fun w =>
      manuscriptWSeedCornerRankWeight N (fun _ => False) k w ≠ 0) ⊆
        manuscriptWSeedCornerGeometricCarrier N k := by
  intro w hw
  obtain ⟨hwT, hwW⟩ := Finset.mem_filter.mp hw
  rw [manuscriptWSeedCornerRankWeight_eq_log_gates hN hwT] at hwW
  split_ifs at hwW with hg
  · obtain ⟨t, q, p, l, heq, ho, hd, _, hg⟩ := hg
    exact Finset.mem_filter.mpr ⟨hwT, t, q, p, l, heq, ho, hd, hg⟩
  · exact (hwW rfl).elim

/-- Counting a set of complete products pays the full fixed-rank label
multiplicity. The target set can be a wall collar or a trim interval. -/
theorem manuscriptCorner_labelled_card_le_of_product_mem {N k : ℕ}
    (S : Finset (Fin k → Fin (N + 1))) (hS : S ⊆ Part3.labelledPrimeTuples k N)
    (M : Finset ℕ) (hm : ∀ w ∈ S, Part3.labelledProduct w ∈ M) :
    S.card ≤ M.card * k ^ k := by
  calc
    _ = ∑ m ∈ M, (S.filter (fun w => Part3.labelledProduct w = m)).card :=
      Finset.card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _m ∈ M, k ^ k :=
      Finset.sum_le_sum (fun m _ => p5z_marked_prime_product_fibre_card_le S hS m)
    _ = _ := by simp

open P2EnhancedSingletonSignedAP (largePrimeDivisors_card_le) in
/-- A large prime shared with the target gives the original product
exception bound even when the offending prime slot varies by word. -/
theorem manuscriptCorner_large_target_divisor_card_le {N k : ℕ} (hN : 1 < N) {eta : ℝ}
    (he : 0 < eta) (S : Finset (Fin k → Fin (N + 1))) (hS : S ⊆ Part3.labelledPrimeTuples k N)
    (hdata : ∀ w ∈ S, Part3.labelledProduct w ≤ N ∧
      ∃ p : ℕ, p.Prime ∧ (N : ℝ) ^ eta ≤ p ∧ p ∣ N ∧ p ∣ Part3.labelledProduct w) :
    (S.card : ℝ) ≤ (k ^ k * ⌊1 / eta⌋₊ : ℕ) * ((N : ℝ) / (N : ℝ) ^ eta) := by
  let Z := (N : ℝ) ^ eta
  let P := N.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ))
  let M := P.biUnion (positiveMultiplesUpTo N)
  have hNpos : 0 < N := by omega
  have hmaps (w) (hw : w ∈ S) : Part3.labelledProduct w ∈ M := by
    obtain ⟨hNw, p, hp, hlarge, hpN, hdiv⟩ := hdata w hw
    have hpos : 0 < Part3.labelledProduct w :=
      Finset.prod_pos (fun i _ => ((Finset.mem_filter.mp (hS hw)).2 i).pos)
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, hNpos.ne'⟩, hlarge⟩,
        mem_positiveMultiplesUpTo.mpr ⟨hpos, hNw, hdiv⟩⟩
  have hX := manuscriptCorner_labelled_card_le_of_product_mem S hS M hmaps
  have hP := largePrimeDivisors_card_le hN hNpos (le_refl N) he
  have hM : (M.card : ℝ) ≤ (⌊1 / eta⌋₊ : ℕ) * ((N : ℝ) / Z) := by
    calc
      _ ≤ ∑ p ∈ P, ((positiveMultiplesUpTo N p).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : M.card ≤ ∑ p ∈ P, (positiveMultiplesUpTo N p).card)
      _ ≤ ∑ _p ∈ P, (N : ℝ) / Z := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpP, hpZ⟩ := Finset.mem_filter.mp hp
        exact (positiveMultiplesUpTo_card_cast_le N (Nat.prime_of_mem_primeFactors hpP).pos).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by dsimp only [Z]; positivity) hpZ)
      _ = (P.card : ℝ) * ((N : ℝ) / Z) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by dsimp only [Z]; positivity)
  calc
    _ ≤ (M.card : ℝ) * (k ^ k : ℕ) := by exact_mod_cast hX
    _ ≤ ((⌊1 / eta⌋₊ : ℕ) * ((N : ℝ) / Z)) * (k ^ k : ℕ) :=
      mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)
    _ = _ := by
      rw [Nat.cast_mul]
      ring

/-- Removing the three-slot target exclusion enlarges the actual source
by only a fixed-power unsifted mass, with the labelled multiplicities. -/
theorem manuscriptWSeedCornerGeometricCarrier_mass_le {N : ℕ} (hN : 1 < N) (k : ℕ) :
    ((manuscriptWSeedCornerGeometricCarrier N k).card : ℝ) ≤
      (∑ w ∈ Part3.labelledPrimeTuples k N, manuscriptWSeedCornerRankWeight N (fun _ => False) k w) +
        (k ^ k * ⌊1 / (a / 2)⌋₊ : ℕ) * ((N : ℝ) / (N : ℝ) ^ (a / 2)) := by
  let T := Part3.labelledPrimeTuples k N
  let W := manuscriptWSeedCornerRankWeight N (fun _ => False) k
  let G := manuscriptWSeedCornerGeometricCarrier N k
  let A := T.filter (fun w => W w ≠ 0)
  let X := G \ A
  have hA : A ⊆ G := manuscriptWSeedCornerRankSupport_subset_geometric hN
  have hAMass : (A.card : ℝ) = ∑ w ∈ T, W w := by
    calc
      _ = ∑ _w ∈ A, (1 : ℝ) := by simp
      _ = _ := by
        dsimp only [A]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro w _
        by_cases h : W w = 0
        · simp [h]
        · exact (if_pos h).trans (manuscriptWSeed_corner_rank_support hN h).1.symm
  have hdata (w) (hw : w ∈ X) : Part3.labelledProduct w ≤ N ∧
      ∃ s : ℕ, s.Prime ∧ (N : ℝ) ^ (a / 2) ≤ s ∧ s ∣ N ∧ s ∣ Part3.labelledProduct w := by
    obtain ⟨hwG, hwA⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hwT, t, q, p, l, heq, hs, hd, hg⟩ := Finset.mem_filter.mp hwG
    have hcop : ¬ (t.1 * t.2 * q).Coprime N := by
      intro hc
      apply hwA
      apply Finset.mem_filter.mpr
      refine ⟨hwT, ?_⟩
      change manuscriptWSeedCornerRankWeight N (fun _ => False) k w ≠ 0
      rw [manuscriptWSeedCornerRankWeight_eq_log_gates hN hwT,
        if_pos ⟨t, q, p, l, heq, hs, hd, hc, hg⟩]
      exact one_ne_zero
    let v := List.ofFn (fun i => (w i).val)
    have hp (s : ℕ) (hs : s ∈ v) : Nat.Prime s := by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
      exact (Finset.mem_filter.mp hwT).2 i
    have hprefix (s : ℕ) (hs : s = t.1 ∨ s = t.2 ∨ s = q) : s ∈ v := by
      change v = _ at heq
      rw [heq]
      rcases hs with rfl | rfl | rfl <;> simp
    have ht₁ := hp t.1 (hprefix _ (Or.inl rfl))
    have ht₂ := hp t.2 (hprefix _ (Or.inr (Or.inl rfl)))
    have hq := hp q (hprefix _ (Or.inr (Or.inr rfl)))
    have hbad : ∃ s : ℕ, (s = t.1 ∨ s = t.2 ∨ s = q) ∧ s ∣ N := by
      by_contra! h
      exact hcop (Nat.coprime_mul_iff_left.mpr
        ⟨Nat.coprime_mul_iff_left.mpr ⟨ht₁.coprime_iff_not_dvd.mpr (h _ (Or.inl rfl)),
          ht₂.coprime_iff_not_dvd.mpr (h _ (Or.inr (Or.inl rfl)))⟩,
          hq.coprime_iff_not_dvd.mpr (h _ (Or.inr (Or.inr rfl)))⟩)
    obtain ⟨s, hs, hsN⟩ := hbad
    have hsprime := hp s (hprefix s hs)
    change v = _ at heq
    have hprime := fun s hs => hp s (heq.symm ▸ hs)
    obtain ⟨hvN, _, hlarge⟩ := corner_geometric_word_bounds hN hg hprime
    rw [← heq] at hvN
    have hv : v.prod = Part3.labelledProduct w := List.prod_ofFn
    exact ⟨hv ▸ hvN.le, s, hsprime, hlarge s hs, hsN, hv ▸ List.dvd_prod (hprefix s hs)⟩
  have hX := manuscriptCorner_large_target_divisor_card_le hN (by norm_num [a] : 0 < a / 2) X
    (fun w hw => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1) hdata
  have hcard := Finset.card_sdiff_add_card_eq_card hA
  calc
    _ = (A.card : ℝ) + X.card := by exact_mod_cast hcard.symm.trans (Nat.add_comm _ _)
    _ ≤ _ := hAMass ▸ add_le_add le_rfl hX

/-- The exclusion cost is negligible even in the final counting units. -/
theorem eventually_manuscriptWSeedCornerGeometricCarrier_mass_le (k : ℕ)
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ((manuscriptWSeedCornerGeometricCarrier N k).card : ℝ) ≤
      (∑ w ∈ Part3.labelledPrimeTuples k N, manuscriptWSeedCornerRankWeight N (fun _ => False) k w) +
        epsilon * singularNormalization N := by
  let c : ℝ := (k ^ k * ⌊1 / (a / 2)⌋₊ : ℕ)
  have hdecay := eventually_powerLog_le_singularNormalization c (1 - a / 2) 0
    (by norm_num [a]) epsilon heps
  filter_upwards [hdecay, eventually_ge_atTop (2 : ℕ)] with N hpay hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have heq : (N : ℝ) / (N : ℝ) ^ (a / 2) = (N : ℝ) ^ (1 - a / 2) := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
  exact (manuscriptWSeedCornerGeometricCarrier_mass_le (by omega) k).trans
    (add_le_add le_rfl (by rw [heq]; simpa only [pow_zero, mul_one, c] using hpay))

end

end ImbalancedChen.P5U6CausalLevelGeometry
