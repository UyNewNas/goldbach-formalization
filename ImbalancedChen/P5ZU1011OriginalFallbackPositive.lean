import ImbalancedChen.P5ZU1011OriginalSixteenJointNearCapCompiler
import ImbalancedChen.P5U6ManuscriptSwitchedPositive

/-! Positive switched counts on the actual zero-tag U10/U11 rows. -/

namespace ImbalancedChen.P5Z.U1011OriginalFallback

noncomputable section

open Finset Filter LiLiuPrereqBuchstab
open scoped Classical BigOperators
open P5U1011JointOverlap (jointSelector)
open U1011OriginalSixteenArithmeticProducts (Four fullPrefix slots coordinates slots_prime fullPrefix_eq_multiplier)
open U1011OriginalSixteenArithmeticEligibility (slot_rpow)
open U1011OriginalFifteenJointNativeRows (joint_coordinates_cube)
open U1011OriginalSixteenJointNearCapCompiler (fallbackTuples)
open P5U6CausalLevelGeometry (manuscript_marked_word_rank_product_sum)

theorem fallback_subset_joint (n N : ℕ) (E : ℕ × ℕ → Prop) :
    fallbackTuples n N E ⊆ jointSelector N E := Finset.filter_subset _ _

/-- The unsifted switched receiver cofactors at the original second
prime cutoff. The strict product condition retains the original range. -/
def cofactors (N : ℕ) (t : Four) : Finset ℕ :=
  (roughNumbers ((N : ℝ) / (fullPrefix t : ℝ)) (t.1.2 : ℝ)).filter
    (fun r => fullPrefix t * r < N)

abbrev Label := Σ _ : Four, ℕ

def labels (n N : ℕ) (E : ℕ × ℕ → Prop) : Finset Label :=
  (fallbackTuples n N E).sigma (cofactors N)

private def primeWord (j : Label) : List ℕ :=
  j.1.1.1 :: j.1.1.2 :: j.1.2.1 :: j.1.2.2 :: j.2.primeFactorsList

private theorem primeWord_prod (t : Four) {r : ℕ} (hr : 0 < r) :
    (primeWord ⟨t, r⟩).prod = fullPrefix t * r := by
  simp only [primeWord, List.prod_cons, Nat.prod_primeFactorsList hr.ne', fullPrefix_eq_multiplier,
    P5U10OriginalMean.multiplier, mul_assoc]

private theorem slots_bounds {n N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop} {t : Four}
    (ht : t ∈ fallbackTuples n N E) (i : Fin 4) :
    (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (slots t i : ℝ) ∧
      (slots t i : ℝ) ≤ (N : ℝ) ^ (59 / 250 : ℝ) := by
  have h := (mem_logPrimeBox.mp (joint_coordinates_cube hN (fallback_subset_joint n N E ht))) i
  rw [← slot_rpow hN (fallback_subset_joint n N E ht) i]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le)
      (by simpa [U1011OriginalFifteenNativeGridCells.lower, Rat.cast_div] using h.1),
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le)
      (by simpa [U1011OriginalFifteenNativeGridCells.upper, Rat.cast_div] using h.2.le)⟩

private theorem label_admitted {n N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop} {j : Label}
    (hj : j ∈ labels n N E) :
    (primeWord j).prod < N ∧ (∀ p ∈ primeWord j, p.Prime ∧ (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (p : ℝ)) ∧
      (primeWord j).length ≤ 11 := by
  obtain ⟨t, r⟩ := j
  obtain ⟨ht, hr⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hrR, hrN⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr0, _, hrough⟩ := mem_roughNumbers.mp hrR
  have ht' := fallback_subset_joint n N E ht
  have hq (i : Fin 4) : (slots t i).Prime ∧ (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (slots t i : ℝ) :=
    ⟨slots_prime ht' i, (slots_bounds hN ht i).1⟩
  have hsize : (primeWord ⟨t, r⟩).prod < N := (primeWord_prod t hr0).symm ▸ hrN
  have hslots : ∀ p ∈ primeWord ⟨t, r⟩, p.Prime ∧ (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    simp only [primeWord, List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hp
    · exact hq 3
    · exact hq 2
    · exact hq 1
    · exact hq 0
    · have hP := Nat.prime_of_mem_primeFactorsList hp
      exact ⟨hP, (slots_bounds hN ht 2).1.trans (hrough p hP (Nat.dvd_of_mem_primeFactorsList hp))⟩
  have hlen := P2MarkedSourceRankCore.list_length_le_floor_inv (by exact_mod_cast hN)
    (by norm_num : (0 : ℝ) < 417 / 5000) (primeWord ⟨t, r⟩)
    (fun p hp => (hslots p hp).2) (by exact_mod_cast hsize.le)
  have hfloor : ⌊(417 / 5000 : ℝ)⁻¹⌋₊ < 12 :=
    (Nat.floor_lt (by positivity)).mpr (by norm_num)
  exact ⟨hsize, hslots, by omega⟩

private theorem primeWord_injOn (n N : ℕ) (E : ℕ × ℕ → Prop) :
    Set.InjOn primeWord (labels n N E : Set Label) := by
  rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, r⟩ hj ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, r'⟩ hj' h
  obtain ⟨_, hr⟩ := Finset.mem_sigma.mp hj
  obtain ⟨_, hr'⟩ := Finset.mem_sigma.mp hj'
  change a :: b :: c :: d :: r.primeFactorsList = a' :: b' :: c' :: d' :: r'.primeFactorsList at h
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, htail⟩ := h
  have hd := (mem_roughNumbers.mp (Finset.mem_filter.mp hr).1).1
  have hd' := (mem_roughNumbers.mp (Finset.mem_filter.mp hr').1).1
  have heq := congrArg List.prod htail
  rw [Nat.prod_primeFactorsList hd.ne', Nat.prod_primeFactorsList hd'.ne'] at heq
  change r = r' at heq
  subst r'
  rfl

/-- The zero-tag weight preserves all four marked positions and the
ordered prime factorization of the actual receiver cofactor. -/
def rankWeight (n N : ℕ) (E : ℕ × ℕ → Prop) (k : ℕ) (u : Fin k → Fin (N + 1)) : ℝ :=
  if ∃ j ∈ labels n N E, primeWord j = List.ofFn (fun i => (u i).val) then 1 else 0

theorem rank_support {n N k : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop} {u : Fin k → Fin (N + 1)}
    (hu : rankWeight n N E k u ≠ 0) :
    rankWeight n N E k u = 1 ∧ Part3.labelledProduct u < N ∧
    (∀ i, (u i).val.Prime ∧ (N : ℝ) ^ (417 / 5000 : ℝ) ≤ ((u i).val : ℝ)) ∧ k ≤ 11 := by
  unfold rankWeight at hu ⊢
  split_ifs with h
  · obtain ⟨j, hj, hword⟩ := h
    obtain ⟨hprod, hprime, hk⟩ := label_admitted hN hj
    rw [hword, List.prod_ofFn] at hprod
    rw [hword, List.length_ofFn] at hk
    exact ⟨rfl, hprod, fun i => hprime _ (hword.symm ▸ List.mem_ofFn.mpr ⟨i, rfl⟩), hk⟩
  · exact (hu (if_neg h)).elim

theorem rank_product_sum (n : ℕ) {N : ℕ} (hN : 1 < N) (E : ℕ × ℕ → Prop) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range 12, ∑ u ∈ Part3.labelledPrimeTuples k N,
      rankWeight n N E k u * F (Part3.labelledProduct u)) =
      ∑ t ∈ fallbackTuples n N E, ∑ r ∈ cofactors N t, F (fullPrefix t * r) := by
  have hrank (k : ℕ) :
      (∑ u ∈ Part3.labelledPrimeTuples k N, rankWeight n N E k u * F (Part3.labelledProduct u)) =
        ∑ j ∈ (labels n N E).filter (fun j => (primeWord j).length = k), F (primeWord j).prod :=
    manuscript_marked_word_rank_product_sum _ primeWord F
      (fun _ hj => (label_admitted hN hj).1)
      (fun _ hj p hp => ((label_admitted hN hj).2.1 p hp).1)
      (primeWord_injOn n N E)
  simp only [hrank]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ hj => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (label_admitted hN hj).2.2))]
  simp only [labels, Finset.sum_sigma]
  exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun r hr =>
    congrArg F (primeWord_prod t (mem_roughNumbers.mp (Finset.mem_filter.mp hr).1).1)))

theorem fallback_count_le_product (n : ℕ) {N : ℕ} (hN : 1 < N) (E : ℕ × ℕ → Prop) :
    (∑ t ∈ fallbackTuples n N E, U11Adaptive.weight N t) ≤
      ∑ k ∈ Finset.range 12, ∑ u ∈ Part3.labelledPrimeTuples k N,
        rankWeight n N E k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0) := by
  rw [rank_product_sum n hN E (fun m => if (N - m).Prime then (1 : ℝ) else 0)]
  apply Finset.sum_le_sum
  intro t ht
  have hb : 0 < fullPrefix t :=
    Finset.prod_pos (fun i _ => (slots_prime (fallback_subset_joint n N E ht) i).pos)
  have hweight : U11Adaptive.weight N t =
      ((chenSiftedQuotientPrimeSource N (fullPrefix t) (t.1.2 : ℝ)).card : ℝ) := by
    rw [fullPrefix_eq_multiplier]
    rfl
  rw [hweight, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro r hr
  obtain ⟨hsrc, hrough⟩ := Finset.mem_filter.mp hr
  obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hsrc
  obtain ⟨hpc, hd⟩ := mem_chenQuotientPrimeCarrier.mp hp
  obtain ⟨hpN, hpP, _⟩ := mem_chenAdditivePrimeCarrier.mp hpc
  have hmul : fullPrefix t * r = N - p := hpq ▸ Nat.mul_div_cancel' hd
  have hr0 : 0 < r := (chenQuotientPrimeSource_data hsrc).1
  have hrN : fullPrefix t * r < N := hmul.symm ▸ Nat.sub_lt (by omega) hpP.pos
  have hrX : (r : ℝ) ≤ N / (fullPrefix t : ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr
    rw [mul_comm, ← Nat.cast_mul]
    exact_mod_cast hrN.le
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨mem_roughNumbers.mpr ⟨hr0, hrX, hrough⟩, hrN⟩,
    by rwa [hmul, show N - (N - p) = p by omega]⟩

/-- The unsifted mass of the exact fallback receiver labels. -/
def mass (n N : ℕ) (E : ℕ × ℕ → Prop) : ℝ :=
  ∑ t ∈ fallbackTuples n N E, ((cofactors N t).card : ℝ)

/-- The signed PP input for exactly the fallback labels. -/
def signedAP (n N : ℕ) (E : ℕ × ℕ → Prop) (Q : Finset ℕ) (rho : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range 12, Part3.primeProductSignedError k N N Q rho (rankWeight n N E k)

/-- The actual zero-tag count uses the original compact upper sieve.
Small outputs and coprimality costs are paid before invoking the two
physical inputs. -/
theorem eventually_count_le_compact_upper {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384)
    (hp : 0 < precision) (hreserve : precision ≤ 2 * e) (n : ℕ) (E : ℕ × ℕ → Prop)
    (epsilon : ℝ) (heps : 0 < epsilon) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ fallbackTuples n N E, U11Adaptive.weight N t) ≤
      mass n N E * physicalDensitySum (Q N) (rho N) + signedAP n N E (Q N) (rho N) +
        epsilon * singularNormalization N := by
  intro policy Q rho
  let d := epsilon / 12
  have hd : 0 < d := by positivity
  have hW (k N : ℕ) (u : Fin k → Fin (N + 1)) : 0 ≤ rankWeight n N E k u ∧ rankWeight n N E k u ≤ 1 := by
    unfold rankWeight
    split_ifs <;> norm_num
  have haux := (eventually_all_finset (Finset.range 12)).mpr (fun k _ =>
    P5U6CausalLevelGeometry.eventually_marked_switch_auxiliary_costs k
      (fun N => rankWeight n N E k) (417 / 5000) d (by norm_num) hd (hW k)
      (fun N hN u hu => ⟨(rank_support hN hu).2.1, (rank_support hN hu).2.2.1⟩))
  filter_upwards [haux, eventually_ge_atTop (4 : ℕ)] with N hauxN hN
  intro _
  have hN1 : 1 < N := by omega
  let T (k : ℕ) := Part3.labelledPrimeTuples k N
  let W (k : ℕ) := rankWeight n N E k
  let A := p5z_activeModuli (Q N) (rho N)
  let z := ⌈(N : ℝ) ^ thirdPrefixRho⌉₊
  obtain ⟨hA, hrho, hmajor⟩ := P5U6CausalLevelGeometry.manuscript_compactUpper_active_scope
    (h := h) (m := m) he hp hreserve hN
  let cop (k : ℕ) := p5z_labelledCoprimeCorrection (T k) Part3.labelledProduct (W k) A (rho N)
  let small (k : ℕ) := p5z_labelledSmallPrimeMass (T k) Part3.labelledProduct (W k) N z
  have hpay : (∑ k ∈ Finset.range 12, (cop k + small k)) ≤ epsilon * singularNormalization N := by
    calc
      _ ≤ ∑ _k ∈ Finset.range 12, d * singularNormalization N :=
        Finset.sum_le_sum (fun k hk =>
          (add_le_add (le_abs_self _) le_rfl).trans (hauxN k hk A (rho N) hA hrho))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, d]; ring
  have hbound (k : ℕ) :
      p5z_labelledPrimeMass (T k) Part3.labelledProduct (W k) N ≤
        p5z_labelledMass (T k) (W k) * physicalDensitySum (Q N) (rho N) + cop k +
        Part3.primeProductSignedError k N N (Q N) (rho N) (W k) + small k := by
    have hf := p5z_labelledPrimeMass_le_distance_main_add_errors (T k) Part3.labelledProduct (W k)
      N z A (rho N) (fun w _ => (hW k N w).1) hmajor
    rw [p5z_active_physicalDensitySum, p5z_labelledDistributionError_eq_primeProductSignedError,
      p5z_active_primeProductSignedError] at hf
    exact hf
  have hcount (k : ℕ) : p5z_labelledPrimeMass (T k) Part3.labelledProduct (W k) N =
      ∑ w ∈ T k, W k w * (if (N - Part3.labelledProduct w).Prime then (1 : ℝ) else 0) := by
    unfold p5z_labelledPrimeMass
    apply Finset.sum_congr rfl
    intro w _
    by_cases hprime : (N - Part3.labelledProduct w).Prime
    · simp [hprime, Nat.sub_pos_iff_lt.mp hprime.pos]
    · simp [hprime]
  have hmass : (∑ k ∈ Finset.range 12, p5z_labelledMass (T k) (W k)) = mass n N E := by
    have hm := rank_product_sum n hN1 E (fun _ => 1)
    simpa only [mul_one, p5z_labelledMass, T, W, mass, Finset.sum_const, nsmul_eq_mul] using hm
  have hc := fallback_count_le_product n hN1 E
  change _ ≤ ∑ k ∈ Finset.range 12, ∑ w ∈ T k,
    W k w * (if (N - Part3.labelledProduct w).Prime then (1 : ℝ) else 0) at hc
  simp_rw [← hcount] at hc
  have hab := Finset.sum_le_sum (s := Finset.range 12) (fun k _ => hbound k)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hmass] at hab
  rw [Finset.sum_add_distrib] at hpay
  unfold signedAP
  linarith only [hab, hpay, hc]


end

end ImbalancedChen.P5Z.U1011OriginalFallback
