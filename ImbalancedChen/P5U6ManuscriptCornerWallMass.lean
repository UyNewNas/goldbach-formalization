import ImbalancedChen.P5U6ManuscriptCornerSmooth
import ImbalancedChen.AffinePrimeWallReserve
import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

/-! Count corner wall strips by projecting along one terminal prime. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter
open scoped Classical BigOperators Topology

private def wallPrefix {k N : ℕ} (w : Fin (k + 1) → Fin (N + 1)) : Fin k → ℕ :=
  fun i => (w i.castSucc).val

/-- On the complete-product plane, eliminate the last log coordinate.
A wall parallel to that plane must be paid in the product variable. -/
def cornerProjectedWall {k : ℕ} (v : Fin (k + 1) → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin k, (v i.castSucc - v (Fin.last k)) • ContinuousLinearMap.proj i

theorem cornerProjectedWall_apply {k : ℕ} (v : Fin (k + 1) → ℝ) (x : Fin k → ℝ) :
    cornerProjectedWall v x = ∑ i : Fin k, (v i.castSucc - v (Fin.last k)) * x i := by
  simp [cornerProjectedWall]

theorem cornerProjectedWall_ne_zero {k : ℕ} {v : Fin (k + 1) → ℝ}
    (h : ∃ i : Fin k, v i.castSucc ≠ v (Fin.last k)) : cornerProjectedWall v ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro hzero
  have he := congrArg (fun L : (Fin k → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) hzero
  rw [cornerProjectedWall_apply, zero_apply] at he
  apply hi
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at he
  simpa only [Pi.single_eq_same, mul_one, sub_eq_zero] using he

private theorem wallPrefix_primeCounting_bound {k N : ℕ} {eta C : ℝ}
    (hN : 1 < N) (heta : 0 < eta) (hC : 0 < C)
    (hpi : ∀ n : ℕ, 2 ≤ n → (Nat.primeCounting n : ℝ) ≤ C * n / Real.log n)
    (S : Finset (Fin (k + 1) → Fin (N + 1)))
    (hS : S ⊆ Part3.labelledPrimeTuples (k + 1) N)
    (hdata : ∀ w ∈ S, Part3.labelledProduct w ≤ N ∧ (N : ℝ) ^ eta ≤ ((w (Fin.last k)).val : ℝ))
    {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime) :
    ((S.filter (fun w => wallPrefix w = p)).card : ℝ) ≤
      (C / eta * ((N : ℝ) / Real.log N)) * ∏ i, 1 / ((p i : ℝ) - 1) := by
  let T := S.filter (fun w => wallPrefix w = p)
  let D := ∏ i, (p i : ℝ)
  let X := (N : ℝ) / D
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlog := Real.log_pos hNr
  have hD : 0 < D := Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (hp i).pos)
  have hX : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) hD.le
  by_cases hT : T = ∅
  · rw [show S.filter (fun w => wallPrefix w = p) = ∅ from hT, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg
      (fun i _ => one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (hp i).one_le))))
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  have hterminal (u) (hu : u ∈ T) : (u (Fin.last k)).val ∈ Nat.primesLE ⌊X⌋₊ := by
    obtain ⟨huS, huP⟩ := Finset.mem_filter.mp hu
    have hpterm := (Finset.mem_filter.mp (hS huS)).2 (Fin.last k)
    have hprod : (Part3.labelledProduct u : ℝ) = D * ((u (Fin.last k)).val : ℝ) := by
      unfold Part3.labelledProduct
      rw [Fin.prod_univ_castSucc, Nat.cast_mul, Nat.cast_prod]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => by
        change (wallPrefix u i : ℝ) = _
        rw [huP])
    have hM : (Part3.labelledProduct u : ℝ) ≤ N := by exact_mod_cast (hdata u huS).1
    rw [hprod, mul_comm D] at hM
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff hX).mpr ((le_div_iff₀ hD).mpr hM), hpterm⟩
  have hinj : Set.InjOn (fun w : Fin (k + 1) → Fin (N + 1) => (w (Fin.last k)).val)
      (T : Set _) := by
    intro u hu v hv heq
    have hprefix : wallPrefix u = wallPrefix v :=
      (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    funext i
    apply Fin.ext
    refine Fin.lastCases heq (fun j => ?_) i
    exact congrFun hprefix j
  have hcnt : T.card ≤ Nat.primeCounting ⌊X⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card_of_injOn _ hterminal hinj
  have hwX := (Nat.mem_primesLE.mp (hterminal w hw)).1
  have hX2 := ((Nat.mem_primesLE.mp (hterminal w hw)).2.two_le).trans hwX
  have hY : (N : ℝ) ^ eta ≤ (⌊X⌋₊ : ℕ) :=
    (hdata w (Finset.mem_filter.mp hw).1).2.trans (Nat.cast_le.mpr hwX)
  have helog : eta * Real.log (N : ℝ) ≤ Real.log (⌊X⌋₊ : ℕ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) hY
    rwa [Real.log_rpow (zero_lt_one.trans hNr)] at h
  have hweight : 1 / D ≤ ∏ i, 1 / ((p i : ℝ) - 1) := by
    dsimp only [D]
    rw [one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod (fun i _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    intro i _
    have hpos : (1 : ℝ) < p i := by exact_mod_cast (hp i).one_lt
    simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hpos) (sub_le_self _ zero_le_one)
  calc
    (T.card : ℝ) ≤ (Nat.primeCounting ⌊X⌋₊ : ℝ) := Nat.cast_le.mpr hcnt
    _ ≤ C * (⌊X⌋₊ : ℕ) / Real.log (⌊X⌋₊ : ℕ) := hpi _ hX2
    _ ≤ C * X / (eta * Real.log (N : ℝ)) := by
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le hX) hC.le)
        ((mul_pos heta hlog).le.trans helog)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hC.le hX) (mul_pos heta hlog) helog)
    _ = (C / eta * ((N : ℝ) / Real.log N)) * (1 / D) := by dsimp only [X]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweight (by positivity)

private theorem completeWall_projects {k N : ℕ} {sigma delta : ℝ}
    (hN : 1 < N) (v : Fin (k + 1) → ℝ) (c : ℝ)
    {w : Fin (k + 1) → Fin (N + 1)}
    (hp : ∀ i, 0 < (w i).val)
    (hsmall : (N : ℝ) ^ (1 - sigma) ≤ (Part3.labelledProduct w : ℝ))
    (hlarge : Part3.labelledProduct w ≤ N)
    (hwall : |(∑ i, v i * actualPrimeTupleLog N (fun i => (w i).val) i) - c| ≤ delta) :
    |cornerProjectedWall v (actualPrimeTupleLog N (wallPrefix w)) - (c - v (Fin.last k))| ≤
      delta + |v (Fin.last k)| * sigma := by
  let x := actualPrimeTupleLog N (fun i => (w i).val)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNpos := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  have hP : 0 < Part3.labelledProduct w := Finset.prod_pos (fun i _ => hp i)
  have hsum : ∑ i, x i = Real.log (Part3.labelledProduct w : ℝ) / Real.log N := by
    simp only [x, actualPrimeTupleLog, ← Finset.sum_div, Part3.labelledProduct, Nat.cast_prod]
    rw [Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hp i) : (0 : ℝ) < (w i).val).ne')]
  have hrad₁ : 1 - sigma ≤ ∑ i, x i := by
    rw [hsum, le_div_iff₀ hlog]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hsmall
    rwa [Real.log_rpow hNpos] at h
  have hrad₂ : ∑ i, x i ≤ 1 := by
    rw [hsum, div_le_one hlog]
    exact Real.log_le_log (Nat.cast_pos.mpr hP) (Nat.cast_le.mpr hlarge)
  have hform : cornerProjectedWall v (actualPrimeTupleLog N (wallPrefix w)) -
      (c - v (Fin.last k)) =
      ((∑ i, v i * x i) - c) - v (Fin.last k) * ((∑ i, x i) - 1) := by
    rw [cornerProjectedWall_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hcoord (i : Fin k) : actualPrimeTupleLog N (wallPrefix w) i = x i.castSucc := rfl
    simp only [hcoord, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hform]
  refine (abs_sub _ _).trans (add_le_add hwall ?_)
  rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hrad₂)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hrad₁]) (abs_nonneg _)

private theorem eventually_power_le_prime_mass (C gamma epsilon : ℝ)
    (hg : 0 < gamma) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (1 - gamma) ≤ epsilon * ((N : ℝ) / Real.log N) := by
  have hdecay : Tendsto (fun N : ℕ => C * (Real.log N / (N : ℝ) ^ gamma)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using (tendsto_nat_log_pow_div_rpow 1 hg).const_mul C
  filter_upwards [hdecay.eventually (gt_mem_nhds heps), eventually_ge_atTop (2 : ℕ)] with N hb hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  have hpower := Real.rpow_pos_of_pos hNpos gamma
  have heq : C * (N : ℝ) ^ (1 - gamma) =
      (C * (Real.log N / (N : ℝ) ^ gamma)) * ((N : ℝ) / Real.log N) := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
    field_simp [hlog.ne', hpower.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right hb.le (by positivity)

/-- A fixed finite family of nonradial log walls costs arbitrarily
little unsifted mass on the scale N/log N. The terminal prime is counted
after projecting, and products far below N and target-divisor tuples
are paid as separate finite-power exceptions. -/
theorem exists_manuscriptCorner_completeWall_mass_le {k r : ℕ} (eta : ℝ) (he : 0 < eta)
    (v : Fin r → Fin (k + 1) → ℝ) (c : Fin r → ℝ)
    (hproper : ∀ j, ∃ i : Fin k, v j i.castSucc ≠ v j (Fin.last k))
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ᶠ N : ℕ in atTop,
      ∀ S : Finset (Fin (k + 1) → Fin (N + 1)), S ⊆ Part3.labelledPrimeTuples (k + 1) N →
      (∀ w ∈ S, Part3.labelledProduct w ≤ N ∧
        (∀ i, (N : ℝ) ^ eta ≤ ((w i).val : ℝ)) ∧
        ∃ j, |(∑ i, v j i * actualPrimeTupleLog N (fun i => (w i).val) i) - c j| ≤ delta) →
      (S.card : ℝ) ≤ epsilon * ((N : ℝ) / Real.log N) := by
  obtain ⟨C, hC, hpi⟩ := AnalyticNumberTheory.PrimeDistribution.primeCounting_upper_bound
  let L := fun j => cornerProjectedWall (v j)
  let b := fun j => c j - v j (Fin.last k)
  let B := 1 + ∑ j, |v j (Fin.last k)|
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have hBc (j : Fin r) : |v j (Fin.last k)| ≤ B :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (v j (Fin.last k))) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  let mu := (epsilon / 3) / (C / eta)
  have hmu : 0 < mu := div_pos (by positivity) (div_pos hC he)
  obtain ⟨delta₀, hd₀, N₀, _, hstrip⟩ := exists_actualPrimeAffineWallStrip_mass_lt he
    (show eta < eta + 1 by linarith) L b (fun j => cornerProjectedWall_ne_zero (hproper j)) mu hmu
  let sigma := min (1 / 2) (delta₀ / (2 * B))
  have hsig : 0 < sigma := lt_min (by norm_num) (div_pos hd₀ (by positivity))
  have hpay (j : Fin r) : delta₀ / 2 + |v j (Fin.last k)| * sigma ≤ delta₀ := by
    have hbudget := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp
      (min_le_right (1 / 2 : ℝ) (delta₀ / (2 * B)))
    have hmul := mul_le_mul_of_nonneg_right (hBc j) hsig.le
    change _ ≤ _
    nlinarith only [hbudget, hmul]
  let K : ℕ := (k + 1) ^ (k + 1)
  let J : ℕ := K * ⌊1 / eta⌋₊
  refine ⟨delta₀ / 2, half_pos hd₀, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop N₀,
    eventually_power_le_prime_mass K sigma (epsilon / 3) hsig (by positivity),
    eventually_power_le_prime_mass J eta (epsilon / 3) he (by positivity)] with N hN hNN hlow hbad
  intro S hS hdata
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  let Y := (N : ℝ) ^ (1 - sigma)
  let Tlo := S.filter (fun w => (Part3.labelledProduct w : ℝ) < Y)
  let Tdiv := S.filter (fun w => ∃ i : Fin k, (wallPrefix w i) ∣ N)
  let T := S.filter (fun w => Y ≤ (Part3.labelledProduct w : ℝ) ∧ ∀ i, ¬wallPrefix w i ∣ N)
  have hcover : S ⊆ (Tlo ∪ Tdiv) ∪ T := by
    intro w hw
    by_cases hlo : (Part3.labelledProduct w : ℝ) < Y
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hw, hlo⟩))))
    · by_cases hd : ∃ i : Fin k, wallPrefix w i ∣ N
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw, hd⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨hw, le_of_not_gt hlo, fun i hi => hd ⟨i, hi⟩⟩))
  have hcard : S.card ≤ Tlo.card + Tdiv.card + T.card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcount_lo : (Tlo.card : ℝ) ≤ (epsilon / 3) * ((N : ℝ) / Real.log N) := by
    have hY := Real.rpow_pos_of_pos (zero_lt_one.trans hNr) (1 - sigma)
    have hn : Tlo.card ≤ ⌊Y⌋₊ * K := by
      have hf (w) (hw : w ∈ Tlo) : Part3.labelledProduct w ∈ Finset.Icc 1 ⌊Y⌋₊ := by
        obtain ⟨hwS, hwY⟩ := Finset.mem_filter.mp hw
        have hp := (Finset.mem_filter.mp (hS hwS)).2
        exact Finset.mem_Icc.mpr ⟨Finset.prod_pos (fun i _ => (hp i).pos),
          (Nat.le_floor_iff hY.le).mpr hwY.le⟩
      simpa only [Nat.card_Icc, add_tsub_cancel_right, K] using
        manuscriptCorner_labelled_card_le_of_product_mem Tlo (fun w hw => hS (Finset.mem_filter.mp hw).1) _ hf
    calc
      _ ≤ ((⌊Y⌋₊ : ℕ) : ℝ) * (K : ℝ) := by exact_mod_cast hn
      _ ≤ Y * (K : ℝ) := mul_le_mul_of_nonneg_right (Nat.floor_le hY.le) (Nat.cast_nonneg _)
      _ = (K : ℝ) * Y := mul_comm _ _
      _ ≤ _ := hlow
  have hcount_div : (Tdiv.card : ℝ) ≤ (epsilon / 3) * ((N : ℝ) / Real.log N) := by
    have hfin := manuscriptCorner_large_target_divisor_card_le hN1 he Tdiv
      (fun w hw => hS (Finset.mem_filter.mp hw).1) (by
        intro w hw
        obtain ⟨hwS, i, hi⟩ := Finset.mem_filter.mp hw
        obtain ⟨hprod, hbig, _⟩ := hdata w hwS
        exact ⟨hprod, wallPrefix w i, (Finset.mem_filter.mp (hS hwS)).2 i.castSucc,
          hbig i.castSucc, hi, Finset.dvd_prod_of_mem _ (Finset.mem_univ i.castSucc)⟩)
    have hpows : (N : ℝ) / (N : ℝ) ^ eta = (N : ℝ) ^ (1 - eta) := by
      rw [Real.rpow_sub (zero_lt_one.trans hNr), Real.rpow_one]
    rw [hpows] at hfin
    exact hfin.trans hbad
  let P := (actualPrimeBoxTuples N (fun _ : Fin k => eta) (fun _ => eta + 1)).filter
    (fun p => actualPrimeTupleLog N p ∈ primeAffineWallStrip L b delta₀)
  have hmaps (w) (hw : w ∈ T) : wallPrefix w ∈ P := by
    obtain ⟨hwS, hwY, hwcop⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwN, hlo, j, hj⟩ := hdata w hwS
    have hp := (Finset.mem_filter.mp (hS hwS)).2
    refine Finset.mem_filter.mpr ⟨mem_actualPrimeBoxTuples_iff.mpr (fun i => ?_), j, ?_⟩
    · have hu : (wallPrefix w i : ℝ) ≤ N := by
        exact_mod_cast Nat.le_of_lt_succ (w i.castSucc).isLt
      refine ⟨hp i.castSucc, hwcop i, hlo i.castSucc, hu.trans_lt ?_⟩
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hNr (by linarith)
    · exact (completeWall_projects hN1 (v j) (c j) (fun i => (hp i).pos)
        hwY hwN hj).trans (hpay j)
  have hcount_good : (T.card : ℝ) ≤ (epsilon / 3) * ((N : ℝ) / Real.log N) := by
    have hfib (p : Fin k → ℕ) (hp : p ∈ P) :=
      wallPrefix_primeCounting_bound hN1 he hC hpi T (fun w hw => hS (Finset.mem_filter.mp hw).1)
        (fun w hw => ⟨(hdata w (Finset.mem_filter.mp hw).1).1,
          (hdata w (Finset.mem_filter.mp hw).1).2.1 (Fin.last k)⟩)
        (fun i => (mem_actualPrimeBoxTuples_iff.mp (Finset.mem_filter.mp hp).1 i).1)
    have hcnt := Finset.card_eq_sum_card_fiberwise hmaps
    have hfactor : 0 ≤ C / eta * ((N : ℝ) / Real.log N) := by positivity
    calc
      _ = ∑ p ∈ P, ((T.filter fun w => wallPrefix w = p).card : ℝ) := by exact_mod_cast hcnt
      _ ≤ ∑ p ∈ P, (C / eta * ((N : ℝ) / Real.log N)) * ∏ i, 1 / ((p i : ℝ) - 1) :=
        Finset.sum_le_sum hfib
      _ = (C / eta * ((N : ℝ) / Real.log N)) *
           actualPrimeAffineWallStripMass N (fun _ => eta) (fun _ => eta + 1) L b delta₀ :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (C / eta * ((N : ℝ) / Real.log N)) * mu :=
        mul_le_mul_of_nonneg_left (hstrip N hNN).le hfactor
      _ = _ := by dsimp only [mu]; field_simp [hC.ne', he.ne']
  have hcardR : (S.card : ℝ) ≤ (Tlo.card : ℝ) + (Tdiv.card : ℝ) + (T.card : ℝ) := by
    exact_mod_cast hcard
  linarith only [hcardR, hcount_lo, hcount_div, hcount_good]

/-- The smooth physical upper collar is counted on complete products.
The product equal to N costs one integer in the interval. -/
theorem eventually_manuscriptCorner_smooth_upper_collar_mass_le (r : ℕ)
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ Y width collar : ℝ, 0 < Y → 0 < width → 0 < collar →
      collar ≤ (N : ℝ) / Real.log (N : ℝ) ^ 2 →
      (∑ w ∈ (Part3.labelledPrimeTuples (5 + r) N).filter
        (fun w => N ≤ Part3.labelledProduct w),
        manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val)) ≤
      epsilon * ((N : ℝ) / Real.log N) := by
  let K : ℕ := (5 + r) ^ (5 + r)
  have hlogEv : ∀ᶠ N : ℕ in atTop, (K : ℝ) / (epsilon / 2) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlogEv,
    eventually_power_le_prime_mass K 1 (epsilon / 2) zero_lt_one (half_pos heps)] with N hN hLog hconst
  intro Y width collar hY hwidth hc hcol
  have hN1 : 1 < N := by omega
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  let T := Part3.labelledPrimeTuples (5 + r) N
  let V : (Fin (5 + r) → Fin (N + 1)) → ℝ :=
    fun w => manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val)
  let P := T.filter (fun w => N ≤ Part3.labelledProduct w)
  let S := P.filter (fun w => V w ≠ 0)
  have hsum : (∑ w ∈ P, V w) ≤ (S.card : ℝ) := by
    calc
      _ = ∑ w ∈ S, V w := by
        dsimp only [S]
        conv_rhs => rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro w _
        by_cases h : V w = 0 <;> simp [h]
      _ ≤ ∑ _w ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun w _ =>
        (manuscriptWSeedCornerSmoothProfile_bounds N Y width collar (fun i => (w i).val)).2)
      _ = _ := by simp
  have hmaps (w) (hw : w ∈ S) : Part3.labelledProduct w ∈ Finset.Icc N (N + ⌊collar⌋₊) := by
    obtain ⟨hwP, hV⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwT, hlo⟩ := Finset.mem_filter.mp hwP
    have hp (i) : 0 < ((w i).val : ℝ) := Nat.cast_pos.mpr ((Finset.mem_filter.mp hwT).2 i).pos
    have hhi := (manuscriptWSeedCornerSmoothProfile_support hN1 hwidth hY hc hp hV).2.2
    have hprod : (∏ i, ((w i).val : ℝ)) = (Part3.labelledProduct w : ℝ) := (Nat.cast_prod _ _).symm
    rw [hprod] at hhi
    have hsub : ((Part3.labelledProduct w - N : ℕ) : ℝ) ≤ collar := by
      rw [Nat.cast_sub hlo]
      linarith only [hhi]
    exact Finset.mem_Icc.mpr ⟨hlo, by
      have hfloor := (Nat.le_floor_iff hc.le).mpr hsub
      omega⟩
  have hcard := manuscriptCorner_labelled_card_le_of_product_mem S
    (fun _ hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1) _ hmaps
  have hcardN : S.card ≤ (⌊collar⌋₊ + 1) * K := by
    rw [Nat.card_Icc, show N + ⌊collar⌋₊ + 1 - N = ⌊collar⌋₊ + 1 by omega] at hcard
    exact hcard
  have hcardR : (S.card : ℝ) ≤ (collar + 1) * (K : ℝ) := by
    calc
      _ ≤ (((⌊collar⌋₊ + 1 : ℕ) : ℝ)) * (K : ℝ) := by exact_mod_cast hcardN
      _ ≤ _ := by
        rw [Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_right (add_le_add (Nat.floor_le hc.le) le_rfl) (Nat.cast_nonneg _)
  have hpay₁ : (K : ℝ) * collar ≤ (epsilon / 2) * ((N : ℝ) / Real.log N) := by
    have hratio : (K : ℝ) / Real.log N ≤ epsilon / 2 := (div_le_iff₀ hlog).mpr
      (by linarith only [(div_le_iff₀ (half_pos heps)).mp hLog])
    calc
      _ ≤ (K : ℝ) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg _)
      _ = ((K : ℝ) / Real.log N) * ((N : ℝ) / Real.log N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)
  have hpay₂ : (K : ℝ) ≤ (epsilon / 2) * ((N : ℝ) / Real.log N) := by
    simpa only [sub_self, Real.rpow_zero, mul_one] using hconst
  exact hsum.trans (hcardR.trans (by nlinarith only [hpay₁, hpay₂]))

private theorem exists_corner_finiteWall_mass_le {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 0 < k) (eta : ℝ) (he : 0 < eta)
    (v : ι → Fin k → ℝ) (c : ι → ℝ) (hv : ∀ j, ∃ i i', v j i ≠ v j i')
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ᶠ N : ℕ in atTop,
      ∀ S : Finset (Fin k → Fin (N + 1)), S ⊆ Part3.labelledPrimeTuples k N →
      (∀ w ∈ S, Part3.labelledProduct w ≤ N ∧
        (∀ i, (N : ℝ) ^ eta ≤ ((w i).val : ℝ)) ∧
        ∃ j, |(∑ i, v j i * actualPrimeTupleLog N (fun i => (w i).val) i) - c j| ≤ delta) →
      (S.card : ℝ) ≤ epsilon * ((N : ℝ) / Real.log N) := by
  cases k with
  | zero => omega
  | succ k =>
    let e := Fintype.equivFin ι
    have hproper (j : Fin (Fintype.card ι)) :
        ∃ i : Fin k, v (e.symm j) i.castSucc ≠ v (e.symm j) (Fin.last k) := by
      by_contra! h
      have heq (i : Fin (k + 1)) : v (e.symm j) i = v (e.symm j) (Fin.last k) :=
        Fin.lastCases rfl h i
      obtain ⟨i, i', hi⟩ := hv (e.symm j)
      exact hi ((heq i).trans (heq i').symm)
    obtain ⟨delta, hd, h⟩ := exists_manuscriptCorner_completeWall_mass_le eta he
      (fun j => v (e.symm j)) (fun j => c (e.symm j)) hproper epsilon heps
    refine ⟨delta, hd, ?_⟩
    filter_upwards [h] with N hN
    intro S hS hdata
    apply hN S hS
    intro w hw
    obtain ⟨hprod, hlo, j, hj⟩ := hdata w hw
    exact ⟨hprod, hlo, e j, by simpa only [Equiv.symm_apply_apply] using hj⟩

/-- The actual smooth corner mass uses the original sharp unsifted mass
plus an arbitrarily small reserve. The same width and thin physical
upper collar work for every positive lower trim parameter. -/
theorem exists_manuscriptWSeedCornerSmooth_mass_le (r : ℕ) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ widthMax : ℝ, 0 < widthMax ∧ ∀ᶠ N : ℕ in atTop,
      ∀ Y width collar : ℝ, 0 < Y → 0 < width → width ≤ widthMax → 0 < collar →
        collar ≤ (N : ℝ) / Real.log (N : ℝ) ^ 2 →
        (∑ w ∈ Part3.labelledPrimeTuples (5 + r) N,
          manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val)) ≤
        (∑ w ∈ Part3.labelledPrimeTuples (5 + r) N,
          manuscriptWSeedCornerRankWeight N (fun _ => False) (5 + r) w) +
          epsilon * ((N : ℝ) / Real.log N) := by
  let k := 5 + r
  let eta := (a / (227 / 50)) / 2
  let K : ℕ := k ^ k * ⌊1 / (a / 2)⌋₊
  have he : 0 < eta := by norm_num [eta, a]
  obtain ⟨delta, hd, hw⟩ := exists_corner_finiteWall_mass_le (by omega : 0 < 5 + r) eta he
    (cornerSmoothWallVector r) (cornerSmoothWallBound r) (cornerSmoothWallVector_has_distinct_coords r)
    (epsilon / 3) (by positivity)
  refine ⟨min delta eta, lt_min hd he, ?_⟩
  filter_upwards [hw, eventually_ge_atTop (2 : ℕ),
    eventually_manuscriptCorner_smooth_upper_collar_mass_le r (epsilon / 3) (by positivity),
    eventually_power_le_prime_mass K (a / 2) (epsilon / 3) (by norm_num [a]) (by positivity)]
      with N hW hN hcollar hex
  intro Y width collar hY hwidth hwidthMax hc hcol
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  let T := Part3.labelledPrimeTuples (5 + r) N
  let G := manuscriptWSeedCornerGeometricCarrier N (5 + r)
  let V : (Fin (5 + r) → Fin (N + 1)) → ℝ :=
    fun w => manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val)
  let S := T.filter (fun w => Part3.labelledProduct w < N ∧ w ∉ G ∧ V w ≠ 0)
  have hS : S ⊆ T := Finset.filter_subset _ _
  have hG : G ⊆ T := Finset.filter_subset _ _
  have hbad : (S.card : ℝ) ≤ (epsilon / 3) * ((N : ℝ) / Real.log N) := by
    apply hW S hS
    intro w hw
    obtain ⟨hwT, hprod, hG, hV⟩ := Finset.mem_filter.mp hw
    have hp (i : Fin (5 + r)) : 0 < ((w i).val : ℝ) :=
      Nat.cast_pos.mpr ((Finset.mem_filter.mp hwT).2 i).pos
    have hfloor := (manuscriptWSeedCornerSmoothProfile_support hN1 hwidth hY hc hp hV).1
    refine ⟨hprod.le, fun i => ?_, ?_⟩
    · have hη : eta ≤ a / (227 / 50) - width := by
        have hwd := hwidthMax.trans (min_le_right delta eta)
        dsimp only [eta] at hwd ⊢
        linarith only [hwd]
      exact (Real.rpow_le_rpow_of_exponent_le hNr.le hη).trans (hfloor i).le
    · obtain ⟨j, hj⟩ := manuscriptWSeedCornerSmoothProfile_wall_of_extra hN1 hwidth hwT hprod hV hG
      exact ⟨j, hj.trans (hwidthMax.trans (min_le_left delta eta))⟩
  have hC := hcollar Y width collar hY hwidth hc hcol
  have hsharp := manuscriptWSeedCornerGeometricCarrier_mass_le hN1 k
  have hscale : (N : ℝ) / (N : ℝ) ^ (a / 2) = (N : ℝ) ^ (1 - a / 2) := by
    rw [Real.rpow_sub (zero_lt_one.trans hNr), Real.rpow_one]
  rw [hscale] at hsharp
  have hsum : (∑ w ∈ T, V w) ≤ (G.card : ℝ) +
      (∑ w ∈ T.filter (fun w => N ≤ Part3.labelledProduct w), V w) + S.card := by
    calc
      _ ≤ ∑ w ∈ T, ((if w ∈ G then (1 : ℝ) else 0) +
          (if N ≤ Part3.labelledProduct w then V w else 0) + (if w ∈ S then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro w hw
        have hV := manuscriptWSeedCornerSmoothProfile_bounds N Y width collar (fun i => (w i).val)
        have hnonneg : 0 ≤ V w := hV.1
        have hle : V w ≤ 1 := hV.2
        have h₂ : 0 ≤ (if N ≤ Part3.labelledProduct w then V w else 0) := by
          split_ifs <;> positivity
        have h₃ : 0 ≤ (if w ∈ S then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        by_cases hG : w ∈ G
        · rw [if_pos hG]
          linarith only [hle, h₂, h₃]
        rw [if_neg hG, zero_add]
        by_cases hP : N ≤ Part3.labelledProduct w
        · rw [if_pos hP]
          exact le_add_of_nonneg_right h₃
        rw [if_neg hP, zero_add]
        by_cases hz : V w = 0
        · rw [hz]
          exact h₃
        · have hs : w ∈ S := Finset.mem_filter.mpr ⟨hw, lt_of_not_ge hP, hG, hz⟩
          rw [if_pos hs]
          exact hle
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
          ← Finset.sum_filter, ← Finset.sum_filter]
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hG,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
        simp
  change (G.card : ℝ) ≤ (∑ w ∈ T, manuscriptWSeedCornerRankWeight N (fun _ => False) (5 + r) w) +
    (K : ℝ) * (N : ℝ) ^ (1 - a / 2) at hsharp
  change (∑ w ∈ T.filter (fun w => N ≤ Part3.labelledProduct w), V w) ≤
    (epsilon / 3) * ((N : ℝ) / Real.log N) at hC
  exact hsum.trans (by linarith only [hsharp, hC, hbad, hex])

open P2SeedOmegaLiteralFibre (omegaCap) in
open P2SeedOmegaLiteralFunctional (badMassLog) in
open P2EnhancedTwentyOneSameQWeighted (Theta) in
open Wu2008DoubleSieve in
/-- All smooth corner ranks fit the original logarithmic mass budget in
the exact parent Theta units. Only the positive sieve constant and its
distribution input remain to be applied to this mass. -/
theorem exists_manuscriptWSeedCornerSmooth_mass_le_theta (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ widthMax : ℝ, 0 < widthMax ∧ ∀ᶠ N : ℕ in atTop,
      ∀ Y width collar : ℝ, 0 < Y → 0 < width → width ≤ widthMax → 0 < collar →
        collar ≤ (N : ℝ) / Real.log (N : ℝ) ^ 2 →
        (wuSingularSeries N / Real.log N) *
          (∑ r ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1 - 5),
            ∑ w ∈ Part3.labelledPrimeTuples (5 + r) N,
              manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val)) ≤
          (omegaCap * (227 / 50) / 4 * badMassLog + epsilon) *
            (∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
              Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
            epsilon * singularNormalization N := by
  let H := ⌊(a / (227 / 50))⁻¹⌋₊ + 1
  let R := Finset.range (H - 5)
  have hR : R.Nonempty := ⟨0, Finset.mem_range.mpr (by norm_num [H, a])⟩
  have hRpos : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  let e := epsilon / (R.card : ℝ)
  have he : 0 < e := div_pos heps hRpos
  choose W hW hWlarge using fun r : ℕ => exists_manuscriptWSeedCornerSmooth_mass_le r e he
  let widthMax := R.inf' hR W
  have hwidthMax : 0 < widthMax := (Finset.lt_inf'_iff hR).mpr (fun r _ => hW r)
  have hlarge := (eventually_all_finset R).mpr (fun r _ => hWlarge r)
  refine ⟨widthMax, hwidthMax, ?_⟩
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ),
    eventually_manuscriptWSeedCornerMass_le_theta epsilon heps] with N hNw hN hTheta
  intro Y width collar hY hw0 hw hc hcol
  have hN1 : 1 < N := by omega
  have hN0 : 0 < N := by omega
  let F (k : ℕ) := ∑ w ∈ Part3.labelledPrimeTuples k N,
    manuscriptWSeedCornerRankWeight N (fun _ => False) k w
  let G (r : ℕ) := ∑ w ∈ Part3.labelledPrimeTuples (5 + r) N,
    manuscriptWSeedCornerSmoothProfile N Y width collar (fun i => (w i).val)
  have hF (k : ℕ) : 0 ≤ F k := Finset.sum_nonneg (fun _ _ => by
    unfold manuscriptWSeedCornerRankWeight
    split_ifs <;> norm_num)
  have hsum : (∑ r ∈ R, G r) ≤ (∑ k ∈ Finset.range H, F k) +
      epsilon * ((N : ℝ) / Real.log N) := by
    have hind : Set.InjOn (fun r : ℕ => 5 + r) (R : Set ℕ) := fun x _ y _ h => Nat.add_left_cancel h
    have himage : R.image (fun r : ℕ => 5 + r) ⊆ Finset.range H := by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hb := Finset.mem_range.mp hr
      exact Finset.mem_range.mpr (by omega)
    calc
      _ ≤ ∑ r ∈ R, (F (5 + r) + e * ((N : ℝ) / Real.log N)) := by
        exact Finset.sum_le_sum (fun r hr => hNw r hr Y width collar hY hw0
          (hw.trans (Finset.inf'_le W hr)) hc hcol)
      _ = (∑ k ∈ R.image (fun r : ℕ => 5 + r), F k) + epsilon * ((N : ℝ) / Real.log N) := by
        rw [Finset.sum_add_distrib, Finset.sum_image hind, Finset.sum_const, nsmul_eq_mul]
        dsimp only [e]
        field_simp [hRpos.ne']
      _ ≤ _ := add_le_add (Finset.sum_le_sum_of_subset_of_nonneg himage (fun k _ _ => hF k)) le_rfl
  let M := ∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
    manuscriptWSeedCornerMass N t q
  have hM : M = ∑ k ∈ Finset.range H, F k := manuscriptWSeed_corner_positive_mass_eq hN1 _
  let CN := wuSingularSeries N / Real.log N
  have hCN : 0 ≤ CN :=
    div_nonneg (wuSingularSeries_pos N hN0).le (Real.log_pos (by exact_mod_cast hN1)).le
  have hnorm : CN * (epsilon * ((N : ℝ) / Real.log N)) = epsilon * singularNormalization N := by
    dsimp only [CN, singularNormalization]
    rw [wuSingularSeries_eq_liu N hN0, ← currentChen_singularSeries_eq_liuSingularSeries]
    ring
  have hmain : CN * M ≤ (omegaCap * (227 / 50) / 4 * badMassLog + epsilon) *
      (∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
        Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) := by
    dsimp only [M]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    apply Finset.sum_le_sum
    intro q hq
    exact hTheta (fun _ => False) t ht q hq
  calc
    _ ≤ CN * ((∑ k ∈ Finset.range H, F k) + epsilon * ((N : ℝ) / Real.log N)) :=
      mul_le_mul_of_nonneg_left hsum hCN
    _ = CN * M + epsilon * singularNormalization N := by rw [mul_add, hM, hnorm]
    _ ≤ _ := add_le_add hmain le_rfl

end

end ImbalancedChen.P5U6CausalLevelGeometry
