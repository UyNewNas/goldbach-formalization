import ImbalancedChen.P2EnhancedSingletonGateMass
import ImbalancedChen.P1ActualUpperNearOneBound

/-!
The full small-prime centre of a crossing row can be estimated without
taking absolute values of the separate Rosser coefficients. The long
progression sum and the removed short centre still retain their original
coefficients in the exact identity.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Set
open MathlibNt.SieveTheory
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

/-- The reciprocal-totient sum of the small coefficient selected by
the actual lower rough sign. -/
def singletonCellSmallDensity (N cap rank : ℕ) (w R : ℝ) : ℝ :=
  if Even rank then actualSmallRosserMinusDensity N cap w R
  else actualSmallRosserPlusDensity N cap w R

/-- On the exact native long-modulus test, remove the uncut signed centre
and put back precisely the short part of that centre. No AP or centre
term at the cutoff is lost. -/
theorem singletonCellSmallTest_eq_long_count_add_short_centre_sub_centre
    (N cap X rank : ℕ) (Q w : ℝ) (m : ℕ) (hm : RoughPrimeSupportedAt w m) :
    let S := actualSmallRosserSupport N cap w
    let beta := if Even rank then actualSmallRosserMinus N cap w (Q / (m : ℝ))
      else actualSmallRosserPlus N cap w (Q / (m : ℝ))
    singletonCellSmallTest N cap X rank Q w m =
      (∑ e ∈ S, beta e * (if X < m * e then
        (MathlibNt.SieveTheory.BombieriVinogradov.primesInAP N (m * e) N : ℝ) else 0)) +
      (∑ e ∈ S, beta e * (if m * e ≤ X then logarithmicIntegral N / Nat.totient (m * e) else 0)) -
      logarithmicIntegral N / Nat.totient m *
        singletonCellSmallDensity N cap rank w (Q / (m : ℝ)) := by
  dsimp only
  let S := actualSmallRosserSupport N cap w
  let beta := if Even rank then actualSmallRosserMinus N cap w (Q / (m : ℝ))
    else actualSmallRosserPlus N cap w (Q / (m : ℝ))
  have heq : singletonCellSmallDensity N cap rank w (Q / (m : ℝ)) =
      ∑ e ∈ S, beta e / (Nat.totient e : ℝ) := by
    by_cases h : Even rank
    · simp only [singletonCellSmallDensity, beta, if_pos h, actualSmallRosserMinusDensity,
        reciprocalTotientDensity, S]
    · simp only [singletonCellSmallDensity, beta, if_neg h, actualSmallRosserPlusDensity,
        reciprocalTotientDensity, S]
  change _ =
    (∑ e ∈ S, beta e * _) + (∑ e ∈ S, beta e * _) -
      logarithmicIntegral N / Nat.totient m * singletonCellSmallDensity N cap rank w (Q / (m : ℝ))
  rw [heq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  unfold singletonCellSmallTest
  apply sum_congr rfl
  intro e he
  have hcop := (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
    (actualSmallRosserSupport_smallPrimeSupportedAt N cap w he) hm).symm
  unfold primeAPError
  rw [Nat.totient_mul hcop, Nat.cast_mul]
  have hshort : m * e ≤ X ↔ ¬ X < m * e := ⟨not_lt_of_ge, le_of_not_gt⟩
  by_cases hr : Even rank <;> by_cases hcut : X < m * e <;>
    simp only [beta, hr, hshort, hcut, not_true_eq_false, not_false_eq_true, if_true, if_false,
      mul_zero, add_zero, zero_add, div_eq_mul_inv, mul_inv_rev] <;> ring

private theorem exists_singletonCellSmallDensity_normalized_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ N ≥ N₀, Even N → ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
      ∀ rank : ℕ, ∀ u : ℝ, (if Even rank then 2 * ρ else ρ) ≤ u → u ≤ 1 →
        |singletonCellSmallDensity N cap rank ((N : ℝ) ^ ρ) ((N : ℝ) ^ u) *
          Real.log (N : ℝ) / singularSeries N| ≤ C := by
  let T := Icc (2 * ρ) 1 ×ˢ ({ρ} : Set ℝ)
  have hT : IsCompact T := isCompact_Icc.prod isCompact_singleton
  have hp : ∀ p ∈ T, 0 < p.2 ∧ 2 * p.2 ≤ p.1 := by
    intro p hp
    have he : p.2 = ρ := mem_singleton_iff.mp hp.2
    rw [he]
    exact ⟨hρ, hp.1.1⟩
  let f := fun p : ℝ × ℝ =>
    (2 * Real.exp (-Real.eulerMascheroniConstant) / p.2) *
      suzukiContinuousLowerFactor (p.1 / p.2)
  have hf : ContinuousOn f T := by
    apply (continuousOn_const.div continuous_snd.continuousOn (fun p hp' => (hp p hp').1.ne')).mul
    exact continuousOn_suzukiContinuousLowerFactor.comp
      (continuous_fst.continuousOn.div continuous_snd.continuousOn
        (fun p hp' => (hp p hp').1.ne')) (fun p hp' => by
          exact (le_div_iff₀ (hp p hp').1).mpr (hp p hp').2)
  obtain ⟨A, hA⟩ := hT.exists_bound_of_continuousOn hf
  obtain ⟨N₁, hN₁, hminus⟩ :=
    exists_actualSmallRosserMinusDensity_residual_compact_normalized_threshold
      T hT hp 1 zero_lt_one
  obtain ⟨B, hB, N₂, _, hplus⟩ :=
    exists_p1_actualSmallRosserPlusDensity_endpoint_normalized_bound ρ hρ
  refine ⟨max (A + 1) B, hB.trans_le (le_max_right _ _), max N₁ N₂,
    hN₁.trans (le_max_left _ _), ?_⟩
  intro N hN hEven cap hcap rank u hu hu₁
  by_cases hr : Even rank
  · have hmem : (u, ρ) ∈ T := ⟨⟨by simpa only [if_pos hr] using hu, hu₁⟩, rfl⟩
    have hd := hminus N ((le_max_left _ _).trans hN) hEven (u, ρ) hmem cap hcap
    have hfa : |f (u, ρ)| ≤ A := by simpa only [Real.norm_eq_abs] using hA _ hmem
    rw [singletonCellSmallDensity, if_pos hr]
    apply le_trans _ (le_max_left (A + 1) B)
    have hdist : |actualSmallRosserMinusDensity N cap ((N : ℝ) ^ ρ) ((N : ℝ) ^ u) *
        Real.log (N : ℝ) / singularSeries N - f (u, ρ)| < 1 := hd
    have hdiff := (abs_sub_abs_le_abs_sub _ _).trans hdist.le
    linarith
  · have hNu : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hlevel : (N : ℝ) ^ ρ ≤ (N : ℝ) ^ u :=
      Real.rpow_le_rpow_of_exponent_le hNu (by simpa only [if_neg hr] using hu)
    simpa only [singletonCellSmallDensity, if_neg hr] using
      (hplus N ((le_max_right _ _).trans hN) hEven cap _ _ le_rfl hlevel hcap).trans
        (le_max_right _ _)

/-- An arbitrarily small rough totient reserve controls the full signed
centre after the small-prime cancellation. This only uses the even
rank's residual range `[2ρ,1]` and the odd rank's range `[ρ,1]`. -/
theorem exists_singleton_uncut_centre_reserve {ρ : ℝ} (hρ : 0 < ρ)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ eta > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → ∀ cap : ℕ,
      (N : ℝ) ^ ρ ≤ (cap : ℝ) → ∀ rank : ℕ, ∀ {ι : Type} (E : Finset ι)
      (m : ι → ℕ) (u weight : ι → ℝ),
        (∀ j ∈ E, (if Even rank then 2 * ρ else ρ) ≤ u j ∧ u j ≤ 1) →
        (∀ j ∈ E, |weight j| ≤ 1) →
        (∑ j ∈ E, 1 / (Nat.totient (m j) : ℝ)) ≤ eta →
        |∑ j ∈ E, weight j * (logarithmicIntegral N / Nat.totient (m j)) *
            singletonCellSmallDensity N cap rank ((N : ℝ) ^ ρ) ((N : ℝ) ^ u j)| ≤
          eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) := by
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ := exists_singletonCellSmallDensity_normalized_bound hρ
  refine ⟨eps / C, div_pos heps hC, N₀, hN₀, ?_⟩
  intro N hN hEven cap hcap rank ι E m u weight hu hw hmass
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hS := singularSeries_pos N
  have hli : 0 ≤ logarithmicIntegral N :=
    LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl (by exact_mod_cast hN₀.trans hN)
  let H := logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)
  have hH : 0 ≤ H := div_nonneg (mul_nonneg hli hS.le) hlog.le
  have hterm (j : ι) (hj : j ∈ E) :
      |weight j * (logarithmicIntegral N / Nat.totient (m j)) *
          singletonCellSmallDensity N cap rank ((N : ℝ) ^ ρ) ((N : ℝ) ^ u j)| ≤
        (C * H) * (1 / (Nat.totient (m j) : ℝ)) := by
    let D := singletonCellSmallDensity N cap rank ((N : ℝ) ^ ρ) ((N : ℝ) ^ u j)
    have hd : |D * Real.log (N : ℝ) / singularSeries N| ≤ C :=
      hbound N hN hEven cap hcap rank (u j) (hu j hj).1 (hu j hj).2
    rw [abs_div, abs_mul, abs_of_pos hlog, abs_of_pos hS] at hd
    have hd' : |D| ≤ C * singularSeries N / Real.log (N : ℝ) :=
      (le_div_iff₀ hlog).mpr ((div_le_iff₀ hS).mp hd)
    have hm : 0 ≤ (Nat.totient (m j) : ℝ) := Nat.cast_nonneg _
    change |weight j * (logarithmicIntegral N / Nat.totient (m j)) * D| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hli hm)]
    calc
      _ ≤ 1 * (logarithmicIntegral N / Nat.totient (m j)) *
          (C * singularSeries N / Real.log (N : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hw j hj) (div_nonneg hli hm)) hd'
          (abs_nonneg _) (mul_nonneg zero_le_one (div_nonneg hli hm))
      _ = _ := by simp only [H, div_eq_mul_inv]; ring
  calc
    _ ≤ ∑ j ∈ E, |weight j * (logarithmicIntegral N / Nat.totient (m j)) *
          singletonCellSmallDensity N cap rank ((N : ℝ) ^ ρ) ((N : ℝ) ^ u j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ E, (C * H) * (1 / (Nat.totient (m j) : ℝ)) := sum_le_sum hterm
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hmass (mul_nonneg hC.le hH)).trans_eq (by
        change C * H * (eps / C) = eps * H
        field_simp [hC.ne'])

end
end ImbalancedChen.P2EnhancedSingletonSignedAP

namespace ImbalancedChen.P2EnhancedSingletonAffineGate

noncomputable section

open Finset P2EnhancedSingletonSignedAP Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P2EnhancedNativeLowerResidualFactor
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

private theorem lower_cube_residual_margin {r : ℕ} (ρ L : ℝ) (x : Fin r → ℝ)
    (hbase : 2 * ρ ≤ L) (hsmall : ∀ i, x i ≤ L - ρ)
    (hlow : ∀ i, ρ ≤ x i) (horder : StrictAnti x)
    (hcube : ∀ i : Fin r, i.val % 2 = 1 →
      (∑ j : Fin r with j.val < i.val, x j) + 3 * x i < L) :
    (if Even r then 2 * ρ else ρ) ≤ L - ∑ i, x i := by
  match r with
  | 0 => simpa using hbase
  | 1 =>
    simp only [Fin.sum_univ_one, Nat.not_even_one, if_false]
    linarith [hsmall 0]
  | n + 2 =>
    by_cases he : Even (n + 2)
    · let i : Fin (n + 2) := Fin.last (n + 1)
      have hi : i.val % 2 = 1 := by
        have hh := Nat.even_iff.mp he
        change (n + 1) % 2 = 1
        omega
      have hs : (∑ j : Fin (n + 2) with j.val < i.val, x j) =
          ∑ j : Fin (n + 1), x j.castSucc := by
        rw [sum_filter, Fin.sum_univ_castSucc]
        simp only [i, Fin.val_last, Fin.val_castSucc, lt_self_iff_false, if_false, add_zero]
        exact sum_congr rfl fun a _ => if_pos a.isLt
      have hc := hcube i hi
      rw [hs] at hc
      rw [if_pos he, Fin.sum_univ_castSucc]
      exact (by linarith [hlow i] : 2 * ρ ≤ L - ((∑ j : Fin (n + 1), x j.castSucc) + x i))
    · let i : Fin (n + 2) := (Fin.last n).castSucc
      let j : Fin (n + 2) := Fin.last (n + 1)
      have hi : i.val % 2 = 1 := by
        have hh : (n + 2) % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
        change n % 2 = 1
        omega
      have hs : (∑ a : Fin (n + 2) with a.val < i.val, x a) =
          ∑ a : Fin n, x a.castSucc.castSucc := by
        rw [sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp [i]
      have hc := hcube i hi
      rw [hs] at hc
      have hij : i < j := by change n < n + 1; omega
      rw [if_neg he, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      exact (by linarith [hlow i, horder hij] :
        ρ ≤ L - (((∑ a : Fin n, x a.castSucc.castSucc) + x i) + x j))

/-- A native lower row has the residual margin required by its own
inherited small sign. The last cube supplies the even margin, and the
penultimate cube and descending order supply the odd margin. For ranks
zero and one the original insertion window supplies the margin. -/
theorem region_residual_exponent {k r : ℕ} {ρ ell s₀ t : ℝ} (hs : 0 < s₀)
    (hρ : 0 < ρ) (hgate : 2 ≤ s₀ * (1 - 1 / t)) (v : Slot k r → ℝ)
    (hreg : region (k := k) (r := r) ρ ell s₀ t v)
    (hz : ρ ≤ (ell - oldMass (k := k) (r := r) v) / s₀) :
    (if Even r then 2 * ρ else ρ) ≤
      ell - oldMass (k := k) (r := r) v - inserted (k := k) (r := r) v -
        roughMass (k := k) (r := r) v := by
  obtain ⟨_, hup, hrough, _, hcube, horder⟩ := hreg
  let B := ell - oldMass (k := k) (r := r) v
  let z := B / s₀
  let L := B - inserted (k := k) (r := r) v
  have hzB : s₀ * z = B := by dsimp [z]; field_simp
  have hz0 : 0 ≤ z := hρ.le.trans hz
  have hlarge : 2 * z ≤ L := by
    have hinsert : inserted (k := k) (r := r) v < B / t := hup
    have hdiv : B / t = (s₀ * z) * (1 / t) := by rw [hzB, div_eq_mul_inv, one_div]
    rw [hdiv] at hinsert
    have hg := mul_le_mul_of_nonneg_right hgate hz0
    change 2 * z ≤ B - _
    nlinarith only [hg, hzB, hinsert]
  exact lower_cube_residual_margin ρ L (rough (k := k) v)
    (by linarith) (fun i => by
      have hi : rough (k := k) v i < z := (hrough i).2
      linarith) (fun i => (hrough i).1) horder (fun i hi => by
        have h := hcube i hi
        unfold roughCube at h
        dsimp [L, B]
        linarith)

private theorem actual_residual_exponent {k r N n : ℕ} (hN : 1 < N)
    {ρ ell s₀ t : ℝ} (hρ : 0 < ρ) (hell : ell ≤ 1) (hs : 0 < s₀)
    (hgate : 2 ≤ s₀ * (1 - 1 / t))
    (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ)
    (hb : ∀ i, 0 < b i) (hp : 0 < p) (hq : ∀ i, 0 < q i)
    (g : Grid k r n)
    (hcell : actualPrimeTupleLog N (primeSlots b p q) ∈ logPrimeMeshCell 0 1 n g)
    (hreg : region (k := k) (r := r) ρ ell s₀ t (actualPrimeTupleLog N (primeSlots b p q)))
    (hz : (N : ℝ) ^ ρ ≤ cutoff ((N : ℝ) ^ ell) (∏ i, b i) s₀) :
    ∃ u : ℝ, (if Even r then 2 * ρ else ρ) ≤ u ∧ u ≤ 1 ∧
      (N : ℝ) ^ u = (N : ℝ) ^ ell / ((((∏ i, b i) * p) * ∏ i, q i : ℕ) : ℝ) := by
  let v := actualPrimeTupleLog N (primeSlots b p q)
  let u := ell - oldMass (k := k) (r := r) v - inserted (k := k) (r := r) v -
    roughMass (k := k) (r := r) v
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn₀ := zero_lt_one.trans hn
  have hpow := actualPrimeTupleLog_rpow hN _ (primeSlots_pos b p q hb hp hq)
  have hold : (N : ℝ) ^ oldMass (k := k) (r := r) v = ((∏ i, b i : ℕ) : ℝ) := by
    rw [oldMass, Real.rpow_sum_of_pos hn₀, Nat.cast_prod]
    exact prod_congr rfl fun i _ => by simpa only [v, primeSlots_old] using hpow (oldSlot (r := r) i)
  have hinsert : (N : ℝ) ^ inserted (k := k) (r := r) v = (p : ℝ) := by
    simpa only [v, inserted, primeSlots_inserted] using hpow (insertedSlot k r)
  have hrough : (N : ℝ) ^ roughMass (k := k) (r := r) v = ((∏ i, q i : ℕ) : ℝ) := by
    rw [roughMass, Real.rpow_sum_of_pos hn₀, Nat.cast_prod]
    exact prod_congr rfl fun i _ => by simpa only [v, rough, primeSlots_rough] using hpow (roughSlot k i)
  have hcut : cutoff ((N : ℝ) ^ ell) (∏ i, b i) s₀ =
      (N : ℝ) ^ ((ell - oldMass (k := k) (r := r) v) / s₀) := by
    rw [cutoff, ← hold, ← Real.rpow_sub hn₀, ← Real.rpow_mul hn₀.le]
    simp only [div_eq_mul_inv, one_mul]
  have hρz := (Real.rpow_le_rpow_left_iff hn).mp (hcut ▸ hz)
  have h0 (i : Slot k r) : 0 ≤ v i :=
    (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box zero_lt_one n g hcell) i).1
  refine ⟨u, region_residual_exponent hs hρ hgate v hreg hρz, ?_, ?_⟩
  · have hB : 0 ≤ oldMass (k := k) (r := r) v := sum_nonneg fun i _ => h0 (oldSlot i)
    have hd : 0 ≤ roughMass (k := k) (r := r) v := sum_nonneg fun i _ => h0 (roughSlot k i)
    have hp' : 0 ≤ inserted (k := k) (r := r) v := h0 (insertedSlot k r)
    dsimp only [u]
    linarith
  · dsimp [u]
    rw [Real.rpow_sub hn₀, Real.rpow_sub hn₀, Real.rpow_sub hn₀, hold, hinsert, hrough,
      Nat.cast_mul, Nat.cast_mul, div_div, div_div, mul_assoc]

private theorem ordered_rough_card {r : ℕ} (q : Fin r → ℕ)
    (hp : ∀ i, (q i).Prime) (hs : StrictAnti q) : (∏ i, q i : ℕ).primeFactors.card = r := by
  have hn := (List.pairwise_ofFn.mpr hs : (List.ofFn q).Pairwise (· > ·)).nodup
  have hprod : (List.ofFn q).toFinset.prod id = ∏ i, q i := by
    rw [List.prod_toFinset id hn, List.map_id, List.prod_ofFn]
  rw [← hprod]
  change (∏ p ∈ (List.ofFn q).toFinset, p).primeFactors.card = r
  rw [Nat.primeFactors_prod (fun _ ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
    exact hp i), List.toFinset_card_of_nodup hn, List.length_ofFn]

/-- The uncut centre of the actual native crossing remainder is arbitrarily
small in the main-term normalization. Original parent weights may have
either sign. The inserted prime, rough coefficient, native small parity,
and moving level are the ones in the signed mesh split. -/
theorem exists_singleton_crossing_uncut_centre_le {k r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ t : ℝ) (hell : ell ≤ 1)
    (hs : 0 < s₀) (ht : 0 < t) (hgate : 2 ≤ s₀ * (1 - 1 / t))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ n₀ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
      ∀ {ι : Type} (E : Finset ι) (b : ι → Fin k → ℕ) (p : ι → ℕ) (q : ι → Fin r → ℕ)
      (assign : ι → Grid k r n) (weight : ι → ℝ),
        Set.InjOn (fun j => primeSlots (b j) (p j) (q j)) E →
        (∀ j ∈ E, |weight j| ≤ 1) →
        (∀ j ∈ E, ∀ i, (b j i).Prime ∧ ¬b j i ∣ N ∧ (N : ℝ) ^ ρ ≤ (b j i : ℝ)) →
        (∀ j ∈ E, (p j).Prime) → (∀ j ∈ E, ∀ i, (q j i).Prime) →
        (∀ j ∈ E, let B := ∏ i, b j i
          let Q := (N : ℝ) ^ ell
          let z := cutoff Q B s₀
          (N : ℝ) ^ ρ ≤ z ∧ p j ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti (q j) ∧
            lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p j : ℕ) : ℝ))
              (∏ i, q j i) ≠ 0) →
        (∀ j ∈ E, actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)) ∈
          logPrimeMeshCell 0 1 n (assign j)) →
        |∑ j ∈ E.filter (fun j => assign j ∉ innerCells k r n ρ ell s₀ t),
          let B := ∏ i, b j i
          let d := ∏ i, q j i
          let Q := (N : ℝ) ^ ell
          let z := cutoff Q B s₀
          let m := (B * p j) * d
          weight j * lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p j : ℕ) : ℝ)) d *
            (logarithmicIntegral N / Nat.totient m) *
              singletonCellSmallDensity N cap d.primeFactors.card ((N : ℝ) ^ ρ) (Q / (m : ℝ))| ≤
          eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) := by
  obtain ⟨eta, heta, N₁, hN₁, hcentre⟩ := exists_singleton_uncut_centre_reserve hρ eps heps
  obtain ⟨n₀, N₂, _, hmass⟩ :=
    exists_singleton_crossing_totient_mass_lt (k := k) (r := r) hρ hρ₁ ell s₀ t hs ht eta heta
  refine ⟨n₀, max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro n hn N hN hEven cap hcap ι E b p q assign weight hinj hw hb hp hq ha hm
  let Q := (N : ℝ) ^ ell
  let w := (N : ℝ) ^ ρ
  let B := fun j => ∏ i, b j i
  let d := fun j => ∏ i, q j i
  let m := fun j => (B j * p j) * d j
  let crossing := E.filter fun j => assign j ∉ innerCells k r n ρ ell s₀ t
  let c := fun j => lowerRoughWeight ((B j * p j) * N) cap w (cutoff Q (B j) s₀)
    (Q / ((B j * p j : ℕ) : ℝ)) (d j)
  have hN' : 1 < N := by omega
  have hrange (j : ι) (hj : j ∈ E) := by
    have hbpos := fun i => (hb j hj i).1.pos
    have hr := (arithmetic_iff_region hN' (b j) hbpos (p j) (q j)
      (hp j hj) (hq j hj) ρ ell s₀ t).mp (ha j hj).2
    exact actual_residual_exponent hN' hρ hell hs hgate (b j) (p j) (q j) hbpos (hp j hj).pos
      (fun i => (hq j hj i).pos) (assign j) (hm j hj) hr.2.2 (ha j hj).1
  choose ex hex using hrange
  let u := fun j => if hj : j ∈ E then ex j hj else 0
  have hparam (j : ι) (hj : j ∈ E) : (if Even r then 2 * ρ else ρ) ≤ u j ∧ u j ≤ 1 ∧
      (N : ℝ) ^ u j = Q / (m j : ℝ) := by
    simpa only [u, dif_pos hj, Q, m, B, d] using hex j hj
  have hcoeff (j : ι) (hj : j ∈ E) : |weight j * c j| ≤ 1 := by
    rw [abs_mul]
    have hc : |c j| ≤ 1 := lowerWeight_boundedOne _ _ _
    exact mul_le_one₀ (hw j hj) (abs_nonneg _) hc
  have h := hcentre N ((le_max_left _ _).trans hN) hEven cap hcap r crossing m u
    (fun j => weight j * c j)
    (fun j hj => ⟨(hparam j (mem_filter.mp hj).1).1, (hparam j (mem_filter.mp hj).1).2.1⟩)
    (fun j hj => hcoeff j (mem_filter.mp hj).1)
    (hmass n hn N ((le_max_right _ _).trans hN) cap E b p q assign hinj hb hp hq ha hm).le
  refine h.trans_eq' (congrArg abs (sum_congr rfl fun j hj => ?_))
  have hj' := (mem_filter.mp hj).1
  dsimp only
  rw [ordered_rough_card (q j) (hq j hj') (ha j hj').2.2.1, (hparam j hj').2.2]

end
end ImbalancedChen.P2EnhancedSingletonAffineGate
