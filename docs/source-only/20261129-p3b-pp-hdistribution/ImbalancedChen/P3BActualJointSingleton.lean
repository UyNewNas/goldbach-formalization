import ImbalancedChen.P3BActualJointBelowHalf
import ImbalancedChen.P3BPrimeProductSmallTrim
import ImbalancedChen.P3ExactCoprimePrimeBV
import ImbalancedChen.Part3RoughAuxiliarySWNormalization
import ImbalancedChen.P4BSmoothGateUpperStep
import ImbalancedChen.TotientReciprocalBudget
import ImbalancedChen.P5zElevenErrorTransport

/-! Sharp-to-smooth singleton transfer for the actual C joint AP sum.
The physical residue, signed coefficient, and modulus set stay fixed.
See 1106 `coef:prime-product-insertion` and `lem:current-sharp-prime`. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler

noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators Topology
open OriginalCommonBetaActualParameters OriginalJointPresievedArithmeticSupport
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

set_option autoImplicit false

private def singletonWeight (P : ℕ) (w : ℕ → ℝ) (t : Fin 1 → Fin (P + 1)) : ℝ :=
  w (t 0).val

private theorem singleton_sum (P : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ labelledPrimeTuples 1 P, f (t 0).val) = ∑ p ∈ chenPrimePrefix P, f p := by
  refine Finset.sum_bij (fun t _ => (t 0).val) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_chenPrimePrefix.mpr
      ⟨Nat.le_of_lt_succ (t 0).isLt, (Finset.mem_filter.mp ht).2 0⟩
  · intro t _ s _ heq
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact Fin.ext heq
  · intro p hp
    obtain ⟨hpP, hprime⟩ := mem_chenPrimePrefix.mp hp
    let t : Fin 1 → Fin (P + 1) := fun _ => ⟨p, Nat.lt_succ_of_le hpP⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => hprime⟩, rfl⟩
  · intro t _
    rfl

private theorem singleton_signed_eq (N : ℕ) (Q : Finset ℕ) (rho w : ℕ → ℝ) :
    primeProductSignedError 1 N N Q rho (singletonWeight N w) =
      ∑ q ∈ Q, rho q * finitePrimitiveDiscrepancy (chenPrimePrefix N) w N q := by
  unfold primeProductSignedError
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg (fun x : ℝ => rho q * x)
  simp only [singletonWeight, labelledProduct, Fin.prod_univ_one]
  rw [singleton_sum N (fun p => w p *
    ((if Nat.ModEq q p N then (1 : ℝ) else 0) -
      (if p.Coprime q then 1 else 0) / (q.totient : ℝ))),
    finitePrimitiveDiscrepancy_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

/-- The actual top endpoint is smoothed inside the inclusive prefix, with
a logarithmically short transition and saturation below it. -/
def jointSingletonWidth (A N : ℕ) : ℝ := (N : ℝ) / Real.log (N : ℝ) ^ (A + 3)

private def jointSingletonUpper (A N : ℕ) (p : ℕ) : ℝ :=
  smoothGateUpperStep (jointSingletonWidth A N) ((N : ℝ) - jointSingletonWidth A N - p)

private def jointSingletonTrim (x : ℝ) : ℝ := smoothGateUpperStep 1 (x - 2)

/-- Literal frozen complete-product trim on the smoothed singleton. -/
def jointSingletonSmoothWeight (A N : ℕ) (κ : ℝ) (t : Fin 1 → Fin (N + 1)) : ℝ :=
  jointSingletonUpper A N (t 0).val *
    jointSingletonTrim ((labelledProduct t : ℝ) / (N : ℝ) ^ (1 - κ))

private theorem endpoint_window_error
    (N D : ℕ) (S Q : Finset ℕ) (rho δ : ℕ → ℝ)
    (hS : ∀ p ∈ S, p < N ∧ N - p ≤ D) (hQ : Q ⊆ Icc 1 N) (hN : 1 ≤ N)
    (hρ : ∀ q ∈ Q, |rho q| ≤ 1) (hδ : ∀ p ∈ S, |δ p| ≤ 1) :
    |∑ q ∈ Q, rho q * finitePrimitiveDiscrepancy S δ N q| ≤
      8 * (D : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hMap (p : ℕ) (hp : p ∈ S) : N - p ∈ Ioc 0 D :=
    mem_Ioc.mpr ⟨by have h := (hS p hp).1; omega, (hS p hp).2⟩
  have hinj : Set.InjOn (fun p : ℕ => N - p) (↑S : Set ℕ) := by
    intro p hp q hq he
    have hp' := (hS p hp).1
    have hq' := (hS q hq).1
    dsimp only at he
    omega
  have hcard : (S.card : ℝ) ≤ D := by
    have h := card_le_card_of_injOn _ hMap hinj
    simpa only [Nat.card_Ioc, Nat.sub_zero, Nat.cast_le] using h
  have hresidue (q : ℕ) (hq : q ∈ Q) :
      |finiteCongruenceMass S δ N q| ≤ (D : ℝ) / q := by
    have hc : (S.filter fun p => Nat.ModEq q p N).card ≤ D / q := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      apply card_le_card_of_injOn (fun p : ℕ => N - p)
      · intro p hp
        obtain ⟨hpS, hpAP⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr
          ⟨hMap p hpS, (dvd_sub_iff_modEq_of_le (hS p hpS).1.le).mpr hpAP⟩
      · exact hinj.mono (Finset.filter_subset _ _)
    unfold finiteCongruenceMass
    calc
      _ ≤ ∑ p ∈ S.filter (fun p => Nat.ModEq q p N), |δ p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S.filter (fun p => Nat.ModEq q p N), (1 : ℝ) :=
        Finset.sum_le_sum (fun p hp => hδ p (Finset.mem_filter.mp hp).1)
      _ = ((S.filter fun p => Nat.ModEq q p N).card : ℝ) := by simp
      _ ≤ ((D / q : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ (D : ℝ) / q := by
        have hqpos : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp (hQ hq)).1
        exact (le_div_iff₀ hqpos).mpr (by exact_mod_cast Nat.div_mul_le_self D q)
  have hmean (q : ℕ) : |finiteCoprimeMass S δ q| ≤ (D : ℝ) := by
    unfold finiteCoprimeMass
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => Nat.Coprime p q), (1 : ℝ) :=
        Finset.sum_le_sum (fun p hp => hδ p (Finset.mem_filter.mp hp).1)
      _ ≤ (S.card : ℝ) := by
        simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
        exact card_le_card (Finset.filter_subset _ _)
      _ ≤ _ := hcard
  have hterm (q : ℕ) (hq : q ∈ Q) :
      |rho q * finitePrimitiveDiscrepancy S δ N q| ≤ (2 * (D : ℝ)) * (1 / q.totient) := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hρ q hq)).trans ?_
    unfold finitePrimitiveDiscrepancy
    have ht : (0 : ℝ) < q.totient := by
      exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp (hQ hq)).1
    have hqt : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    calc
      _ ≤ |finiteCongruenceMass S δ N q| + |finiteCoprimeMass S δ q / q.totient| :=
        abs_sub _ _
      _ ≤ (D : ℝ) / q + (D : ℝ) / q.totient := by
        rw [abs_div, abs_of_nonneg ht.le]
        exact add_le_add (hresidue q hq) (div_le_div_of_nonneg_right (hmean q) ht.le)
      _ ≤ (D : ℝ) / q.totient + (D : ℝ) / q.totient :=
        add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht hqt) le_rfl
      _ = _ := by ring
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ ∑ q ∈ Q, |rho q * finitePrimitiveDiscrepancy S δ N q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Q, (2 * (D : ℝ)) * (1 / q.totient) := Finset.sum_le_sum hterm
    _ = (2 * (D : ℝ)) * ∑ q ∈ Q, 1 / (q.totient : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (D : ℝ)) * (4 * (1 + Real.log (N : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [max_eq_right hNreal] using sum_reciprocal_totient_subset_le_log Q N hQ
    _ = _ := by ring

private theorem singleton_endpoint_payment (A N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (hN : 2 < N) (hEven : Even N) (hlog : 1 ≤ Real.log (N : ℝ))
    (hQ : Q ⊆ Icc 1 N) (hρ : ∀ q ∈ Q, |rho q| ≤ 1) :
    |primeProductSignedError 1 N N Q rho (singletonWeight N (fun _ => 1)) -
      primeProductSignedError 1 N N Q rho (singletonWeight N (jointSingletonUpper A N))| ≤
      16 * (N : ℝ) / Real.log (N : ℝ) ^ A := by
  let d := jointSingletonWidth A N
  let D := Nat.floor d
  let S := (chenPrimePrefix N).filter (fun p => N - p ≤ D)
  let δ (p : ℕ) := 1 - jointSingletonUpper A N p
  have hd : 0 < d := by dsimp [d, jointSingletonWidth]; positivity
  have hS (p : ℕ) (hp : p ∈ S) : p < N ∧ N - p ≤ D := by
    obtain ⟨hprefix, hnear⟩ := mem_filter.mp hp
    obtain ⟨hle, hprime⟩ := mem_chenPrimePrefix.mp hprefix
    refine ⟨lt_of_le_of_ne hle ?_, hnear⟩
    intro he
    subst p
    have htwo := hprime.even_iff.mp hEven
    omega
  have hδ (p : ℕ) (_ : p ∈ S) : |δ p| ≤ 1 := by
    have hb := smoothGateUpperStep_bounds d ((N : ℝ) - d - p)
    change |1 - smoothGateUpperStep d ((N : ℝ) - d - p)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hb.2)]
    linarith [hb.1]
  have hzero (p : ℕ) (hp : p ∈ chenPrimePrefix N) (hnot : p ∉ S) : δ p = 0 := by
    have hfar : D < N - p := lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨hp, h⟩))
    have hdist : d < ((N - p : ℕ) : ℝ) := (Nat.floor_lt (by positivity : 0 ≤ d)).mp hfar
    rw [Nat.cast_sub (mem_chenPrimePrefix.mp hp).1] at hdist
    change 1 - smoothGateUpperStep d ((N : ℝ) - d - p) = 0
    rw [smoothGateUpperStep_eq_one hd (by linarith), sub_self]
  have hEq :
      primeProductSignedError 1 N N Q rho (singletonWeight N (fun _ => 1)) -
        primeProductSignedError 1 N N Q rho (singletonWeight N (jointSingletonUpper A N)) =
      ∑ q ∈ Q, rho q * finitePrimitiveDiscrepancy S δ N q := by
    rw [singleton_signed_eq, singleton_signed_eq, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [← mul_sub, ← finitePrimitiveDiscrepancy_sub,
      finitePrimitiveDiscrepancy_eq_of_subset S (chenPrimePrefix N) δ N q
        (Finset.filter_subset _ _) hzero]
  rw [hEq]
  have hh := endpoint_window_error N D S Q rho δ hS hQ (by omega) hρ hδ
  have hD : (D : ℝ) ≤ d := Nat.floor_le hd.le
  have hlogpos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlog
  have hL : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
  calc
    _ ≤ 8 * (D : ℝ) * (1 + Real.log (N : ℝ)) := hh
    _ ≤ 8 * d * (2 * Real.log (N : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) hL (by positivity) (by positivity)
    _ = 16 * (N : ℝ) / Real.log (N : ℝ) ^ (A + 2) := by
      dsimp [d, jointSingletonWidth]
      rw [show A + 3 = (A + 2) + 1 by omega, pow_succ]
      field_simp [hlogpos.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hlog (by omega))

private theorem eventually_prime_mass_error (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |part3PrimeAPError N 1 1| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ A := by
  obtain ⟨B, hB, C, hC, hBV⟩ := part3_sum_abs_primeAPError_log_saving (A + 1 : ℕ)
    (by positivity)
  have hPower := tendsto_natCast_atTop_atTop.eventually
    (eventually_const_mul_log_rpow_le_rpow 1 B (1 / 2 : ℝ) (by norm_num))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hBV, hPower, eventually_one_le_nat_log] with N hBVN hPowerN hlog
  have hcut : 1 ≤ panModulusCutoff N B := by
    unfold panModulusCutoff
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _), one_mul]
    simpa only [one_mul] using hPowerN
  have h := hBVN 1 hcut {1} (by simp) N le_rfl
    (fun _ => 1) (by simp)
  calc
    _ ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (A + 1) := by
      simpa only [Finset.sum_singleton, Real.rpow_natCast] using h
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hlog (by omega))

private theorem sharp_li_recentre (N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (hN : 1 ≤ N) (hlog : 1 ≤ Real.log (N : ℝ))
    (hQ : Q ⊆ Icc 1 N) (hρ : ∀ q ∈ Q, |rho q| ≤ 1) :
    |(∑ q ∈ Q, rho q * chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q) -
      primeProductSignedError 1 N N Q rho (singletonWeight N (fun _ => 1))| ≤
      (8 * Real.log (N : ℝ)) * |part3PrimeAPError N 1 1| +
        (8 / Real.log 2) * Real.log (N : ℝ) ^ 2 := by
  let L := Real.log (N : ℝ)
  let E := part3PrimeAPError N 1 1
  have hRecenter (q : ℕ) :
      chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q -
        finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q =
        (E - chenPrimeDivisorCount N q) / q.totient := by
    rw [P3ExactCoprimePrimeBV.exact_prime_discrepancy_eq,
      part3PrimeAPError_target_eq_chenQuotientPrimeAPError]
    dsimp [E]
    ring
  have hA : (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤ 8 * L := by
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h := sum_reciprocal_totient_subset_le_log Q N hQ
    rw [max_eq_right hNreal] at h
    exact h.trans (by dsimp [L]; linarith)
  rw [singleton_signed_eq, ← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ Q, |rho q *
        (chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q -
          finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q)| := by
      simpa only [mul_sub] using
        (Finset.abs_sum_le_sum_abs (fun q => rho q *
          (chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q -
            finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q)) Q)
    _ ≤ ∑ q ∈ Q, (|E| + L / Real.log 2) * (1 / q.totient) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [hRecenter, abs_mul, abs_div,
        abs_of_nonneg (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ q.totient)]
      apply (mul_le_of_le_one_left (by positivity) (hρ q hq)).trans
      rw [one_div, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (chenPrimeDivisorCount_nonneg N q)]
      exact chenPrimeDivisorCount_le_log_center (mem_Icc.mp (hQ hq)).1 (mem_Icc.mp (hQ hq)).2
    _ = (|E| + L / Real.log 2) * ∑ q ∈ Q, 1 / (q.totient : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (|E| + L / Real.log 2) * (8 * L) := by
      apply mul_le_mul_of_nonneg_left hA
      exact add_nonneg (abs_nonneg _) (div_nonneg (by dsimp [L]; linarith) (Real.log_nonneg (by norm_num)))
    _ = _ := by dsimp [L, E]; ring

private theorem signed_zero_filter (Q : Finset ℕ) (rho f : ℕ → ℝ) :
    (∑ q ∈ Q.filter (fun q => rho q ≠ 0), rho q * f q) =
      ∑ q ∈ Q, rho q * f q := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hnot
  have hz : rho q = 0 := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨hq, hn⟩)
  rw [hz, zero_mul]

/-- For the actual original joint coefficient, the sharp high-modulus AP
error and the explicit smooth singleton test differ by an arbitrarily
small logarithmic error. The cutoff is the same on both sides. -/
theorem eventually_joint_highAP_sub_smoothSingleton_logAccuracy
    (A : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (n : ℕ) (eta : ℚ), 0 < eta → ∀ (nu eps : ℝ), 0 < nu → 0 < eps →
        eps < epsilonBudget n eta nu → ∀ (E : ℕ × ℕ → Prop) (cutoff : ℕ),
          let w := (N : ℝ) ^ (nu * eps ^ 2)
          let B := (N : ℝ) ^ (nu * eps)
          let Q := (jointSupport n N eta w E).filter (fun q => cutoff < q)
          let rho := jointPresievedSigma n N eta w B E
          |(∑ q ∈ Q, rho q * chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q) -
            primeProductSignedError 1 N N Q rho (jointSingletonSmoothWeight A N κ)| ≤
            C * (N : ℝ) / Real.log (N : ℝ) ^ A := by
  obtain ⟨C, hC, hPrime⟩ := eventually_prime_mass_error (A + 1)
  have hTrim := PrimeProductSmallTrim.eventually_small_trim_log_saving 1 A 0
    (M := 1) hκ zero_le_one
  have hPay := eventually_powerLog_le_logAccuracy (8 / Real.log 2) 0 2 A (by norm_num) 1 zero_lt_one
  refine ⟨8 * C + 18, by positivity, ?_⟩
  filter_upwards [hPrime, hTrim, hPay, eventually_one_le_nat_log, eventually_gt_atTop (2 : ℕ)]
    with N hPrimeN hTrimN hPayN hlog hN
  intro hEven n eta heta nu eps hnu heps he E cutoff w B Q rho
  let S := Q.filter (fun q => rho q ≠ 0)
  have hq (q : ℕ) (hqS : q ∈ S) :=
    actual_joint_arithmetic_support (by omega : 1 < N) heta hnu heps he E (mem_filter.mp hqS).2
  have hS : S ⊆ Icc 1 N := by
    intro q hqS
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hcap := Real.rpow_le_self_of_one_le hNreal (by norm_num : (153 / 256 : ℝ) ≤ 1)
    exact mem_Icc.mpr ⟨(hq q hqS).1, by exact_mod_cast (hq q hqS).2.2.2.2.le.trans hcap⟩
  have hρ (q : ℕ) (hqS : q ∈ S) : |rho q| ≤ 1 := (hq q hqS).2.2.2.1
  have hkeep (W : (Fin 1 → Fin (N + 1)) → ℝ) :
      primeProductSignedError 1 N N S rho W = primeProductSignedError 1 N N Q rho W :=
    signed_zero_filter Q rho _
  rw [← signed_zero_filter Q rho, ← hkeep]
  let sharp := primeProductSignedError 1 N N S rho (singletonWeight N (fun _ => 1))
  let smooth := primeProductSignedError 1 N N S rho (singletonWeight N (jointSingletonUpper A N))
  have hMid := sharp_li_recentre N S rho (by omega) hlog hS hρ
  have hUpper := singleton_endpoint_payment A N S rho hN hEven hlog hS hρ
  have hLower := hTrimN N S rho (singletonWeight N (jointSingletonUpper A N)) jointSingletonTrim
    (fun q hqS => mem_Ioc.mpr ⟨(mem_Icc.mp (hS hqS)).1, (mem_Icc.mp (hS hqS)).2⟩) hρ
    (by
      intro t _
      have hb := smoothGateUpperStep_bounds (jointSingletonWidth A N)
        ((N : ℝ) - jointSingletonWidth A N - (t 0).val)
      simpa only [singletonWeight, jointSingletonUpper, abs_of_nonneg hb.1, pow_zero, mul_one] using hb.2)
    (fun x => smoothGateUpperStep_bounds 1 (x - 2))
    (fun x hx => smoothGateUpperStep_eq_one zero_lt_one (sub_nonneg.mpr hx))
  have hLogPos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlog
  have hPrimePaid : (8 * Real.log (N : ℝ)) * |part3PrimeAPError N 1 1| ≤
      (8 * C) * N / Real.log (N : ℝ) ^ A := by
    refine (mul_le_mul_of_nonneg_left hPrimeN (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp [hLogPos.ne']
  have hDivPaid : (8 / Real.log 2) * Real.log (N : ℝ) ^ 2 ≤
      (N : ℝ) / Real.log (N : ℝ) ^ A := by
    simpa only [Real.rpow_zero, mul_one, one_mul] using hPayN
  have hTerm := (abs_sub_le _ sharp _).trans
    (add_le_add (hMid.trans (add_le_add hPrimePaid hDivPaid))
      ((abs_sub_le _ smooth _).trans (add_le_add hUpper hLower)))
  refine hTerm.trans_eq ?_
  ring

/-- Original C upper consumer with its paid centre, ordinary BV,
logarithmic-integral recentering, prime endpoint, and low product trim.
The remaining analytic term is the literal signed smooth singleton PP. -/
theorem eventually_original_joint_upper_with_smoothSingleton
    (reserve : ℝ) (hreserve : 0 < reserve) {κ : ℝ} (hκ : 0 < κ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (n : ℕ) (eta : ℚ), 0 < eta → ∀ (nu eps : ℝ), 0 < nu → 0 < eps →
        eps < epsilonBudget n eta nu → ∀ E : ℕ × ℕ → Prop,
          let w := (N : ℝ) ^ (nu * eps ^ 2)
          let B := (N : ℝ) ^ (nu * eps)
          let Q := (jointSupport n N eta w E).filter (fun q => panModulusCutoff N L < q)
          let rho := jointPresievedSigma n N eta w B E
          currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
            (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E, U11Adaptive.weight N t) +
            trueLogarithmicIntegral N * jointDensity n N eta w B E +
            primeProductSignedError 1 N N Q rho (jointSingletonSmoothWeight 3 N κ) +
            reserve * singularNormalization N := by
  obtain ⟨L, hL, hUpper⟩ :=
    eventually_original_joint_upper_centre_and_belowHalf_paid (reserve / 2) (half_pos hreserve)
  obtain ⟨C, hC, hTransfer⟩ := eventually_joint_highAP_sub_smoothSingleton_logAccuracy 3 hκ
  refine ⟨L, hL, ?_⟩
  filter_upwards [hUpper, hTransfer,
    p5z_eventually_logCube_le_singularNormalization C (reserve / 2) (half_pos hreserve)]
    with N hUpperN hTransferN hPayN
  intro hEven n eta heta nu eps hnu heps he E w B Q rho
  have hBound := hUpperN n eta heta nu eps hnu heps he E
  have h := hTransferN hEven n eta heta nu eps hnu heps he E (panModulusCutoff N L)
  let T := ∑ q ∈ Q, rho q * chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q
  let P := primeProductSignedError 1 N N Q rho (jointSingletonSmoothWeight 3 N κ)
  change _ ≤ _ + T + _ at hBound
  change |T - P| ≤ _ at h
  change _ ≤ _ + P + _
  linarith only [hBound, (le_abs_self (T - P)).trans (h.trans hPayN)]

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
