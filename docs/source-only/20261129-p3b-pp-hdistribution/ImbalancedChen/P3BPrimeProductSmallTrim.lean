import ImbalancedChen.Part3ProperPowerLogSaving
import Batteries.Tactic.OpenPrivate

/-!
The initial complete-product trim in frozen 1106, `coef:prime-product-insertion`.
The subtraction is on `primeProductSignedError` with the same modulus
coefficient, residue, and exact primitive coprime mean. The removed range
lies strictly below the complete-product diagonal for all large targets.
-/

namespace ImbalancedChen.Part3.PrimeProductSmallTrim
noncomputable section
open Classical Filter Finset
open scoped BigOperators Topology
open ProperPowerLogSaving
open private divisor_power_subpower from ImbalancedChen.Part3ProperPowerLogSaving

private theorem norm_productMass_le (k P b : ℕ) (hb : 0 < b)
    (V : (Fin k → Fin (P + 1)) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hV : ∀ t ∈ labelledPrimeTuples k P, |V t| ≤ M) :
    ‖finiteProductMass (labelledPrimeTuples k P) labelledProduct
      (fun t => (V t : ℂ)) b‖ ≤ M * (b.divisors.card : ℝ) ^ k := by
  let S := (labelledPrimeTuples k P).filter (fun t => labelledProduct t = b)
  rw [finiteProductMass, ← sum_filter]
  calc
    _ ≤ ∑ t ∈ S, ‖(V t : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ S, M := by
      apply sum_le_sum
      intro t ht
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hV t (mem_filter.mp ht).1
    _ = M * (S.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ _))).trans
        (card_labelledProduct_fibre_le k P b hb.ne')

/-- The estimate applies to the actual discarded weight
`W - W * χ(complete product / N^(1-κ))`. The threshold precedes the
carrier, modulus coefficients, prime bounds, and choice of the profile. -/
theorem eventually_small_trim_log_saving (k A D : ℕ) {κ M : ℝ}
    (hκ : 0 < κ) (hM : 0 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : ℕ) (Q : Finset ℕ) (ρ : ℕ → ℝ)
      (W : (Fin k → Fin (P + 1)) → ℝ) (χ : ℝ → ℝ),
      Q ⊆ Ioc 0 N → (∀ q ∈ Q, |ρ q| ≤ 1) →
      (∀ t ∈ labelledPrimeTuples k P, |W t| ≤ M * Real.log (N : ℝ) ^ D) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → (∀ x, 2 ≤ x → χ x = 1) →
      |primeProductSignedError k P N Q ρ W -
        primeProductSignedError k P N Q ρ
          (fun t => W t * χ ((labelledProduct t : ℝ) / (N : ℝ) ^ (1 - κ)))| ≤
        (N : ℝ) / Real.log (N : ℝ) ^ A := by
  let δ := κ / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T, hT, hτ⟩ := divisor_power_subpower k hδ
  obtain ⟨J, hJ, hdist⟩ := physical_dist_divisor_sup_pow_le 0
    (C := 1) (by norm_num) hδ
  have hcut := eventually_powerLog_le_logAccuracy
    2 (1 - κ) 0 0 (by linarith) (1 / 2) (by norm_num)
  have hsaving := eventually_powerLog_le_logAccuracy
    (2 * M * T * (J + 4)) (1 - κ / 2) (D + 2) A (by linarith) 1 zero_lt_one
  filter_upwards [hcut, hsaving, eventually_one_le_nat_log,
    eventually_ge_atTop (2 : ℕ)] with N hcutN hsavingN hlog hN
  intro P Q ρ W χ hQ hρ hW hχ hχone
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0 : ℝ) < N := by linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans hlog
  let x := (N : ℝ) ^ (1 - κ)
  have hx : 0 < x := Real.rpow_pos_of_pos hn0 _
  have hxN : 2 * x < N := by
    have ht : 2 * x ≤ (1 / 2 : ℝ) * N := by simpa [x] using hcutN
    linarith
  let U : ℕ := ⌊2 * x⌋₊
  let B := Icc 1 U
  let V (t : Fin k → Fin (P + 1)) := W t - W t * χ ((labelledProduct t : ℝ) / x)
  let c := finiteProductMass (labelledPrimeTuples k P) labelledProduct
    (fun t => (V t : ℂ))
  have hUB : U < N := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ 2 * x)).trans_lt hxN
  have hB : B ⊆ Icc 1 N := fun b hb =>
    mem_Icc.mpr ⟨(mem_Icc.mp hb).1, (mem_Icc.mp hb).2.trans hUB.le⟩
  have hV (t : Fin k → Fin (P + 1)) (ht : t ∈ labelledPrimeTuples k P) :
      |V t| ≤ M * Real.log (N : ℝ) ^ D := by
    have hh := hχ ((labelledProduct t : ℝ) / x)
    change |W t - W t * χ ((labelledProduct t : ℝ) / x)| ≤ _
    rw [← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (hW t ht)
  have hprod (t : Fin k → Fin (P + 1)) (ht : t ∈ labelledPrimeTuples k P)
      (hv : (V t : ℂ) ≠ 0) : labelledProduct t ∈ B := by
    apply mem_Icc.mpr
    refine ⟨Finset.prod_pos (fun i _ => ((mem_filter.mp ht).2 i).pos), ?_⟩
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 2 * x)).2
    by_contra! hh
    have hs := hχone _ ((le_div_iff₀ hx).2 hh.le)
    exact hv (by simp [V, hs])
  have hd0 : c N = 0 := by
    apply sum_eq_zero
    intro t ht
    split_ifs with htN
    · by_contra hne
      have hb := hprod t ht hne
      rw [htN] at hb
      exact (not_le_of_gt hUB) (mem_Icc.mp hb).2
    · rfl
  let R := 2 * x * (M * Real.log (N : ℝ) ^ D * (T * (N : ℝ) ^ δ))
  have hmass : (∑ b ∈ B, ‖c b‖) ≤ R := by
    calc
      _ ≤ ∑ _b ∈ B, M * Real.log (N : ℝ) ^ D * (T * (N : ℝ) ^ δ) := by
        apply sum_le_sum
        intro b hb
        have hbN : (b : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp (hB hb)).2
        refine (norm_productMass_le k P b (mem_Icc.mp hb).1 V _ ?_ hV).trans ?_
        · positivity
        exact mul_le_mul_of_nonneg_left ((hτ b (mem_Icc.mp hb).1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hbN hδ.le)
            hT.le)) (by positivity)
      _ = (B.card : ℝ) * (M * Real.log (N : ℝ) ^ D * (T * (N : ℝ) ^ δ)) := by
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ R := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa [B, Nat.card_Icc] using (Nat.floor_le (by positivity : 0 ≤ 2 * x))
  let d := (B.erase N).sup (fun b => (Nat.dist b N).divisors.card)
  have hqd : ∀ q ∈ Q, ‖(ρ q : ℂ)‖ ≤ (1 : ℝ) * (q.divisors.card : ℝ) ^ (0 : ℕ) := by
    intro q hq
    simpa only [Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one] using hρ q hq
  have hd : (d : ℝ) ≤ J * (N : ℝ) ^ δ := by
    simpa [d] using hdist N (by omega) B (by simpa using hB)
  have hmean : SignedModulusPayment.meanMass Q (fun q => (ρ q : ℂ)) ≤
      4 * Real.log (N : ℝ) ^ 2 := by
    have h := (modulus_masses_le_divisor_moments 0 Q (fun q => (ρ q : ℂ))
      (Cρ := 1) (R := (N : ℝ)) zero_le_one hn (by simpa using hQ) hqd).2
    refine h.trans ?_
    norm_num only [one_mul, pow_zero, Nat.mul_one]
    have hsum : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hsum) (by positivity :
      0 ≤ 2 * Real.log (N : ℝ) + (1 + Real.log (N : ℝ)))]
  have herr : ‖finiteProductSignedError B Q N (fun q => (ρ q : ℂ)) c‖ ≤
      R * ((d : ℝ) + SignedModulusPayment.meanMass Q (fun q => (ρ q : ℂ))) := by
    simpa [finiteProductSignedError, finiteProductKernel] using
      SignedModulusPayment.signedError_norm_le_budget B Q N 0 d (fun q => (ρ q : ℂ))
        c (Cρ := 1) (Rdiag := 0) zero_le_one hqd
        (fun b hb hbN => le_sup (f := fun t => (Nat.dist t N).divisors.card)
          (mem_erase.mpr ⟨hbN, hb⟩)) hmass (by rw [hd0, norm_zero])
  have hfactor : (d : ℝ) + SignedModulusPayment.meanMass Q (fun q => (ρ q : ℂ)) ≤
      (J + 4) * (N : ℝ) ^ δ * Real.log (N : ℝ) ^ 2 := by
    have hp : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hn hδ.le
    have hl : 1 ≤ Real.log (N : ℝ) ^ 2 := one_le_pow₀ hlog
    calc
      _ ≤ J * (N : ℝ) ^ δ + 4 * Real.log (N : ℝ) ^ 2 := add_le_add hd hmean
      _ ≤ J * (N : ℝ) ^ δ * Real.log (N : ℝ) ^ 2 +
          (4 * Real.log (N : ℝ) ^ 2) * (N : ℝ) ^ δ :=
        add_le_add (le_mul_of_one_le_right (by positivity) hl)
          (le_mul_of_one_le_right (by positivity) hp)
      _ = _ := by ring
  have heq : finiteProductSignedError B Q N (fun q => (ρ q : ℂ)) c =
      ((primeProductSignedError k P N Q ρ W -
        primeProductSignedError k P N Q ρ
          (fun t => W t * χ ((labelledProduct t : ℝ) / x)) : ℝ) : ℂ) := by
    rw [finiteProductSignedError_fibres _ _ _ _ _ _ _ hprod]
    unfold primeProductSignedError
    push_cast
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro t _
    dsimp only [V, finiteProductKernel]
    push_cast
    split_ifs <;> simp only [Complex.ofReal_zero, Complex.ofReal_one] <;> ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at herr
  refine herr.trans ((mul_le_mul_of_nonneg_left hfactor (by dsimp [R]; positivity)).trans ?_)
  calc
    R * ((J + 4) * (N : ℝ) ^ δ * Real.log (N : ℝ) ^ 2) =
        (2 * M * T * (J + 4)) * (N : ℝ) ^ (1 - κ / 2) * Real.log (N : ℝ) ^ (D + 2) := by
      have hexp : 1 - κ / 2 = (1 - κ) + δ + δ := by dsimp [δ]; ring
      rw [hexp, Real.rpow_add hn0, Real.rpow_add hn0, pow_add]
      dsimp [R, x]
      ring
    _ ≤ _ := by simpa only [one_mul] using hsavingN

end
end ImbalancedChen.Part3.PrimeProductSmallTrim
