import ImbalancedChen.P5RoughSquarePowerPayment
import ImbalancedChen.Part3PrimeProductChartTransfer
import ImbalancedChen.BoundaryArbitraryLog

/-!
# Collision payment for the marked modulus tensor

Frozen 1106, `coef:collision`. The complete modulus is the product of a
squarefree small-prime factor and a product of marked and residual rough slots.
Dropping its squarefree restriction in the analytic discrepancy changes the
sum by a fixed power saving. The two terms use the same signed coefficient,
actual residue and coprime mean, including on the product diagonal.
-/

namespace ImbalancedChen.Part3.MarkedModulusCollision

open Classical Filter Finset
open scoped BigOperators Topology
open P5Z.RoughSquareWeightedBudget P5Z.RoughSquarePowerPayment

noncomputable section

private theorem exists_rough_square {q : ℕ} {w : ℝ} (h : ¬Squarefree q)
    (hfactors : ∃ e d : ℕ, q = e * d ∧ Squarefree e ∧
      ∀ p : ℕ, p.Prime → p ∣ d → w ≤ (p : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ w ≤ (p : ℝ) ∧ p ^ 2 ∣ q := by
  obtain ⟨e, d, rfl, he, hd⟩ := hfactors
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hp2⟩ := h
  refine ⟨p, hp, hd p hp ?_, by simpa only [pow_two] using hp2⟩
  by_contra hpd
  have hcop := (hp.coprime_iff_not_dvd.mpr hpd).pow_left 2
  have hpe := hcop.dvd_of_dvd_mul_right (by simpa only [pow_two] using hp2)
  exact Nat.squarefree_iff_prime_squarefree.mp he p hp (by simpa only [pow_two] using hpe)

private theorem card_congruent_le (Y a q : ℕ) :
    (((Icc 1 Y).filter (fun b => b ≡ a [MOD q])).card : ℝ) ≤
      (Y : ℝ) / q + 1 := by
  have hcard : ((Icc 1 Y).filter (fun b => b ≡ a [MOD q])).card ≤ Y / q + 1 := by
    rw [← card_range (Y / q + 1)]
    apply card_le_card_of_injOn (fun b : ℕ => b / q)
    · intro b hb
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Icc.mp (mem_filter.mp hb).1).2))
    · intro b hb c hc hbc
      change b / q = c / q at hbc
      have hbrem : b % q = a % q := (mem_filter.mp hb).2
      have hcrem : c % q = a % q := (mem_filter.mp hc).2
      calc
        b = b % q + q * (b / q) := (Nat.mod_add_div b q).symm
        _ = c % q + q * (c / q) := by rw [hbrem, hcrem, hbc]
        _ = c := Nat.mod_add_div c q
  exact (by exact_mod_cast hcard :
    (((Icc 1 Y).filter (fun b => b ≡ a [MOD q])).card : ℝ) ≤
      ((Y / q : ℕ) : ℝ) + 1).trans (add_le_add_left (Nat.cast_div_le) _)

private theorem sum_kernel_norm_le (Y a q : ℕ) :
    (∑ b ∈ Icc 1 Y, ‖finiteProductKernel q a b‖) ≤
      (Y : ℝ) / q + 1 + (Y : ℝ) / q.totient := by
  have hsplit (b : ℕ) :
      ‖finiteProductKernel q a b‖ ≤
        (if b ≡ a [MOD q] then (1 : ℝ) else 0) + 1 / (q.totient : ℝ) := by
    unfold finiteProductKernel
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs <;> simp
    · rw [norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      split_ifs <;> simp
  refine (sum_le_sum (fun b _ => hsplit b)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  simpa only [mul_one_div] using add_le_add_left (card_congruent_le Y a q)
    ((Y : ℝ) / q.totient)

/-- Finite bound for the change in the actual discrepancy, after summing
all three factors over their complete modulus (q). The cap is on that
complete modulus, and (c) is the coefficient of the complete product. -/
theorem norm_signedError_sub_squarefree_le (Y D a : ℕ) (Q : Finset ℕ) (ρ c : ℕ → ℂ)
    {w R M : ℝ} (hw : 1 < w) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hc : ∀ b ∈ Icc 1 Y, ‖c b‖ ≤ M)
    (hQ : Q ⊆ Icc 1 D) (hρ : ∀ q ∈ Q, ‖ρ q‖ ≤ R)
    (hfactors : ∀ q ∈ Q, ρ q ≠ 0 → ∃ e d : ℕ, q = e * d ∧ Squarefree e ∧
      ∀ p : ℕ, p.Prime → p ∣ d → w ≤ (p : ℝ)) :
    ‖finiteProductSignedError (Icc 1 Y) Q a ρ c -
      finiteProductSignedError (Icc 1 Y) (Q.filter Squarefree) a ρ c‖ ≤
      R * M * (((D : ℝ) + Y * logBudget D * (1 + 2 * logBudget D)) / (w - 1)) := by
  let active := Q.filter (fun q => ¬Squarefree q ∧ ρ q ≠ 0)
  have hexact :
      finiteProductSignedError (Icc 1 Y) Q a ρ c -
      finiteProductSignedError (Icc 1 Y) (Q.filter Squarefree) a ρ c =
      finiteProductSignedError (Icc 1 Y) active a ρ c := by
    unfold finiteProductSignedError active
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    by_cases hs : Squarefree q
    · simp [hs]
    · by_cases hz : ρ q = 0 <;> simp [hs, hz]
  have hsub : active ⊆ roughSquareExceptions D w := by
    intro q hq
    obtain ⟨hqQ, hn, hz⟩ := mem_filter.mp hq
    obtain ⟨hq1, hqD⟩ := mem_Icc.mp (hQ hqQ)
    exact mem_roughSquareExceptions.mpr ⟨hq1, hqD, exists_rough_square hn (hfactors q hqQ hz)⟩
  rw [hexact]
  unfold finiteProductSignedError
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ active, R * M * ((Y : ℝ) / q + 1 + (Y : ℝ) / q.totient) := by
      apply sum_le_sum
      intro q hq
      have hinner : ‖∑ b ∈ Icc 1 Y, c b * finiteProductKernel q a b‖ ≤
          M * ((Y : ℝ) / q + 1 + (Y : ℝ) / q.totient) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ b ∈ Icc 1 Y, M * ‖finiteProductKernel q a b‖ := by
            apply sum_le_sum
            intro b hb
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hc b hb) (norm_nonneg _)
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_kernel_norm_le Y a q) hM
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hρ q (mem_filter.mp hq).1) hinner (norm_nonneg _) hR
    _ ≤ ∑ q ∈ roughSquareExceptions D w,
        R * M * ((Y : ℝ) / q + 1 + (Y : ℝ) / q.totient) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (rough_square_kernel_budget D hw (Nat.cast_nonneg Y))
        (mul_nonneg hR hM)


/-- The threshold is uniform in all marked rows and all retained modes.
Fixed constants and small power envelopes cover label multiplicities. -/
theorem eventually_norm_signedError_sub_squarefree_log_saving
    (A : ℕ) {ω C Cρ Cc : ℝ} (hω : 0 < ω)
    (hCρ : 0 ≤ Cρ) (hCc : 0 ≤ Cc) :
    ∀ᶠ N : ℕ in atTop, ∀ (Y D a : ℕ) (Q : Finset ℕ) (ρ c : ℕ → ℂ),
      (Y : ℝ) ≤ C * N → D ≤ N → Q ⊆ Icc 1 D →
      (∀ b ∈ Icc 1 Y, ‖c b‖ ≤ Cc * (N : ℝ) ^ (ω / 4)) →
      (∀ q ∈ Q, ‖ρ q‖ ≤ Cρ * (N : ℝ) ^ (ω / 4)) →
      (∀ q ∈ Q, ρ q ≠ 0 → ∃ e d : ℕ, q = e * d ∧ Squarefree e ∧
        ∀ p : ℕ, p.Prime → p ∣ d → (N : ℝ) ^ ω ≤ (p : ℝ)) →
      ‖finiteProductSignedError (Icc 1 Y) Q a ρ c -
        finiteProductSignedError (Icc 1 Y) (Q.filter Squarefree) a ρ c‖ ≤
        (N : ℝ) / Real.log (N : ℝ) ^ A := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_presieve_kernel_power_payment 1 ω (ω / 4) zero_le_one hω (by positivity),
    eventually_powerLog_le_logAccuracy (2 * Cρ * Cc * (1 + C)) (1 - ω / 4)
      0 A (by linarith) 1 zero_lt_one] with N hN hbudget hlog
  intro Y D a Q ρ c hY hD hQ hc hρ hfactors
  have hDreal : (D : ℝ) ≤ N := by exact_mod_cast hD
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hw : 1 < (N : ℝ) ^ ω := Real.one_lt_rpow hN1 hω
  have hR : 0 ≤ Cρ * (N : ℝ) ^ (ω / 4) := by positivity
  have hM : 0 ≤ Cc * (N : ℝ) ^ (ω / 4) := by positivity
  have hDY : (D : ℝ) + (Y : ℝ) ≤ (1 + C) * N := by
    rw [add_mul, one_mul]
    exact add_le_add hDreal hY
  have hpay := hbudget.2 D (Y : ℝ) (by simpa only [Real.rpow_one] using hDreal)
    (Nat.cast_nonneg _)
  have hpow :
      (N : ℝ) ^ (ω / 4) * (N : ℝ) ^ (ω / 4) * N * (N : ℝ) ^ (ω / 4 - ω) =
        (N : ℝ) ^ (1 - ω / 4) := by
    calc
      _ = (N : ℝ) ^ (ω / 4) * (N : ℝ) ^ (ω / 4) * (N : ℝ) ^ (1 : ℝ) *
          (N : ℝ) ^ (ω / 4 - ω) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hNp, ← Real.rpow_add hNp, ← Real.rpow_add hNp]
        congr 1
        ring
  refine (norm_signedError_sub_squarefree_le Y D a Q ρ c hw hR hM hc hQ hρ hfactors).trans ?_
  calc
    _ ≤ (Cρ * (N : ℝ) ^ (ω / 4)) * (Cc * (N : ℝ) ^ (ω / 4)) *
        (2 * ((D : ℝ) + Y) * (N : ℝ) ^ (ω / 4 - ω)) :=
      mul_le_mul_of_nonneg_left hpay (mul_nonneg hR hM)
    _ ≤ (Cρ * (N : ℝ) ^ (ω / 4)) * (Cc * (N : ℝ) ^ (ω / 4)) *
        (2 * ((1 + C) * N) * (N : ℝ) ^ (ω / 4 - ω)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDY (by norm_num))
          (Real.rpow_nonneg hNp.le _)) (mul_nonneg hR hM)
    _ = (2 * Cρ * Cc * (1 + C)) * ((N : ℝ) ^ (ω / 4) * (N : ℝ) ^ (ω / 4) *
        N * (N : ℝ) ^ (ω / 4 - ω)) := by ring
    _ ≤ _ := by
      rw [hpow]
      simpa only [pow_zero, mul_one, one_mul] using hlog


private theorem marked_sum_eq_modulus_fibres {ι : Type*} (S : Finset ι)
    (q : ι → ℕ) (v : ι → ℂ) (f : ℕ → ℂ) (select : ℕ → Prop)
    [DecidablePred select] [DecidablePred (fun i => select (q i))] :
    (∑ i ∈ S with select (q i), v i * f (q i)) =
      ∑ n ∈ S.image q with select n, finiteProductMass S q v n * f n := by
  classical
  have heq (n : ℕ) :
      (if select n then finiteProductMass S q v n * f n else 0) =
        ∑ i ∈ S, if q i = n ∧ select n then v i * f n else 0 := by
    by_cases hn : select n
    · simp only [hn, if_true, and_true, finiteProductMass, sum_mul, ite_mul, zero_mul]
    · simp [hn]
  simp only [sum_filter]
  simp_rw [heq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single (q i)]
  · simp
  · intro n _ hne
    simp [Ne.symm hne]
  · exact fun hn => (hn (mem_image_of_mem q hi)).elim

/-- Collision payment on the labelled modulus sum itself. Here each mark
includes the tuple of slots in all three groups and its small beta factor.
Every mark retains its own signed weight, including marks that produce
the same complete modulus. -/
theorem eventually_marked_tensor_remove_squarefree
    {ι : Type*} (A : ℕ) {ω C Cρ Cc : ℝ} (hω : 0 < ω)
    (hCρ : 0 ≤ Cρ) (hCc : 0 ≤ Cc) :
    ∀ᶠ N : ℕ in atTop, ∀ (Y D a : ℕ) (S : Finset ι)
      (small rough : ι → ℕ) (v : ι → ℂ) (c : ℕ → ℂ),
      let q := fun i => small i * rough i
      let discrepancy := fun n => ∑ b ∈ Icc 1 Y, c b * finiteProductKernel n a b
      (Y : ℝ) ≤ C * N → D ≤ N →
      (∀ i ∈ S, q i ∈ Icc 1 D ∧ Squarefree (small i) ∧
        ∀ p : ℕ, p.Prime → p ∣ rough i → (N : ℝ) ^ ω ≤ (p : ℝ)) →
      (∀ b ∈ Icc 1 Y, ‖c b‖ ≤ Cc * (N : ℝ) ^ (ω / 4)) →
      (∀ n ∈ S.image q, ‖finiteProductMass S q v n‖ ≤ Cρ * (N : ℝ) ^ (ω / 4)) →
      ‖(∑ i ∈ S, v i * discrepancy (q i)) -
        (∑ i ∈ S with Squarefree (q i), v i * discrepancy (q i))‖ ≤
        (N : ℝ) / Real.log (N : ℝ) ^ A := by
  filter_upwards [eventually_norm_signedError_sub_squarefree_log_saving
    (C := C) A hω hCρ hCc] with N hN
  intro Y D a S small rough v c q discrepancy hY hD hdata hc hρ
  have hfull : (∑ i ∈ S, v i * discrepancy (q i)) =
      ∑ n ∈ S.image q, finiteProductMass S q v n * discrepancy n := by
    simpa only [filter_true] using marked_sum_eq_modulus_fibres S q v discrepancy (fun _ => True)
  rw [hfull, marked_sum_eq_modulus_fibres S q v discrepancy Squarefree]
  change ‖finiteProductSignedError (Icc 1 Y) (S.image q) a (finiteProductMass S q v) c -
    finiteProductSignedError (Icc 1 Y) ((S.image q).filter Squarefree) a
      (finiteProductMass S q v) c‖ ≤ _
  have hQ : S.image q ⊆ Icc 1 D := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact (hdata i hi).1
  refine hN Y D a (S.image q) (finiteProductMass S q v) c hY hD hQ hc hρ ?_
  intro n hn _
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
  exact ⟨small i, rough i, rfl, (hdata i hi).2⟩

end
end ImbalancedChen.Part3.MarkedModulusCollision
