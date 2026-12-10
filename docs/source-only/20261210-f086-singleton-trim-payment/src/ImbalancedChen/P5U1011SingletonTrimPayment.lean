import ImbalancedChen.P5U1011SingletonPrimeTrimCharts
import ImbalancedChen.P3BM001ResidueSubpower
import ImbalancedChen.TotientReciprocalBudget

namespace ImbalancedChen.P5Z.U1011SingletonTrimPayment
noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts

/-- The literal rank-one residual, with the same signed modulus weight.
Y is only a containing cutoff, not a replacement for the prime carrier.
The nonzero differences are bounded by N; the exact coprime mean is paid
using the already established reciprocal-totient budget. -/
theorem trim_residual_finite
    (N Y : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ) (κ : ℝ)
    (hY : Y < N) (hcut : 2 * (N : ℝ) ^ (1-κ) ≤ Y)
    (hQ : Q ⊆ Finset.Icc 1 N) (hρ : ∀ q ∈ Q, |rho q| ≤ 1)
    (M : ℝ) (hM : 0 ≤ M)
    (hτ : ∀ d : ℕ, 0 < d → d ≤ N → (d.divisors.card : ℝ) ≤ M) :
    |primeProductSignedError 1 N N Q rho
      (fun p => 1-primeTrim N κ (labelledProduct p : ℝ))| ≤
      (Y : ℝ) * (M + 4 * (1 + Real.log (max 1 (N : ℝ)))) := by
  let S := (labelledPrimeTuples 1 N).filter (fun p => (p 0).val ≤ Y)
  let w := fun p : Fin 1 → Fin (N+1) => 1-primeTrim N κ (labelledProduct p : ℝ)
  let K := fun (q : ℕ) (p : Fin 1 → Fin (N+1)) =>
    (if Nat.ModEq q (labelledProduct p) N then (1 : ℝ) else 0) -
    (if Nat.Coprime (labelledProduct p) q then (1 : ℝ) else 0) / (q.totient : ℝ)
  have hprod (p : Fin 1 → Fin (N+1)) : labelledProduct p = (p 0).val := by
    simp [labelledProduct]
  have hzero (p : Fin 1 → Fin (N+1)) (hp : p ∈ labelledPrimeTuples 1 N)
      (hn : p ∉ S) : w p = 0 := by
    have hy : Y < (p 0).val := by
      by_contra! h
      exact hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    dsimp [w]
    rw [hprod]
    exact primeTrim_residual_zero (by omega : 0 < N)
      (hcut.trans (Nat.cast_le.mpr hy.le))
  have hweight (p : Fin 1 → Fin (N+1)) : |w p| ≤ 1 := by
    unfold w primeTrim
    have h₁ := Real.smoothTransition.nonneg
      ((labelledProduct p : ℝ) / (N : ℝ) ^ (1-κ)-1)
    have h₂ := Real.smoothTransition.le_one
      ((labelledProduct p : ℝ) / (N : ℝ) ^ (1-κ)-1)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hcard : S.card ≤ Y := by
    let f : (Fin 1 → Fin (N+1)) → ℕ := fun p => (p 0).val
    have hinj : Function.Injective f := by
      intro a b h
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact Fin.ext h
    have hsub : S.image f ⊆ Finset.Icc 1 Y := by
      intro n hn
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
      have hh := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hh.1).2 0 |>.one_le,hh.2⟩
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injective S hinj).symm
      _ ≤ (Finset.Icc 1 Y).card := Finset.card_le_card hsub
      _ = Y := by simp
  have hrec : (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤
      4 * (1 + Real.log (max 1 (N : ℝ))) := sum_reciprocal_totient_subset_le_log Q N hQ
  have hpoint (p : Fin 1 → Fin (N+1)) (hp : p ∈ S) :
      (∑ q ∈ Q, |rho q| * |K q p|) ≤ M + 4 * (1 + Real.log (max 1 (N : ℝ))) := by
    have hpN : (p 0).val < N := (Finset.mem_filter.mp hp).2.trans_lt hY
    have hsub : Q.filter (fun q => Nat.ModEq q (labelledProduct p) N) ⊆
        (N-(p 0).val).divisors := by
      intro q hq
      have hm := (Finset.mem_filter.mp hq).2
      rw [hprod] at hm
      exact Nat.mem_divisors.mpr ⟨(dvd_sub_iff_modEq_of_le hpN.le).mpr hm,by omega⟩
    have hcong : (∑ q ∈ Q, if Nat.ModEq q (labelledProduct p) N then (1 : ℝ) else 0) ≤ M := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hτ _ (by omega) (by omega))
    calc
      _ ≤ ∑ q ∈ Q, ((if Nat.ModEq q (labelledProduct p) N then (1 : ℝ) else 0) +
          1 / (q.totient : ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hh : |K q p| ≤ (if Nat.ModEq q (labelledProduct p) N then (1 : ℝ) else 0) +
            1 / (q.totient : ℝ) := by
          unfold K
          split_ifs <;> simp [abs_of_nonneg (show 0 ≤ (q.totient : ℝ) from Nat.cast_nonneg _)]
          all_goals first | positivity | exact (abs_sub _ _).trans (by simp [abs_of_nonneg (show 0 ≤ (q.totient : ℝ)⁻¹ from by positivity)])
        exact (mul_le_mul_of_nonneg_right (hρ q hq) (abs_nonneg _)).trans (by simpa only [one_mul] using hh)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hcong hrec
  have heq : primeProductSignedError 1 N N Q rho w =
      ∑ p ∈ S, ∑ q ∈ Q, rho q * (w p * K q p) := by
    unfold primeProductSignedError
    change (∑ q ∈ Q, rho q * ∑ p ∈ labelledPrimeTuples 1 N, w p * K q p) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← Finset.mul_sum]
    congr 1
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    rw [hzero p hp hn,zero_mul]
  change |primeProductSignedError 1 N N Q rho w| ≤ _
  rw [heq]
  have hB : 0 ≤ M + 4 * (1 + Real.log (max 1 (N : ℝ))) :=
    add_nonneg hM (mul_nonneg (by norm_num) (by linarith [Real.log_nonneg (le_max_left (1 : ℝ) (N : ℝ))]))
  calc
    _ ≤ ∑ p ∈ S, |∑ q ∈ Q, rho q * (w p * K q p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (M + 4 * (1 + Real.log (max 1 (N : ℝ)))) := by
      apply Finset.sum_le_sum
      intro p hp
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ q ∈ Q, |rho q| * |K q p| := by
          apply Finset.sum_le_sum
          intro q hq
          rw [abs_mul,abs_mul]
          gcongr
          exact (mul_le_mul_of_nonneg_right (hweight p) (abs_nonneg (K q p))).trans_eq (one_mul _)
        _ ≤ _ := hpoint p hp
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hB

end
end ImbalancedChen.P5Z.U1011SingletonTrimPayment
