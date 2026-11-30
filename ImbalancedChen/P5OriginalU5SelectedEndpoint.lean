import ImbalancedChen.P5OriginalU5SelectedTailSupport
import ImbalancedChen.P5OriginalPrimeEndpointLogPayment

/-!
# Sharp endpoint of the original selected U5 singleton

The sharp prime prefix differs from the smooth prime test plus its lower
trim only in the upper collar. The selected physical coefficient and live
tail carrier are the same in all three signed primitive sums.
-/

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open Filter
open scoped Classical BigOperators
open P2OriginalPairSourceReceiver P2OriginalSelectedPairNativeData
open P2OriginalLowerWholeBoxBranchSelect (CandidateBank)
open P5OriginalPrimeEndpoint P5S1SingletonPP

def singletonLowerTrimWeight (Y : ℕ) (smooth : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p ≤ Y then 1 - smooth p else 0

/-- For an upper collar of width at most `ceil (N/log(N)^(A+3))`, the
signed sharp-to-smooth correction has logarithmic accuracy `A`. The
lower-prime trim is retained as its own signed same-coefficient sum. -/
theorem eventually_selected_primitiveComplement_endpoint_paid (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (R : PairRange) (mesh : ℕ) (bank : CandidateBank mesh)
        (buffer : ℚ) (β B : ℝ) (D Y : ℕ) (smooth : ℕ → ℝ),
        0 ≤ buffer → buffer ≤ 1 / 1000 → 0 < β → β < 1 / 8 →
        attachmentNu * β ≤ (buffer : ℝ) → Y ≤ N →
        D ≤ Nat.ceil ((N : ℝ) / Real.log (N : ℝ) ^ (A + 3)) →
        (∀ p ∈ chenPrimePrefix (2 * N), 0 ≤ smooth p ∧ smooth p ≤ 1) →
        (∀ p ∈ chenPrimePrefix (2 * N), Y < p → p ≤ N → smooth p = 1) →
        (∀ p ∈ chenPrimePrefix (2 * N), N + D < p → smooth p = 0) →
        |primitiveClassicalComplement B N β (selectedPolicy R bank buffer false N) -
          (Part3.primeProductSignedError 1 (2 * N) N
            (liveClassicalTailModuli B N β (selectedPolicy R bank buffer false N))
            (physicalRho N β (selectedPolicy R bank buffer false N))
            (singletonWeight (2 * N) smooth) +
           Part3.primeProductSignedError 1 (2 * N) N
            (liveClassicalTailModuli B N β (selectedPolicy R bank buffer false N))
            (physicalRho N β (selectedPolicy R bank buffer false N))
            (singletonWeight (2 * N) (singletonLowerTrimWeight Y smooth)))| ≤
          40 * (N : ℝ) / Real.log (N : ℝ) ^ A := by
  filter_upwards [eventually_log_window_cost_le A, eventually_ge_atTop (3 : ℕ)] with N hcost hN
  intro heven R mesh bank buffer β B D Y smooth hb hb' hβ hβ8 halloc hYN hD hsmooth hmiddle htail
  let P := selectedPolicy R bank buffer false N
  let Q := liveClassicalTailModuli B N β P
  let ρ := physicalRho N β P
  let S := (chenPrimePrefix (2 * N)).filter (fun p => distance N p ≤ D)
  let sharp : ℕ → ℝ := fun p => if p ≤ N then 1 else 0
  let patched : ℕ → ℝ := fun p => smooth p + singletonLowerTrimWeight Y smooth p
  have hS : S ⊆ chenPrimePrefix (2 * N) := Finset.filter_subset _ _
  have hwindow : ∀ p ∈ S, p ≠ N ∧ distance N p ≤ D := by
    intro p hp
    obtain ⟨hprime, hdist⟩ := Finset.mem_filter.mp hp
    refine ⟨?_, hdist⟩
    intro heq
    have hprimeN : Nat.Prime N := heq ▸ (mem_chenPrimePrefix.mp hprime).2
    have := hprimeN.even_iff.mp heven
    omega
  have hagree : ∀ p ∈ chenPrimePrefix (2 * N), p ∉ S → sharp p = patched p := by
    intro p hp hout
    have hdist : ¬distance N p ≤ D := fun h => hout (Finset.mem_filter.mpr ⟨hp, h⟩)
    by_cases hpY : p ≤ Y
    · simp only [sharp, patched, singletonLowerTrimWeight, if_pos hpY, if_pos (hpY.trans hYN)]
      ring
    · by_cases hpN : p ≤ N
      · simp [sharp, patched, singletonLowerTrimWeight, hpY, hpN,
          hmiddle p hp (Nat.lt_of_not_ge hpY) hpN]
      · have hfar : N + D < p := by
          simp only [distance, if_neg hpN] at hdist
          omega
        simp [sharp, patched, singletonLowerTrimWeight, hpY, hpN, htail p hp hfar]
  have hdelta : ∀ p ∈ S, |sharp p - patched p| ≤ 1 := by
    intro p hp
    have hsharpRange : 0 ≤ sharp p ∧ sharp p ≤ 1 := by
      dsimp [sharp]
      split_ifs <;> norm_num
    have hpRange : 0 ≤ patched p ∧ patched p ≤ 1 := by
      by_cases hpY : p ≤ Y
      · simp only [patched, singletonLowerTrimWeight, if_pos hpY]
        constructor <;> linarith
      · simpa [patched, singletonLowerTrimWeight, hpY] using hsmooth p (hS hp)
    exact abs_le.mpr ⟨by linarith [hsharpRange.1, hpRange.2], by linarith [hsharpRange.2, hpRange.1]⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQΘ := liveClassicalTailModuli_selected_subset_cap R bank buffer hb hb' hβ hβ8 halloc B
    (show 2 ≤ N by omega)
  have hQ : Q ⊆ Finset.Icc 1 N := by
    intro q hq
    obtain ⟨hpos, hupper⟩ := Finset.mem_Icc.mp (hQΘ hq)
    have hpow : (N : ℝ) ^ (599 / 1000 : ℝ) ≤ N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
        (show (599 / 1000 : ℝ) ≤ 1 by norm_num)
    have hupperReal : (q : ℝ) ≤ (N : ℝ) ^ (599 / 1000 : ℝ) :=
      (Nat.cast_le.mpr hupper).trans (Nat.floor_le (by positivity))
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.cast_le.mp (hupperReal.trans hpow)⟩
  have hrho : ∀ q ∈ Q, |ρ q| ≤ 1 := by
    intro q hq
    exact physicalRho_abs_le_one P (attachment_gates (show 2 ≤ N by omega) hβ hβ8).2.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hsharpOriginal : primitiveClassicalComplement B N β P =
      Part3.primeProductSignedError 1 (2 * N) N Q ρ (singletonWeight (2 * N) sharp) := by
    rw [primitiveClassicalComplement_eq_singletonPP, primeProductSignedError_singleton_eq,
      primeProductSignedError_singleton_eq]
    apply Finset.sum_congr rfl
    intro q _
    exact congrArg (fun x => ρ q * x)
      (prefix_truncation_discrepancy_eq (2 * N) N N q (by omega)).symm
  have hsplit : Part3.primeProductSignedError 1 (2 * N) N Q ρ (singletonWeight (2 * N) patched) =
      Part3.primeProductSignedError 1 (2 * N) N Q ρ (singletonWeight (2 * N) smooth) +
      Part3.primeProductSignedError 1 (2 * N) N Q ρ
        (singletonWeight (2 * N) (singletonLowerTrimWeight Y smooth)) := by
    rw [primeProductSignedError_singleton_eq, primeProductSignedError_singleton_eq,
      primeProductSignedError_singleton_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [← mul_add, ← finitePrimitiveDiscrepancy_add]
  change |primitiveClassicalComplement B N β P -
    (Part3.primeProductSignedError 1 (2 * N) N Q ρ (singletonWeight (2 * N) smooth) +
      Part3.primeProductSignedError 1 (2 * N) N Q ρ
        (singletonWeight (2 * N) (singletonLowerTrimWeight Y smooth)))| ≤ _
  rw [hsharpOriginal, ← hsplit,
    singleton_test_difference_eq_endpoint (2 * N) N S Q ρ sharp patched hS hagree]
  have hmean : (∑ q ∈ Q, |ρ q| / (Nat.totient q : ℝ)) ≤ 4 * (1 + Real.log (N : ℝ)) := by
    have hbudget := sum_reciprocal_totient_subset_le_log Q N hQ
    rw [max_eq_right hN1] at hbudget
    refine le_trans ?_ hbudget
    exact Finset.sum_le_sum fun q hq => div_le_div_of_nonneg_right (hrho q hq) (Nat.cast_nonneg _)
  have hDlog : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
    by_cases hD0 : D = 0
    · simpa only [hD0, Nat.cast_zero, Real.log_zero] using Real.log_nonneg hN1
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0))
        (Nat.cast_le.mpr (hcost D hD).1)
  have hdiv := (sum_divisors_card_le_log D).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDlog) (Nat.cast_nonneg D))
  have hmeanNonneg : 0 ≤ ∑ q ∈ Q, |ρ q| / (Nat.totient q : ℝ) := by positivity
  calc
    _ ≤ 2 * (∑ n ∈ Finset.Icc 1 D, (n.divisors.card : ℝ)) +
        (S.card : ℝ) * ∑ q ∈ Q, |ρ q| / (Nat.totient q : ℝ) :=
      abs_signed_primitive_endpoint_le S Q ρ _ N D hwindow hrho hdelta
    _ ≤ 2 * ((D : ℝ) * (1 + Real.log (N : ℝ))) +
        (2 * (D : ℝ)) * (4 * (1 + Real.log (N : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hdiv (by norm_num))
        (mul_le_mul (endpoint_card_le S N D hwindow) hmean hmeanNonneg (by positivity))
    _ = 10 * (D : ℝ) * (1 + Real.log (N : ℝ)) := by ring
    _ ≤ _ := (hcost D hD).2

end

end ImbalancedChen.P5OriginalU5CausalFinite
