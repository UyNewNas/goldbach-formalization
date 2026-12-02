import ImbalancedChen.P3BActualModeSelectedFibres
import ImbalancedChen.P3BActualNormalizedOccurrenceCore
import ImbalancedChen.P3BActualSmoothCarrierWidening
import ImbalancedChen.P3BActualMellinConvolution
import Mathlib.Tactic

/-! The selected occurrence is put back into the original owned word.
Consequently the actual coordinate and complete-product caps are
automatic on nonzero selected fibres of an occupied chart. -/

namespace ImbalancedChen.P3BSelectedFibreSupport

noncomputable section
open scoped BigOperators ArithmeticFunction Topology
open Filter
open Finset Part3
open P3BActualHBSelectedOccurrence P3BActualNormalizedOccurrences
open P3BActualModeSelectedFibres P3BActualSmoothFourierInsertion
open P3BActualSmoothBlockOrders P3BActualSmoothRoughCutoff P3BActualSmoothCarrierWidening
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow

private theorem raw_eraseIdx (z y : ℝ) (rs : List Role) (bs : List Block) (i : ℕ) :
    (occurrenceFactors z y rs bs).eraseIdx i =
      occurrenceFactors z y (rs.eraseIdx i) (bs.eraseIdx i) := by
  induction rs generalizing bs i with
  | nil => simp [occurrenceFactors]
  | cons r rs ih =>
    cases bs with
    | nil => simp [occurrenceFactors]
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i =>
        change occurrenceFactor z y r b ::
          (occurrenceFactors z y rs bs).eraseIdx i =
          occurrenceFactor z y r b :: occurrenceFactors z y (rs.eraseIdx i) (bs.eraseIdx i)
        rw [ih bs i]

private theorem restore_owned_word (bs : List Block) (ps : List ℕ)
    (i n : ℕ) (hi : i < bs.length)
    (hn : Owns (bs[i]'hi) n)
    (hps : List.Forall₂ Owns (bs.eraseIdx i) ps) :
    ∃ qs : List ℕ, List.Forall₂ Owns bs qs ∧ qs.prod = n * ps.prod := by
  induction bs generalizing ps i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      exact ⟨n :: ps, List.Forall₂.cons hn hps, rfl⟩
    | succ i =>
      cases ps with
      | nil =>
        change List.Forall₂ Owns (b :: bs.eraseIdx i) [] at hps
        cases hps
      | cons u us =>
        change List.Forall₂ Owns (b :: bs.eraseIdx i) (u :: us) at hps
        cases hps with
        | cons hu htail =>
          have hi' : i < bs.length := by simpa using hi
          obtain ⟨qs, hqs, hprod⟩ := ih us i hi' hn htail
          exact ⟨u :: qs, List.Forall₂.cons hu hqs, by simp only [List.prod_cons, hprod]; ac_rfl⟩

/-- A nonzero selected arithmetic summand has a genuine assignment
to all original occurrence blocks, with exactly its group product. -/
theorem selectedArithmeticContribution_nonzero_owned_word
    (z y : ℝ) (order : Fin 3) (row : List Block)
    (hlen : row.length = 2 * (order.val + 1)) (i : Fin row.length) (d : ℕ × ℕ)
    (hd : selectedArithmeticContribution z y order row hlen i d ≠ 0) :
    ∃ ps : List ℕ, List.Forall₂ Owns row ps ∧ ps.prod = d.1 * d.2 := by
  let rs := roles order.val
  have hrlen : rs.length = row.length := (roles_length order.val).trans hlen.symm
  let r := rs[i.val]'(by rw [hrlen]; exact i.isLt)
  have hprod : blockValue z y r (row[i.val]'i.isLt) d.1 *
      ((occurrenceFactors z y rs row).eraseIdx i.val).prod d.2 ≠ 0 := by
    intro hz
    apply hd
    change orderScalar order * (blockValue z y r (row[i.val]'i.isLt) d.1 *
      ((occurrenceFactors z y rs row).eraseIdx i.val).prod d.2) = 0
    rw [hz, mul_zero]
  obtain ⟨hFirst, hRest⟩ := mul_ne_zero_iff.mp hprod
  have hOwn : Owns (row[i.val]'i.isLt) d.1 := by
    by_contra hn
    exact hFirst (if_neg hn)
  have hNormalized :
      (normalizedOccurrenceFactors z y (rs.eraseIdx i.val) (row.eraseIdx i.val)).prod d.2 ≠ 0 := by
    rw [raw_eraseIdx, occurrenceFactors_prod_apply_eq_scalar_mul] at hRest
    exact (mul_ne_zero_iff.mp hRest).2
  have hLenErase : (rs.eraseIdx i.val).length = (row.eraseIdx i.val).length := by
    rw [List.length_eraseIdx_of_lt (show i.val < rs.length from hrlen.symm ▸ i.isLt),
      List.length_eraseIdx_of_lt i.isLt, hrlen]
  obtain ⟨ps, hps, hpsProd⟩ := normalizedOccurrenceFactors_nonzero_owned_word z y
    (rs.eraseIdx i.val) (row.eraseIdx i.val) hLenErase d.2 hNormalized
  obtain ⟨qs, hqs, hqsProd⟩ := restore_owned_word row ps i.val d.1 i.isLt hOwn hps
  exact ⟨qs, hqs, hqsProd.trans (congrArg (fun x => d.1 * x) hpsProd)⟩

/-- On an occupied chart, a nonzero pair of actual selected coefficients
lies on the true widened complete-product carrier. No choice of Q or rho
is needed to prove this support fact. -/
theorem selected_pair_product_mem_widenedCarrier
    {K N : ℕ} {b kappa width : ℝ} (hN : 2 ≤ N) (hwidth : 0 < width)
    {j : Fin 2 → ℕ} {order : Fin 2 → Fin 3} {pair : List Block × List Block}
    {t : Fin 2 → Fin (N + 1)} (hOcc : blockPairWeight K b kappa width N j order pair t ≠ 0)
    (h₀ : pair.1.length = 2 * ((order 0).val + 1))
    (h₁ : pair.2.length = 2 * ((order 1).val + 1))
    (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length) (d₀ d₁ : ℕ × ℕ)
    (hd₀ : selectedArithmeticContribution (chartRoughness K j)
      ((2 * (2 : ℝ)^j 0)^(1/3 : ℝ)) (order 0) pair.1 h₀ i₀ d₀ ≠ 0)
    (hd₁ : selectedArithmeticContribution (chartRoughness K j)
      ((2 * (2 : ℝ)^j 1)^(1/3 : ℝ)) (order 1) pair.2 h₁ i₁ d₁ ≠ 0) :
    d₀.1 * d₀.2 * (d₁.1 * d₁.2) ∈ widenedCarrier width N := by
  obtain ⟨p₀, hp₀, hprod₀⟩ := selectedArithmeticContribution_nonzero_owned_word _ _ _ _ h₀ i₀ d₀ hd₀
  obtain ⟨p₁, hp₁, hprod₁⟩ := selectedArithmeticContribution_nonzero_owned_word _ _ _ _ h₁ i₁ d₁ hd₁
  simpa only [hprod₀, hprod₁] using owned_complete_product_mem_widenedCarrier hN hwidth hOcc hp₀ hp₁


/-- The two original coordinate caps in the selected-fibre expression
are redundant after the common occupied-chart threshold. -/
theorem eventually_selected_pair_products_le_target
    (K : ℕ) {b kappa width a : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (ha : 0 < a) (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (t : Fin 2 → Fin (N+1)),
      blockPairWeight K b kappa width N j order pair t ≠ 0 →
      ∀ (h₀ : pair.1.length = 2 * ((order 0).val + 1))
        (h₁ : pair.2.length = 2 * ((order 1).val + 1))
        (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length) (d₀ d₁ : ℕ × ℕ),
        selectedArithmeticContribution (chartRoughness K j)
          ((2 * (2 : ℝ)^j 0)^(1/3 : ℝ)) (order 0) pair.1 h₀ i₀ d₀ ≠ 0 →
        selectedArithmeticContribution (chartRoughness K j)
          ((2 * (2 : ℝ)^j 1)^(1/3 : ℝ)) (order 1) pair.2 h₁ i₁ d₁ ≠ 0 →
        d₀.1 * d₀.2 ≤ N ∧ d₁.1 * d₁.2 ≤ N := by
  filter_upwards [eventually_owned_group_products_le_target K hb hwidth ha hgap] with N hN
  intro j order pair t hOcc h₀ h₁ i₀ i₁ d₀ d₁ hd₀ hd₁
  obtain ⟨p₀, hp₀, hprod₀⟩ := selectedArithmeticContribution_nonzero_owned_word _ _ _ _ h₀ i₀ d₀ hd₀
  obtain ⟨p₁, hp₁, hprod₁⟩ := selectedArithmeticContribution_nonzero_owned_word _ _ _ _ h₁ i₁ d₁ hd₁
  simpa only [hprod₀, hprod₁] using hN j order pair t hOcc p₀ p₁ hp₀ hp₁

end
end ImbalancedChen.P3BSelectedFibreSupport

#print axioms ImbalancedChen.P3BSelectedFibreSupport.selectedArithmeticContribution_nonzero_owned_word
#print axioms ImbalancedChen.P3BSelectedFibreSupport.selected_pair_product_mem_widenedCarrier


#print axioms ImbalancedChen.P3BSelectedFibreSupport.eventually_selected_pair_products_le_target
