import ImbalancedChen.P1Full87ActualTaggedCoefficient
import ImbalancedChen.P1OriginalFourthArchiveWireSource
import ImbalancedChen.P3BCoprimeMeanPrimeBudget
import ImbalancedChen.PowerErrorBudget
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-!
# F044 on the actual Full87 tagged coefficient

This is the correction in argument.tex, eq:current-coprime-correction.
The two masses use a fixed finite family of original labelled prime tuples.
The limsup is along even natural targets and is bounded by the finite real
constant J. Extended reals retain the meaning of an unbounded limsup.
-/

namespace ImbalancedChen.P3BActualCoprimeMeanCorrection

noncomputable section
open Filter Topology Part3
open scoped BigOperators
open P1OriginalFourthArchiveWireSource
open P1HistoricalFifthCommonSourceData (sourceData)
open P4AOriginalFull87HistoryCore (width)

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

/-- Actual original-fourth Full87 coprime correction for a fixed finite labelled family.
Return both the weighted prime-slot bound and its small-o consequence
on the frozen singular-normalization scale. -/
theorem eventually_original_full87_coprime_correction
    {ι : Type*} (family : Finset ι) (rank : ι → ℕ) (rankBound : ℕ)
    (hRank : ∀ i ∈ family, rank i ≤ rankBound)
    (r n : ℕ) (e : ℚ) (he : 0 ≤ e) (q0 : ℕ) (chi omega : ℝ) (m : ℕ)
    (nu beta aStar J : ℝ) (hnu : 0 < nu) (hbeta : 0 < beta)
    (hbetaCap : nu * beta < 1 / 1000) (haStar : 0 < aStar)
    (P : ι → ℕ → ℕ)
    (W : (i : ι) → (N : ℕ) → (Fin (rank i) → Fin (P i N + 1)) → ℝ)
    (hW : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ i ∈ family, ∀ t ∈ labelledPrimeTuples (rank i) (P i N), 0 ≤ W i N t)
    (hRough : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ i ∈ family, ∀ t ∈ labelledPrimeTuples (rank i) (P i N), W i N t ≠ 0 →
        ∀ j : Fin (rank i), (N : ℝ) ^ aStar ≤ ((t j).val : ℝ))
    (hMass : Filter.limsup (fun N : ℕ =>
        (((Real.log (N : ℝ) / (N : ℝ)) *
          (∑ i ∈ family, ∑ t ∈ labelledPrimeTuples (rank i) (P i N), W i N t) : ℝ) :
            EReal))
        (atTop ⊓ Filter.principal {N : ℕ | Even N}) ≤ (J : EReal)) :
    let d := sourceData originalRows4 originalAdmission4 e q0 chi omega
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
      let X (N : ℕ) :=
        ∑ i ∈ family, ∑ t ∈ labelledPrimeTuples (rank i) (P i N), W i N t
      let Xq (N q : ℕ) :=
        ∑ i ∈ family, ∑ t ∈ labelledPrimeTuples (rank i) (P i N),
          if Nat.Coprime (labelledProduct t) q then W i N t else 0
      let E (N : ℕ) :=
        let w := (N : ℝ) ^ (nu * beta^2)
        let z := (N : ℝ) ^ (19/96 : ℝ)
        let L := (N : ℝ) ^ (nu * beta)
        let Q := P4AUpperTaggedBetaAttachment.support N N w z
        let rho := P1Full87ActualTaggedCoefficient.rho (width r) n d m N N w z tau L
        ∑ q ∈ Q, rho q * ((Xq N q - X N) / (Nat.totient q : ℝ))
      (∀ᶠ N : ℕ in atTop, Even N →
        |E N| ≤ 8 * (rankBound : ℝ) * X N * (N : ℝ)^(-aStar) * (1 + Real.log (N : ℝ))) ∧
      (∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
        |E N| ≤ tolerance * singularNormalization N) := by
  classical
  intro d
  have heData : 0 ≤ d.e := by
    change (0 : ℚ) ≤ e
    exact he
  obtain ⟨tau0, hTau0, hSupport⟩ :=
    P1Full87ActualTaggedSupport.data_physical_range (width r) n d heData m
      (nu * beta^2) (nu * beta) (mul_pos hnu (sq_pos_of_pos hbeta)) hbetaCap
  refine ⟨tau0, hTau0, ?_⟩
  intro tau ht htau X Xq E
  have hPower : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ aStar :=
    ((tendsto_rpow_atTop haStar).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ))
  have hFinite : ∀ᶠ N : ℕ in atTop, Even N →
      |E N| ≤ 8 * (rankBound : ℝ) * X N * (N : ℝ)^(-aStar) * (1 + Real.log (N : ℝ)) := by
    filter_upwards [hW, hRough, hPower, eventually_ge_atTop (2 : ℕ)] with N hWn hRn hp hN
    intro hEven
    let w := (N : ℝ) ^ (nu * beta^2)
    let z := (N : ℝ) ^ (19/96 : ℝ)
    let L := (N : ℝ) ^ (nu * beta)
    let Q := P4AUpperTaggedBetaAttachment.support N N w z
    let rho := P1Full87ActualTaggedCoefficient.rho (width r) n d m N N w z tau L
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hTheta : (N : ℝ) ^ (599/1000 : ℝ) ≤ (N : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNreal
        (by norm_num : (599/1000 : ℝ) ≤ 1)
    have hQ : ∀ q ∈ Q, rho q ≠ 0 → 0 < q ∧ q ≤ N := by
      intro q hq hnz
      have hsf := P4AUpperTaggedBetaAttachment.support_squarefree N N w z hq
      have hB := (hSupport tau ht htau).2 N N hN z
        (P1Full87ActualCompilerReads.tag (width r) n d m N) q hnz
      exact ⟨Nat.pos_of_ne_zero hsf.ne_zero, by exact_mod_cast hB.le.trans hTheta⟩
    have hAbs : ∀ q ∈ Q, |rho q| ≤ 1 := fun q _ =>
      P4AUpperTaggedBetaAttachment.rho_abs_le_one _ _ _ _ _ _ _ _ _
    let Erow (i : ι) (q : ℕ) :=
      rho q * (((∑ t ∈ labelledPrimeTuples (rank i) (P i N),
        if Nat.Coprime (labelledProduct t) q then W i N t else 0) -
        (∑ t ∈ labelledPrimeTuples (rank i) (P i N), W i N t)) / (Nat.totient q : ℝ))
    have hSum : E N = ∑ i ∈ family, ∑ q ∈ Q, Erow i q := by
      change (∑ q ∈ Q, rho q * ((Xq N q - X N) / (Nat.totient q : ℝ))) = _
      calc
        _ = ∑ q ∈ Q, ∑ i ∈ family, Erow i q := by
          apply Finset.sum_congr rfl
          intro q _
          dsimp only [Xq, X, Erow]
          rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
        _ = _ := Finset.sum_comm
    rw [hSum]
    calc
      _ ≤ ∑ i ∈ family, |∑ q ∈ Q, Erow i q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ family, 8 * (rankBound : ℝ) *
          (∑ t ∈ labelledPrimeTuples (rank i) (P i N), W i N t) *
          (N : ℝ)^(-aStar) * (1 + Real.log (N : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hRow := labelled_coprime_correction_le_power_budget Q rho hN hp hQ hAbs
          (W i N) (hWn hEven i hi) (hRn hEven i hi)
        refine hRow.trans ?_
        have hm : 0 ≤ ∑ t ∈ labelledPrimeTuples (rank i) (P i N), W i N t :=
          Finset.sum_nonneg (hWn hEven i hi)
        have hLog := Real.log_nonneg hNreal
        have hk : (rank i : ℝ) ≤ rankBound := by exact_mod_cast hRank i hi
        apply mul_le_mul_of_nonneg_right _ (add_nonneg zero_le_one hLog)
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk (by norm_num)) hm
      _ = _ := by simp only [X, Finset.mul_sum, Finset.sum_mul]
  refine ⟨hFinite, ?_⟩
  intro tolerance hTolerance
  have hMassAbove : ∀ᶠ N : ℕ in atTop, Even N →
      (Real.log (N : ℝ) / (N : ℝ)) * X N ≤ J + 1 := by
    have hstrict : (J : EReal) < ((J + 1 : ℝ) : EReal) :=
      EReal.coe_lt_coe (lt_add_of_pos_right J zero_lt_one)
    have hbound := eventually_lt_of_limsup_lt (hMass.trans_lt hstrict)
    rw [Filter.eventually_inf_principal] at hbound
    exact hbound.mono fun N hn hEven => (EReal.coe_lt_coe_iff.mp (hn hEven)).le
  let C := max 0 (J + 1)
  have hC : 0 ≤ C := le_max_left _ _
  have hLog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  have hSmall := eventually_powerLog_le_singularNormalization
    (16 * (rankBound : ℝ) * C) (1 - aStar) 0 (by linarith only [haStar])
    tolerance hTolerance
  filter_upwards [hFinite, hMassAbove, hLog, hSmall,
    eventually_ge_atTop (2 : ℕ)] with N hFn hMn hl hSn hN
  intro hEven
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLogpos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hl
  have hMassBound : X N ≤ C * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hm : (Real.log (N : ℝ) / (N : ℝ)) * X N ≤ J + 1 := hMn hEven
    calc
      _ = ((Real.log (N : ℝ) / (N : ℝ)) * X N) * ((N : ℝ) / Real.log (N : ℝ)) := by
        field_simp [hNpos.ne', hLogpos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hm.trans (le_max_right _ _))
        (div_nonneg hNpos.le hLogpos.le)
  have hPowId : (N : ℝ) ^ (1 - aStar) = (N : ℝ) * (N : ℝ)^(-aStar) := by
    rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
  have hRatio : (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ 2 :=
    (div_le_iff₀ hLogpos).mpr (by linarith only [hl])
  calc
    |E N| ≤ _ := hFn hEven
    _ ≤ 8 * (rankBound : ℝ) * (C * ((N : ℝ) / Real.log (N : ℝ))) *
        (N : ℝ)^(-aStar) * (1 + Real.log (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith only [hl])
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
      exact mul_le_mul_of_nonneg_left hMassBound (by positivity)
    _ = (8 * (rankBound : ℝ) * C * (N : ℝ)^(1 - aStar)) *
        ((1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) := by rw [hPowId]; ring
    _ ≤ (8 * (rankBound : ℝ) * C * (N : ℝ)^(1 - aStar)) * 2 :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = (16 * (rankBound : ℝ) * C) * (N : ℝ)^(1 - aStar) *
        (Real.log (N : ℝ))^(0 : ℕ) := by ring
    _ ≤ _ := hSn

end
end ImbalancedChen.P3BActualCoprimeMeanCorrection
