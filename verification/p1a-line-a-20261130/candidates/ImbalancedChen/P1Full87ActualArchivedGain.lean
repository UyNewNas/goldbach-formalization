import ImbalancedChen.P1Full87ActualIntegralGain
import ImbalancedChen.P4AOriginalFull87SavedGain

/-!
SOURCE_ONLY / UNCOMPILED. The second import is the original finite-data
integral chain, not a verified supplier in this branch's manifest.
The terminal below must NOT be marked complete until that chain is
certified and replayed. No numerical bound is introduced as a premise.

F030 -> F032: cash the original eight ledger slots, with the two winner9
increments counted once, using the accepted actual ordinary gain.  Do not
attach a separate positive presieve to each gain in the telescope.
-/
namespace ImbalancedChen.P1Full87ActualArchivedGain
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1Full87ActualFiniteEighth (parent6 policy)
open P4AOriginalFull87HistoryCore (width)
open P4AOriginalVariableFifthPhysicalLedger (raw)
open P2OriginalCertificateBudget (savingLower)

theorem exists_original_eight_slot_ordinary_gain (eps : ℝ) (heps : 0 < eps) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ n0 : ℕ, ∀ n ≥ n0,
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
    ∀ chi : ℝ, 0 < chi → chi ≤ (e:ℝ)/10 →
    ∃ m0 : ℕ, ∃ N0 : ℕ, 2 ≤ N0 ∧
    ∀ d : OriginalData, d.e = e → d.chi = chi →
      m0 ≤ d.m → d.omega ≤ 1/100 →
    ∀ m N : ℕ, N0 ≤ N → Even N → ∀ f : Bool,
    ∀ cap : ℕ, ∀ z : ℝ, (N:ℝ)^mu ≤ z → z ≤ (cap:ℝ) →
      ((∑ j : Fin 8, savingLower ⟨14+j.val,by omega⟩ : ℚ) : ℝ) - eps <
        (raw (parent6 d m N f) N cap 0 z - raw (policy (width r) n d m N f) N cap 0 z) *
          Real.log (N:ℝ) / singularSeries N := by
  obtain ⟨r0,hr0⟩ :=
    P1Full87ActualIntegralGain.exists_ordinary_source_gain eps heps
  refine ⟨r0,?_⟩
  intro r hr
  obtain ⟨n0,hn0⟩ := hr0 r hr
  refine ⟨n0,?_⟩
  intro n hn
  obtain ⟨e0,he0,h⟩ := hn0 n hn
  refine ⟨e0,he0,?_⟩
  intro e he hee chi hchi hchie
  obtain ⟨m0,N0,hN0,ha⟩ := h e he hee chi hchi hchie
  refine ⟨m0,N0,hN0,?_⟩
  intro d hde hdc hdm hom m N hN hEven f cap z hz hcap
  exact (sub_le_sub_right
    P4AOriginalFull87SavedGain.original_eight_slot_sum_le_integral eps).trans_lt
      (ha d hde hdc hdm hom m N hN hEven f cap z hz hcap)

end
end ImbalancedChen.P1Full87ActualArchivedGain
