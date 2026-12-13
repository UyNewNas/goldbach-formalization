import ImbalancedChen.ActualPrimeFineWordMultiplicity

/-! F043.6.roles / F043.word.rev1: retain occurrence identities and
each admissible total order before applying the full-word normalization.
This module does not identify the physical marked family with these orders. -/

namespace ImbalancedChen.F043V4

noncomputable section
open scoped Classical BigOperators

/-- A permutation sends each original role occurrence to its descending
prime rank. It must preserve the fine label and every required strict order. -/
def allowedOrders {k : ℕ} (label : Fin k → ℕ)
    (precedes : Fin k → Fin k → Prop) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter (fun σ =>
    (∀ i, label (σ i) = label i) ∧
    (∀ i j, precedes i j → σ i < σ j))

def assignment {k : ℕ} (p : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    Fin k → ℕ := fun i => p (σ i)

/-- Distinct ranks in a squarefree sorted word give distinct role assignments. -/
theorem assignment_injective {k : ℕ} (p : Fin k → ℕ)
    (hp : Function.Injective p) : Function.Injective (assignment p) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  exact hp (congrFun h i)

/-- Each admissible rank assignment retains its occurrence identity;
there is no quotient by a residual factorial at this step. -/
theorem allowed_assignment_iff {k : ℕ} (label : Fin k → ℕ)
    (precedes : Fin k → Fin k → Prop) (p : Fin k → ℕ)
    (hp : Function.Injective p) (a : Fin k → ℕ) :
    a ∈ (allowedOrders label precedes).image (assignment p) ↔
      ∃! σ, σ ∈ allowedOrders label precedes ∧ assignment p σ = a := by
  constructor
  · intro ha
    obtain ⟨σ, hσ, heq⟩ := Finset.mem_image.mp ha
    refine ⟨σ, ⟨hσ, heq⟩, ?_⟩
    intro τ hτ
    exact assignment_injective p hp (hτ.2.trans heq.symm)
  · rintro ⟨σ, hσ, _⟩
    exact Finset.mem_image.mpr ⟨σ, hσ.1, hσ.2⟩

/-- Apply the existing actual full-word normalization to the sum of
individual allowed orders. Their weights may differ: no free-marked
multiplicity or common weight is presumed. The caller must bind the
rank labels and order-specific weight to the physical marked source. -/
theorem actualFineWord_order_scalar {N : ℕ} (hN : 1 ≤ N)
    {τ : ℝ} (hτ : 0 ≤ τ) (input : List ℕ)
    (horder : input.Pairwise (· ≥ ·))
    (label : Fin input.length → ℕ)
    (precedes : Fin input.length → Fin input.length → Prop)
    (r : ℕ) (c : ℝ) (H : Equiv.Perm (Fin input.length) → ℕ → ℝ) :
    (c / (actualPrimeFineWordMultiplicity input : ℝ)) *
        (∑ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input,
          (ArithmeticFunction.moebius (r * ps.prod) : ℝ) *
            (∑ σ ∈ allowedOrders label precedes, H σ ps.prod)) =
      c * ∑ n ∈ ((actualPrimeSlotBox (actualPrimeFineLabelFinset N τ) input).filter
        List.SortedGT).image List.prod,
        (ArithmeticFunction.moebius (r * n) : ℝ) *
          (∑ σ ∈ allowedOrders label precedes, H σ n) := by
  exact actualPrimeFineWord_original_scalar hN hτ input horder r c
    (fun n => ∑ σ ∈ allowedOrders label precedes, H σ n)

#print axioms assignment_injective
#print axioms allowed_assignment_iff
#print axioms actualFineWord_order_scalar

end
end ImbalancedChen.F043V4

