# G3 S1 original owner eligibility — minimal replay 2026-12-10

Base 93e159cb0ce3737f47fcc0ce3c929662690b657c. OPEN / pending exact replay. Source blobs 317508aad4940b15e1bb65a1a723021407f25e44 and d6b1ad41c3bbecb951f918f070c8c974031d42f1. The original eligible predicate retains membership in selectedFifthCells, literal gateCheck, and exact log mesh cell; owner predicate is reused from ActualDomination. Only original eligible definition and eligible_iff_ownerEligible theorem extracted. ActualDomination object hash pinned; use original read-only C/G19 and package roots. No new assumptions, no proof changes, no broader source family. Task 83b8edf8c4884383addf14bc44ad9aa5, initial queued, 2 CPU, 10000 MiB, 13 GiB available gate, single Lean thread, 145s internal deadline. Require successful terminal status, original axiom report and object hash. No new acceptance at scheduling. Full module build and independent kernel review remain open.

```lean
import ActualDomination
namespace ImbalancedChen.P1OriginalVariableFifthContinuation
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope HistoricalThirdCoarse P1OriginalVariableFourthContinuation
open P1OriginalCoarseFifthContinuation P2OriginalFourthCapProducerInterface
def eligible (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (r : FifthRow m) (t : Point5) : Prop :=
  r.cell ∈ selectedFifthCells e chi m omega J5 ∧
    gateCheck e m r = true ∧
      t ∈ logPrimeMeshCell 0 (19 / 96) m r.cell
end
end ImbalancedChen.P1OriginalVariableFifthContinuation

namespace ImbalancedChen.P1ActualVariableFifthProfiles
noncomputable section
open Filter Topology Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation
open P1OriginalVariableFifthContinuation
theorem eligible_iff_ownerEligible (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (t : Point5) (ht : t ∈ logPrimeMeshCell 0 (19 / 96) m j) (r : FifthRow m) :
    eligible e chi m omega J5 r t ↔ ownerEligible e m j r := by
  constructor
  · intro hr
    exact ⟨logPrimeMeshCell_unique (by norm_num : (0 : ℝ) ≤ 19 / 96) hr.2.2 ht,
      hr.2.1⟩
  · rintro ⟨hcell, hgate⟩
    exact ⟨hcell.symm ▸ hj, hgate, hcell.symm ▸ ht⟩
#print axioms eligible_iff_ownerEligible
end
end ImbalancedChen.P1ActualVariableFifthProfiles
```

Next: old4_exponent_on_fifth_cell, checking actual namespace of inherited4/exponent4 and original seed dictionary before extracting missing definitions. Do not confuse coarse level5 with original variable fifth level5. No F/S1 closure.
