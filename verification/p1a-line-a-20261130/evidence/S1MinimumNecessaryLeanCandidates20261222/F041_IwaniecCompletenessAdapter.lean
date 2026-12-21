import ImbalancedChen.Part3ActualLogHeightTests
import ImbalancedChen.Part3AllNormalizedCuspAnnihilator
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! S1 F041.M.complete, source candidate, not a compilation receipt.
Iwaniec (3.16), Theorem 4.7 is supplied as a HilbertBasis of the
orthogonal complement of the named smooth incomplete Eisenstein vectors,
with the SAME quotient representatives used by the trace and the packet.
No external hApprox, hComplete or F041 signed distribution is assumed. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory
open scoped MatrixGroups Topology
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b SmoothZeroHeightSeedProfiles20261026b

def s1SmoothIncompleteEisensteinSpan (N : ℕ) [NeZero N] :
    Submodule ℂ (QuotientL2 N) :=
  Submodule.span ℂ (Set.range (fun gψ : SL(2, ℤ) × SmoothHeightSeed =>
    frameZeroSeedL2 N (NeZero.pos N) gψ.1 gψ.2.toHeightSeed))

theorem s1_allFrame_le_smoothIncompleteEisensteinPerp (N : ℕ) [NeZero N] :
    allFrameCuspSubspace N (NeZero.pos N) ≤
      (s1SmoothIncompleteEisensteinSpan N)ᗮ := by
  intro v hv
  have hz := (mem_allFrameCuspSubspace_iff N (NeZero.pos N) v).mp hv
  have hspan : s1SmoothIncompleteEisensteinSpan N ≤ (ℂ ∙ v)ᗮ := by
    unfold s1SmoothIncompleteEisensteinSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, ψ⟩, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hz g ψ.toHeightSeed)
  apply (Submodule.mem_orthogonal (s1SmoothIncompleteEisensteinSpan N) v).mpr
  intro u hu
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan hu)

/-- The project-relevant Iwaniec typing, for one fixed level and the exact
same native representatives. b is the external classical Hilbert basis;
hb names its vectors in the project's actual quotient measure. -/
theorem s1_hComplete_of_iwaniecSmoothEisensteinBasis
    {ι : Type*} (N : ℕ) [NeZero N]
    (U : ι → Gamma0OrbitSpace N → ℂ)
    (hU : ∀ r, MemLp (U r) 2 (carrierPushforward N))
    (b : HilbertBasis ι ℂ ((s1SmoothIncompleteEisensteinSpan N)ᗮ))
    (hb : ∀ r, (b r : QuotientL2 N) = (hU r).toLp (U r)) :
    allFrameCuspSubspace N (NeZero.pos N) ≤
      (Submodule.span ℂ (Set.range (fun r => (hU r).toLp (U r)))).topologicalClosure := by
  let C := (s1SmoothIncompleteEisensteinSpan N)ᗮ
  let V : ι → QuotientL2 N := fun r => (hU r).toLp (U r)
  have hcomp : C.subtype ∘ (fun r => b r) = V := funext hb
  have hmap : Submodule.map C.subtype (Submodule.span ℂ (Set.range (fun r => b r))) =
      Submodule.span ℂ (Set.range V) := by
    rw [Submodule.map_span, ← Set.range_comp, hcomp]
  intro x hx
  let y : C := ⟨x, s1_allFrame_le_smoothIncompleteEisensteinPerp N hx⟩
  have hy : y ∈ (Submodule.span ℂ (Set.range (fun r => b r))).topologicalClosure := by
    have hdense : (Submodule.span ℂ (Set.range (fun r => b r))).topologicalClosure =
        (⊤ : Submodule ℂ C) := b.dense_span
    rw [hdense]
    exact Submodule.mem_top
  change y ∈ (↑(Submodule.span ℂ (Set.range (fun r => b r))).topologicalClosure : Set C) at hy
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hy
  change x ∈ (↑(Submodule.span ℂ (Set.range V)).topologicalClosure : Set (QuotientL2 N))
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hz, hdist⟩ := hy ε hε
  refine ⟨(z : QuotientL2 N), ?_, ?_⟩
  · change (z : QuotientL2 N) ∈ Submodule.span ℂ (Set.range V)
    rw [← hmap]
    exact Submodule.mem_map.mpr ⟨z, hz, rfl⟩
  · change dist x (z : QuotientL2 N) < ε at hdist
    exact hdist

#print axioms s1_allFrame_le_smoothIncompleteEisensteinPerp
#print axioms s1_hComplete_of_iwaniecSmoothEisensteinBasis
end
end ImbalancedChen.Part3.M001