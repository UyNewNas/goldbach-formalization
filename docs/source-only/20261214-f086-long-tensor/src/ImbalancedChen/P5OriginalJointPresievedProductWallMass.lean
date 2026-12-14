import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
F086 V4: exact finite product-mass inequality for a two-sided wall cover.
This is the combinatorial step needed after the actual projected
(t,d) -> (marked prime word, canonical rough prime word) injection.
Overlapping walls are allowed and are paid by a sum of two positive
product masses. SOURCE ONLY / UNCOMPILED.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open scoped BigOperators

theorem sum_product_wall_cover_le
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (S : Finset γ)
    (f : γ → α) (g : γ → β) (wa : α → ℝ) (wb : β → ℝ)
    (P : α → Prop) (Q : β → Prop)
    (hinj : Set.InjOn (fun z => (f z,g z)) (S : Set γ))
    (hf : ∀ z ∈ S, f z ∈ A) (hg : ∀ z ∈ S, g z ∈ B)
    (hcover : ∀ z ∈ S, P (f z) ∨ Q (g z))
    (hwa : ∀ a ∈ A, 0 ≤ wa a) (hwb : ∀ b ∈ B, 0 ≤ wb b) :
    (∑ z ∈ S, wa (f z) * wb (g z)) ≤
      (∑ a ∈ A.filter P, wa a) * (∑ b ∈ B, wb b) +
      (∑ a ∈ A, wa a) * (∑ b ∈ B.filter Q, wb b) := by
  let pairMap : γ → α × β := fun z => (f z,g z)
  let T := S.image pairMap
  let U := (A.filter P).product B
  let V := A.product (B.filter Q)
  have hsub : T ⊆ U ∪ V := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have hP := hcover z hz
    rcases hP with hP | hQ
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hf z hz,hP⟩,hg z hz⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_product.mpr ⟨hf z hz,Finset.mem_filter.mpr ⟨hg z hz,hQ⟩⟩))
  have hpairNonneg : ∀ x ∈ U ∪ V, 0 ≤ wa x.1 * wb x.2 := by
    intro x hx
    have hxA : x.1 ∈ A := by
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).1
      · exact (Finset.mem_product.mp h).1
    have hxB : x.2 ∈ B := by
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_product.mp h).2
      · exact (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1
    exact mul_nonneg (hwa x.1 hxA) (hwb x.2 hxB)
  have hTnonneg : ∀ x ∈ T, 0 ≤ wa x.1 * wb x.2 := by
    intro x hx
    exact hpairNonneg x (hsub hx)
  have hsumImage :
      (∑ z ∈ S, wa (f z) * wb (g z)) =
        ∑ x ∈ T, wa x.1 * wb x.2 := by
    unfold T pairMap
    exact (Finset.sum_image hinj).symm
  have hsumSubset :
      (∑ x ∈ T, wa x.1 * wb x.2) ≤
        ∑ x ∈ U ∪ V, wa x.1 * wb x.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hpairNonneg
  have hsumUnion :
      (∑ x ∈ U ∪ V, wa x.1 * wb x.2) ≤
        (∑ x ∈ U, wa x.1 * wb x.2) +
          (∑ x ∈ V, wa x.1 * wb x.2) := by
    have hpoint : ∀ x ∈ U ∪ V,
        wa x.1 * wb x.2 ≤
          (if x ∈ U then wa x.1 * wb x.2 else 0) +
          (if x ∈ V then wa x.1 * wb x.2 else 0) := by
      intro x hx
      have hw := hpairNonneg x hx
      by_cases hU : x ∈ U <;> by_cases hV : x ∈ V <;>
        simp [hU,hV] <;> linarith [hw]
    calc
      _ ≤ ∑ x ∈ U ∪ V,
          ((if x ∈ U then wa x.1 * wb x.2 else 0) +
           (if x ∈ V then wa x.1 * wb x.2 else 0)) :=
        Finset.sum_le_sum hpoint
      _ = _ := by
        rw [Finset.sum_add_distrib]
        have hfilterU : (U ∪ V).filter (fun x => x ∈ U) = U := by
          ext x
          simp [Finset.mem_union]
        have hfilterV : (U ∪ V).filter (fun x => x ∈ V) = V := by
          ext x
          simp [Finset.mem_union]
        rw [← Finset.sum_filter, hfilterU, ← Finset.sum_filter, hfilterV]
  have hfactorU :
      (∑ x ∈ U, wa x.1 * wb x.2) =
        (∑ a ∈ A.filter P, wa a) * (∑ b ∈ B, wb b) := by
    unfold U
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_mul]
  have hfactorV :
      (∑ x ∈ V, wa x.1 * wb x.2) =
        (∑ a ∈ A, wa a) * (∑ b ∈ B.filter Q, wb b) := by
    unfold V
    rw [Finset.sum_product]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_mul]
  calc
    _ = ∑ x ∈ T, wa x.1 * wb x.2 := hsumImage
    _ ≤ ∑ x ∈ U ∪ V, wa x.1 * wb x.2 := hsumSubset
    _ ≤ _ := hsumUnion.trans_eq (by rw [hfactorU,hfactorV])

#print axioms sum_product_wall_cover_le
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
