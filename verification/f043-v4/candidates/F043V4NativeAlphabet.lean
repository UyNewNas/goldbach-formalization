import ImbalancedChen.F043V4PhysicalRoles

/-! F043.6.roles: prove the physical intersection in the native
ALL16 mesh is redundant on valid native labels, rather than silently
dropping it. The historical mesh equality is a separate source port. -/
namespace ImbalancedChen.F043V4
noncomputable section
open scoped Classical BigOperators

theorem nativeFineLabel_subset_physical (N m : ℕ) (hN : 1 ≤ N)
    (i : Fin (m+1)) :
    actualPrimeFineLabelFinset N (1/(m+1:ℝ)) i.val ⊆
      roughPrimeFinset N N 1 N := by
  intro p hp
  obtain ⟨hpP,hpN,_,hhi⟩ := mem_actualPrimeFineLabelFinset.mp hp
  have hN' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hi : (i.val:ℝ)+1 ≤ (m:ℝ)+1 := by
    exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  have hden : (0:ℝ)<(m:ℝ)+1 := by positivity
  have he : (1/(m+1:ℝ))*((i.val:ℝ)+1) ≤ 1 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_one hden).mpr hi
  have hbound : (N:ℝ)^((1/(m+1:ℝ))*((i.val:ℝ)+1)) ≤ (N:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN' he
  apply (mem_roughPrimeFinset_iff_of_cutoff_le_cap (le_refl (N:ℝ))).mpr
  exact ⟨hpP,hpN,by exact_mod_cast hpP.one_lt.le,hhi.trans_le hbound⟩

theorem nativeFineLabel_intersection_eq (N m : ℕ) (hN : 1 ≤ N)
    (i : Fin (m+1)) :
    roughPrimeFinset N N 1 N ∩
      actualPrimeFineLabelFinset N (1/(m+1:ℝ)) i.val =
      actualPrimeFineLabelFinset N (1/(m+1:ℝ)) i.val := by
  ext p
  constructor
  · intro hp
    exact (Finset.mem_inter.mp hp).2
  · intro hp
    exact Finset.mem_inter.mpr ⟨nativeFineLabel_subset_physical N m hN i hp,hp⟩

/-- Exact transport at the order-carrier level, retaining the original
native label range. This does not assert a source query is a whole box. -/
theorem nativeIntersection_orders_eq (N m : ℕ) (hN : 1 ≤ N)
    (ps : List ℕ) (label : Fin ps.length → Fin (m+1))
    (precedes : Fin ps.length → Fin ps.length → Prop) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin ps.length) =>
      (∀ i, physicalAssignment ps σ i ∈
        roughPrimeFinset N N 1 N ∩
          actualPrimeFineLabelFinset N (1/(m+1:ℝ)) (label i).val) ∧
      (∀ i j, precedes i j → physicalAssignment ps σ j <
        physicalAssignment ps σ i)) =
      physicalOrders N (1/(m+1:ℝ)) ps (fun i => (label i).val) precedes := by
  unfold physicalOrders
  simp only [nativeFineLabel_intersection_eq N m hN]

#print axioms nativeFineLabel_subset_physical
#print axioms nativeFineLabel_intersection_eq
#print axioms nativeIntersection_orders_eq
end
end ImbalancedChen.F043V4
