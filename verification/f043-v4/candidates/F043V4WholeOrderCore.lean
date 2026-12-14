import ImbalancedChen.F043V4Roles
import ImbalancedChen.F043V4WholeMeshOrder

/-! F043.6.roles: arithmetic multiplicity and allowed-order cut for the
frozen ALL16 WholeCell. The caller must discharge these endpoint
conditions from its literal WholeCell fields. No wall or source coverage
claim is made here. -/
namespace ImbalancedChen.F043V4
noncomputable section
open Classical
open scoped BigOperators

theorem nativeWordMultiplicity_one (J : List ℕ) (hJ : J.Nodup) :
    actualPrimeFineWordMultiplicity J = 1 := by
  unfold actualPrimeFineWordMultiplicity
  apply Finset.prod_eq_one
  intro i hi
  have hc : J.count i = 1 := (List.nodup_iff_count_eq_one.mp hJ) i
    (List.mem_toFinset.mp hi)
  rw [hc, Nat.factorial_one]

/-- The identity is the only possible label-preserving order.
Its membership still requires the actual original precedence. -/
theorem allowedOrders_eq_singleton_of_injective {k : ℕ}
    (label : Fin k → ℕ) (precedes : Fin k → Fin k → Prop)
    (hl : Function.Injective label)
    (hp : ∀ i j, precedes i j → i < j) :
    allowedOrders label precedes = {Equiv.refl (Fin k)} := by
  ext σ
  constructor
  · intro hσ
    have h := (Finset.mem_filter.mp hσ).2.1
    apply Finset.mem_singleton.mpr
    apply Equiv.ext
    intro i
    exact hl (h i)
  · intro hσ
    rw [Finset.mem_singleton.mp hσ]
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, fun _ => rfl, hp⟩

theorem allowedOrders_get_singleton (J : List ℕ) (hJ : J.Nodup)
    (precedes : Fin J.length → Fin J.length → Prop)
    (hp : ∀ i j, precedes i j → i < j) :
    allowedOrders J.get precedes = {Equiv.refl (Fin J.length)} := by
  apply allowedOrders_eq_singleton_of_injective J.get precedes
  · intro i j hij
    exact hJ.get_inj_iff.mp hij
  · exact hp

#print axioms nativeWordMultiplicity_one
#print axioms allowedOrders_eq_singleton_of_injective
#print axioms allowedOrders_get_singleton
end
end ImbalancedChen.F043V4
