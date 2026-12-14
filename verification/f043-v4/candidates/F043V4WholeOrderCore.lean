import ImbalancedChen.F043V4Roles
import ImbalancedChen.LogPrimeBoxMesh

/-! F043.6.roles: exact endpoint-to-occurrence order cut for the
frozen ALL16 WholeCell. The caller must discharge these endpoint
conditions from its literal WholeCell fields. No wall or source coverage
claim is made here. -/
namespace ImbalancedChen.F043V4
noncomputable section
open Classical
open scoped BigOperators

theorem nativeMesh_lower_mem {d m : ℕ} (a : Fin d → Fin (m+1)) :
    logPrimeMeshLo 0 1 m a ∈ logPrimeMeshCell 0 1 m a := by
  apply mem_logPrimeMeshCell.mpr
  intro i
  exact ⟨le_rfl, (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m a i).2.1⟩

theorem nativeMesh_labels_strictAnti {d m : ℕ} (a : Fin d → Fin (m+1))
    (h : StrictAnti (logPrimeMeshLo 0 1 m a)) : StrictAnti a := by
  intro i j hij
  by_contra hn
  have hle : a i ≤ a j := le_of_not_gt hn
  have hm := logPrimeMeshPoint_mono (by norm_num : (0:ℝ)≤1) m
    (show (a i).val ≤ (a j).val from hle)
  exact (not_lt_of_ge hm) (h hij)

theorem nativeMesh_cross_label {d r m : ℕ}
    (a : Fin d → Fin (m+1)) (j : Fin r → Fin (m+1)) (z : ℝ)
    (ha : ∀ i, z ≤ logPrimeMeshLo 0 1 m a i)
    (hj : ∀ k, logPrimeMeshHi 0 1 m j k ≤ z) :
    ∀ i k, j k < a i := by
  intro i k
  have hlt := (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m j k).2.1
  have hsep := hlt.trans_le ((hj k).trans (ha i))
  by_contra hn
  have hle : a i ≤ j k := le_of_not_gt hn
  have hm := logPrimeMeshPoint_mono (by norm_num : (0:ℝ)≤1) m
    (show (a i).val ≤ (j k).val from hle)
  exact (not_lt_of_ge hm) hsep

def nativeWholeNumericWord {d r m : ℕ}
    (a : Fin d → Fin (m+1)) (j : Fin r → Fin (m+1)) : List ℕ :=
  List.ofFn (fun i => (a i).val) ++ List.ofFn (fun k => (j k).val)

theorem nativeWholeNumericWord_eq {d r m : ℕ}
    (a : Fin d → Fin (m+1)) (j : Fin r → Fin (m+1)) :
    nativeWholeNumericWord a j = (List.ofFn a ++ List.ofFn j).map Fin.val := by
  simp [nativeWholeNumericWord, List.map_ofFn, Function.comp_def]

theorem nativeWholeNumericWord_strict {d r m : ℕ}
    (a : Fin d → Fin (m+1)) (j : Fin r → Fin (m+1)) (z : ℝ)
    (ha : StrictAnti (logPrimeMeshLo 0 1 m a))
    (hj : StrictAnti (logPrimeMeshLo 0 1 m j))
    (hlo : ∀ i, z ≤ logPrimeMeshLo 0 1 m a i)
    (hhi : ∀ k, logPrimeMeshHi 0 1 m j k ≤ z) :
    (nativeWholeNumericWord a j).Pairwise (· > ·) := by
  unfold nativeWholeNumericWord
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_ofFn.mpr ?_, List.pairwise_ofFn.mpr ?_, ?_⟩
  · intro i k hik
    exact nativeMesh_labels_strictAnti a ha hik
  · intro i k hik
    exact nativeMesh_labels_strictAnti j hj hik
  · intro x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
    exact nativeMesh_cross_label a j z hlo hhi i k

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

#print axioms nativeMesh_lower_mem
#print axioms nativeMesh_labels_strictAnti
#print axioms nativeMesh_cross_label
#print axioms nativeWholeNumericWord_eq
#print axioms nativeWholeNumericWord_strict
#print axioms nativeWordMultiplicity_one
#print axioms allowedOrders_eq_singleton_of_injective
#print axioms allowedOrders_get_singleton
end
end ImbalancedChen.F043V4
