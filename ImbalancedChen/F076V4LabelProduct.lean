import Mathlib.Tactic

/-! F076.2: finite labelled prime-box mass domination.
Lists encode ordered marked slots; the multiplicity coordinate is
retained even when two labels have the same prime tuple. -/
namespace ImbalancedChen.F076V4LabelProduct
open scoped BigOperators
noncomputable section

def consEmb : (ℕ × List ℕ) ↪ List ℕ :=
  ⟨fun z => z.1 :: z.2, by
    intro x y h
    have hh := List.cons.inj h
    exact Prod.ext hh.1 hh.2⟩

def tuples : List (Finset ℕ) → Finset (List ℕ)
  | [] => {[]}
  | s::ss => (s.product (tuples ss)).map consEmb

def recip (p : ℕ) : ℝ := 1/(p:ℝ)
def tupleMass (ps : List ℕ) : ℝ := (ps.map recip).prod

theorem tupleMass_nonneg (ps : List ℕ) : 0 ≤ tupleMass ps := by
  induction ps with
  | nil => simp [tupleMass]
  | cons p ps ih =>
    change 0 ≤ recip p * tupleMass ps
    exact mul_nonneg (by unfold recip; positivity) ih

/-- Exact full Cartesian mass, with order of slots retained. -/
theorem full_product (slots : List (Finset ℕ)) :
    (∑ ps ∈ tuples slots, tupleMass ps) =
      (slots.map fun s => ∑ p ∈ s, recip p).prod := by
  induction slots with
  | nil => simp [tuples,tupleMass]
  | cons s ss ih =>
    rw [tuples, Finset.sum_map]
    change (∑ z ∈ s ×ˢ tuples ss, tupleMass (consEmb z)) = _
    rw [Finset.sum_product]
    simp only [consEmb,Function.Embedding.coeFn_mk]
    change (∑ p ∈ s, ∑ ps ∈ tuples ss, recip p * tupleMass ps) = _
    simp only [← Finset.mul_sum, ih, List.map_cons, List.prod_cons]
    rw [Finset.sum_mul]

/-- Each original label is mapped injectively to its ordered prime
tuple and a multiplicity index. The injection is to be supplied by
the original labelled box construction, not by erasing repeated labels. -/
theorem labelled_mass_le {I : Type*} (labels : Finset I)
    (slots : List (Finset ℕ)) (M : ℕ) (K : ℝ)
    (e : I ↪ (List ℕ × ℕ)) (w : I → ℝ) (hK : 0≤K)
    (hmem : ∀ i ∈ labels, (e i).1 ∈ tuples slots ∧ (e i).2 < M)
    (hw : ∀ i ∈ labels, w i ≤ K*tupleMass (e i).1) :
    (∑ i ∈ labels,w i) ≤
      K*(M:ℝ)*(slots.map fun s => ∑ p ∈ s,recip p).prod := by
  classical
  have hsub : labels.map e ⊆ (tuples slots).product (Finset.range M) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_product.mpr ⟨(hmem i hi).1,Finset.mem_range.mpr (hmem i hi).2⟩
  calc
    _ ≤ ∑ i ∈ labels,K*tupleMass (e i).1 := Finset.sum_le_sum hw
    _ = ∑ z ∈ labels.map e,K*tupleMass z.1 := by rw [Finset.sum_map]
    _ ≤ ∑ z ∈ (tuples slots).product (Finset.range M),K*tupleMass z.1 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro z _ _
      exact mul_nonneg hK (tupleMass_nonneg z.1)
    _ = _ := by
      change (∑ z ∈ (tuples slots) ×ˢ Finset.range M, K*tupleMass z.1) = _
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        (∑ ps ∈ tuples slots, (M:ℝ)*K*tupleMass ps) =
            (K*(M:ℝ)) * (∑ ps ∈ tuples slots, tupleMass ps) := by
              rw [← Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro ps hp
              ring
        _ = K*(M:ℝ)*(slots.map fun s => ∑ p ∈ s, recip p).prod := by
              rw [full_product]
              ring

/-- Residual scale and coefficient bounds preserve the same reciprocal
tuple weight; no division by the total marked mass occurs. -/
theorem per_label_kernel {S ell sigma L : ℝ} (ps : List ℕ)
    (hs : sigma ≤ S) (hS : 0≤S) (hell : 0<ell) (hL : ell≤L) :
    sigma/L*tupleMass ps ≤ (S/ell)*tupleMass ps := by
  have hLp : 0<L := hell.trans_le hL
  apply mul_le_mul_of_nonneg_right _ (tupleMass_nonneg ps)
  exact (div_le_div_of_nonneg_right hs hLp.le).trans
    (div_le_div_of_nonneg_left hS hell hL)

#print axioms full_product
#print axioms labelled_mass_le
#print axioms per_label_kernel
end

/-- A finite labelled family is represented by Fin M. The second
coordinate is the original label index, so equal prime tuples remain
distinct and the required multiplicity tag is automatic. -/
def finiteLabelEmbedding (M : ℕ) (tuple : Fin M → List ℕ) :
    Fin M ↪ (List ℕ × ℕ) where
  toFun i := (tuple i,i.val)
  inj' := by
    intro i j h
    exact Fin.ext h.2

theorem finite_label_mass_le (M : ℕ) (slots : List (Finset ℕ))
    (K : ℝ) (tuple : Fin M → List ℕ) (w : Fin M → ℝ)
    (hK : 0≤K) (hmem : ∀ i, tuple i ∈ tuples slots)
    (hw : ∀ i, w i≤K*tupleMass (tuple i)) :
    (∑ i : Fin M,w i) ≤
      K*(M:ℝ)*(slots.map fun s => ∑ p ∈ s,recip p).prod := by
  let e := finiteLabelEmbedding M tuple
  have hlabels : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      (e i).1 ∈ tuples slots ∧ (e i).2 < M := by
    intro i hi
    exact ⟨hmem i,i.isLt⟩
  have hweights : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      w i≤K*tupleMass (e i).1 := by
    intro i hi
    exact hw i
  simpa [e,finiteLabelEmbedding] using
    labelled_mass_le (I:=Fin M) (labels:=Finset.univ) slots M K e w hK
      hlabels hweights

end ImbalancedChen.F076V4LabelProduct
