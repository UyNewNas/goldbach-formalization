import ImbalancedChen.ActualPrimeIcoCellTestFunctions
import ImbalancedChen.FirstExitAdmittedFrontierTuples

/-! F027.measure: transport fixed positive, half-open pieces of the
actual ordered admitted frontier to the existing affine test limit.
The rank-specific original policy dictionary remains explicit; this
module does not assume convergence or replace the admission predicate. -/
namespace ImbalancedChen.V4F027Measure
noncomputable section
open scoped Classical BigOperators Topology
open Filter Set MeasureTheory

def orderForms (k : ℕ) : Fin k → (Fin (k+1) → ℝ) →L[ℝ] ℝ :=
  fun i => (ContinuousLinearMap.proj i.succ : (Fin (k+1) → ℝ) →L[ℝ] ℝ) -
    ContinuousLinearMap.proj i.castSucc

theorem orderForms_ne_zero (k : ℕ) (i : Fin k) : orderForms k i ≠ 0 := by
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  intro h
  have hh := congrArg (fun F : (Fin (k+1) → ℝ) →L[ℝ] ℝ =>
    F (fun j => if j = i.succ then 1 else 0)) h
  simp [orderForms, hne] at hh

theorem mem_orderGates_iff {k : ℕ} (t : Fin (k+1) → ℝ) :
    t ∈ primeAffineGateRegion (orderForms k) (fun _ => 0) ↔ StrictAnti t := by
  rw [Fin.strictAnti_iff_succ_lt]
  change (∀ i : Fin k, orderForms k i t < 0) ↔ _
  simp only [orderForms, sub_apply, ContinuousLinearMap.proj_apply, sub_neg]

def orderedForms {k r : ℕ}
    (L : Fin r → (Fin (k+1) → ℝ) →L[ℝ] ℝ) :
    Fin (k+r) → (Fin (k+1) → ℝ) →L[ℝ] ℝ :=
  Fin.append (orderForms k) L

def orderedBounds {k r : ℕ} (c : Fin r → ℝ) : Fin (k+r) → ℝ :=
  Fin.append (fun _ : Fin k => 0) c

theorem orderedForms_ne_zero {k r : ℕ}
    (L : Fin r → (Fin (k+1) → ℝ) →L[ℝ] ℝ) (hL : ∀ j, L j ≠ 0) :
    ∀ j, orderedForms L j ≠ 0 := by
  simp only [orderedForms, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
  exact ⟨orderForms_ne_zero k, hL⟩

theorem mem_orderedGates_iff {k r : ℕ}
    (L : Fin r → (Fin (k+1) → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (t : Fin (k+1) → ℝ) :
    t ∈ primeAffineGateRegion (orderedForms L) (orderedBounds (k:=k) c) ↔
      StrictAnti t ∧ t ∈ primeAffineGateRegion L c := by
  simp only [primeAffineGateRegion, mem_ofPred_eq, orderedForms, orderedBounds,
    Fin.forall_fin_add, Fin.append_left, Fin.append_right]
  exact and_congr (mem_orderGates_iff t) Iff.rfl

def admittedCellTestSum {k : ℕ} (parent : Bool → List ℕ → Bool)
    (N cap : ℕ) (a b : ℝ) (m : ℕ) (j : Fin (k+1) → Fin (m+1))
    (f : (Fin (k+1) → ℝ) → ℝ) : ℝ :=
  ∑ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b),
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      (if p ∈ firstExitAdmittedTuples (k+1) parent
          (roughPrimeUniverse N cap ((N : ℝ)^a) ((N : ℝ)^b)) ∧
          actualPrimeTupleLog N p ∈ logPrimeMeshCell a b m j
       then f (actualPrimeTupleLog N p) else 0)

/-- The original policy is checked on ordered actual tuples of this owner.
This is a finite dictionary hypothesis, not an asymptotic estimate. -/
theorem admittedCellTestSum_eq {k r : ℕ} (parent : Bool → List ℕ → Bool)
    (N cap : ℕ) (hN : 1 < N) (a b : ℝ) (hcap : (N : ℝ)^b ≤ (cap : ℝ))
    (m : ℕ) (j : Fin (k+1) → Fin (m+1))
    (L : Fin r → (Fin (k+1) → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (f : (Fin (k+1) → ℝ) → ℝ)
    (hpolicy : ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b),
      StrictAnti p → actualPrimeTupleLog N p ∈ logPrimeMeshCell a b m j →
      (FirstExitValidSelection parent [] true (List.ofFn p) ↔
        actualPrimeTupleLog N p ∈ primeAffineGateRegion L c)) :
    admittedCellTestSum parent N cap a b m j f =
      actualPrimeBoxTestSum N (fun _ : Fin (k+1) => a) (fun _ => b)
        ((logPrimeMeshCell a b m j ∩
          primeAffineGateRegion (orderedForms L) (orderedBounds (k:=k) c)).indicator f) := by
  unfold admittedCellTestSum actualPrimeBoxTestSum
  apply Finset.sum_congr rfl
  intro p hp
  have hpos : ∀ i, 0 < p i := fun i => (mem_actualPrimeBoxTuples_iff.mp hp i).1.pos
  have horder := actualPrimeTupleLog_strictAnti_iff hN p hpos
  have hadm := mem_actualPrimeAdmittedTuples_iff_of_cutoff_le_cap (k+1) parent
    N cap ((N : ℝ)^a) ((N : ℝ)^b) hcap p
  have heq : (p ∈ firstExitAdmittedTuples (k+1) parent
      (roughPrimeUniverse N cap ((N : ℝ)^a) ((N : ℝ)^b)) ∧
      actualPrimeTupleLog N p ∈ logPrimeMeshCell a b m j) ↔
      actualPrimeTupleLog N p ∈ logPrimeMeshCell a b m j ∩
        primeAffineGateRegion (orderedForms L) (orderedBounds (k:=k) c) := by
    constructor
    · rintro ⟨h, hj⟩
      obtain ⟨ho, _, hv⟩ := hadm.mp h
      exact ⟨hj, (mem_orderedGates_iff L c _).mpr
        ⟨horder.mpr ho, (hpolicy p hp ho hj).mp hv⟩⟩
    · rintro ⟨hj, hg⟩
      obtain ⟨ho, hv⟩ := (mem_orderedGates_iff L c _).mp hg
      have ho' := horder.mp ho
      exact ⟨hadm.mpr ⟨ho', mem_actualPrimeBoxTuples_iff.mp hp,
        (hpolicy p hp ho' hj).mpr hv⟩, hj⟩
  rw [Set.indicator_apply, heq]

theorem tendsto_admittedCellTestSum {k r : ℕ}
    (parent : ℕ → Bool → List ℕ → Bool) (cap : ℕ → ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (m : ℕ) (j : Fin (k+1) → Fin (m+1))
    (L : Fin r → (Fin (k+1) → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (hL : ∀ i, L i ≠ 0)
    (f : (Fin (k+1) → ℝ) → ℝ)
    (hf : ContinuousOn f (Set.univ.pi (fun _ : Fin (k+1) => Set.Icc a b)))
    (hcap : ∀ᶠ N : ℕ in atTop, (N : ℝ)^b ≤ (cap N : ℝ))
    (hpolicy : ∀ᶠ N : ℕ in atTop,
      ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b),
      StrictAnti p → actualPrimeTupleLog N p ∈ logPrimeMeshCell a b m j →
      (FirstExitValidSelection (parent N) [] true (List.ofFn p) ↔
        actualPrimeTupleLog N p ∈ primeAffineGateRegion L c)) :
    Tendsto (fun N => admittedCellTestSum (parent N) N (cap N) a b m j f) atTop
      (𝓝 (∫ t in logPrimeMeshCell a b m j ∩
          primeAffineGateRegion (orderedForms L) (orderedBounds (k:=k) c),
          f t * ∏ i, 1 / t i)) := by
  apply (tendsto_actualPrimeBoxTestSum_cube_IcoCell_affineGates ha hab m j
    (orderedForms L) (orderedBounds (k:=k) c) (orderedForms_ne_zero L hL) f hf).congr'
  filter_upwards [hcap, hpolicy, eventually_ge_atTop (2 : ℕ)] with N hc hp hN
  exact (admittedCellTestSum_eq (parent N) N (cap N) (by omega) a b hc m j L c f hp).symm

end
end ImbalancedChen.V4F027Measure
