import ImbalancedChen.AffinePrimeWallReserve

/-! F027.measure: the repeated-prime diagonal in the actual positive
logarithmic cube is paid by the existing finite genuine affine-wall reserve.
No distinctness assumption on the original cube carrier is imposed. -/
namespace ImbalancedChen.V4F027Measure
noncomputable section
open scoped Classical BigOperators
open Set Filter

abbrev DistinctPair (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≠ ij.2}

def diagonalForms (d : ℕ) :
    Fin (Fintype.card (DistinctPair d)) → (Fin d → ℝ) →L[ℝ] ℝ :=
  fun k =>
    let ij := (Fintype.equivFin (DistinctPair d)).symm k
    (ContinuousLinearMap.proj ij.val.1 : (Fin d → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj ij.val.2

theorem diagonalForms_ne_zero (d : ℕ) (k : Fin (Fintype.card (DistinctPair d))) :
    diagonalForms d k ≠ 0 := by
  let ij := (Fintype.equivFin (DistinctPair d)).symm k
  intro h
  have hh := congrArg (fun F : (Fin d → ℝ) →L[ℝ] ℝ =>
    F (fun i => if i = ij.val.1 then 1 else 0)) h
  have hn : ij.val.2 ≠ ij.val.1 := Ne.symm ij.property
  simp only [diagonalForms, ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.zero_apply] at hh
  change (if ij.val.1 = ij.val.1 then (1 : ℝ) else 0) -
    (if ij.val.2 = ij.val.1 then 1 else 0) = 0 at hh
  simp [hn] at hh

def repeatedTupleMass {d : ℕ} (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ (actualPrimeBoxTuples N (fun _ : Fin d => a) (fun _ => b)).filter
      (fun p => ¬ Function.Injective p), ∏ i, 1 / ((p i : ℝ) - 1)

theorem repeatedTupleMass_le_wallStrip {d : ℕ} (N : ℕ) (a b delta : ℝ)
    (hd : 0 ≤ delta) :
    repeatedTupleMass (d := d) N a b ≤
      actualPrimeAffineWallStripMass N (fun _ : Fin d => a) (fun _ => b)
        (diagonalForms d) (fun _ => 0) delta := by
  unfold repeatedTupleMass actualPrimeAffineWallStripMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hb, hrep⟩ := Finset.mem_filter.mp hp
    unfold Function.Injective at hrep
    push Not at hrep
    obtain ⟨i, j, hij, hne⟩ := hrep
    refine Finset.mem_filter.mpr ⟨hb, ?_⟩
    let ij : DistinctPair d := ⟨(i, j), hne⟩
    let k := Fintype.equivFin (DistinctPair d) ij
    refine ⟨k, ?_⟩
    have hk : (Fintype.equivFin (DistinctPair d)).symm k = ij :=
      (Fintype.equivFin (DistinctPair d)).symm_apply_apply ij
    change |((ContinuousLinearMap.proj
        ((Fintype.equivFin (DistinctPair d)).symm k).val.1 : (Fin d → ℝ) →L[ℝ] ℝ) -
      ContinuousLinearMap.proj
        ((Fintype.equivFin (DistinctPair d)).symm k).val.2)
        (actualPrimeTupleLog N p) - 0| ≤ delta
    rw [hk]
    change |actualPrimeTupleLog N p i - actualPrimeTupleLog N p j - 0| ≤ delta
    simpa [actualPrimeTupleLog, hij] using hd
  · intro p hp _
    exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1

theorem exists_repeatedTupleMass_lt {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (eta : ℝ) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      repeatedTupleMass (d := d) N a b < eta := by
  obtain ⟨delta, hd, N₀, hN₀, hbound⟩ :=
    exists_actualPrimeAffineWallStrip_mass_lt ha hab
      (diagonalForms d) (fun _ => 0) (diagonalForms_ne_zero d) eta heta
  exact ⟨N₀, hN₀, fun N hN =>
    (repeatedTupleMass_le_wallStrip N a b delta hd.le).trans_lt (hbound N hN)⟩

end
end ImbalancedChen.V4F027Measure
