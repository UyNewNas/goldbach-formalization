import ImbalancedChen.F043V4CapChartBinding

/-! F043.9.rev1: cover the actual effective original cap residual by
the original dyadic chart bank. Overlap is allowed in this upper bound.
No HB-coordinate chart or new arithmetic filter is inserted. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

theorem capEffective_count_chart_cover (k P : ℕ) (i : Fin k)
    (R Δ : ℝ) (χ ψ : ℝ → ℝ) (L : ℤ) (H : ℕ)
    (W : (Fin k → Fin (P+1)) → ℝ)
    (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) (hΔhi : Δ ≤ 1/2)
    (ψlo : ∀ s ≤ 1, ψ s = 1) (ψhi : ∀ s ≥ 2, ψ s = 0)
    {r X : ℝ} (hr : 0 < r) (hX : 0 ≤ X)
    (hgeom : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 →
      (∀ s, r ≤ ((t s).val : ℝ)) ∧ (labelledProduct t : ℝ) ≤ X)
    (hlo : ∀ p ∈ labelledPrimeTuples k P, W p ≠ 0 → ∀ s : Fin k,
      2 ≤ ((p s).val : ℝ) / (2 : ℝ)^(L - 1))
    (hhi : ∀ p ∈ labelledPrimeTuples k P, W p ≠ 0 → ∀ s : Fin k,
      ((p s).val : ℝ) / (2 : ℝ)^(L - 1 + (H : ℤ)) ≤ 1) :
    let T := (capBand k P i R (Δ*R)).filter
      (fun t => capResidual i R χ W t ≠ 0)
    (T.card : ℝ) ≤
      ((Fintype.piFinset (fun _ : Fin k => range H)).card : ℝ) *
        ((4*Δ + 1/r) * ((5:ℝ)^k*X)) := by
  dsimp only
  let T := (capBand k P i R (Δ*R)).filter
    (fun t => capResidual i R χ W t ≠ 0)
  let J := Fintype.piFinset (fun _ : Fin k => range H)
  let Tj (j : Fin k → ℕ) := (capBand k P i R (Δ*R)).filter
    (fun t => capResidual i R χ
      (fun p => W p * originalDyadicChartWeight ψ L j p) t ≠ 0)
  have hcover : T ⊆ J.biUnion Tj := by
    intro t ht
    obtain ⟨hb, hw⟩ := Finset.mem_filter.mp ht
    have hp : t ∈ labelledPrimeTuples k P := (Finset.mem_filter.mp hb).1
    have hw' : W t ≠ 0 := (mul_ne_zero_iff.mp hw).1
    have hsum : (∑ j ∈ J, originalDyadicChartWeight ψ L j t) = 1 :=
      originalDyadicChartWeight_sum_eq_one ψ L H t ψlo ψhi
        (hlo t hp hw') (hhi t hp hw')
    have hex : ∃ j ∈ J, originalDyadicChartWeight ψ L j t ≠ 0 := by
      by_contra h
      push_neg at h
      have hz : (∑ j ∈ J, originalDyadicChartWeight ψ L j t) = 0 :=
        Finset.sum_eq_zero h
      rw [hz] at hsum
      norm_num at hsum
    obtain ⟨j,hj,hj'⟩ := hex
    apply Finset.mem_biUnion.mpr
    refine ⟨j,hj,Finset.mem_filter.mpr ⟨hb,?_⟩⟩
    change (W t * originalDyadicChartWeight ψ L j t) *
      (capSharp i R t - χ ((t i).val : ℝ)) ≠ 0
    exact mul_ne_zero (mul_ne_zero hw' hj') (mul_ne_zero_iff.mp hw).2
  have hcount : T.card ≤ ∑ j ∈ J, (Tj j).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc
    (T.card : ℝ) ≤ ∑ j ∈ J, ((Tj j).card : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ _j ∈ J, (4*Δ + 1/r) * ((5:ℝ)^k*X) :=
      Finset.sum_le_sum fun j _ =>
        capOriginalChart_count k P i R Δ χ ψ L j W
          hR hΔ hΔhi ψlo ψhi hr hX hgeom
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, J]

#print axioms capEffective_count_chart_cover
end
end ImbalancedChen.Part3.F043V4
