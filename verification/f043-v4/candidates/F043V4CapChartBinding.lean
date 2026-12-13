import ImbalancedChen.F043V4CapCount
import ImbalancedChen.F043V4OriginalCap

/-! F043.9.rev1: bind the finite cap count to an occupied original
dyadic chart, with actual slot values and actual effective residual.
No prime-power or HB factor is used as the original slot. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

theorem natBand_card_le (C : Finset ℕ) (a b : ℝ) (hab : a ≤ b)
    (hC : ∀ n ∈ C, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) :
    (C.card : ℝ) ≤ b - a + 1 := by
  by_cases h : C.Nonempty
  · let l := C.min' h
    let u := C.max' h
    have hl := (hC l (Finset.min'_mem C h)).1
    have hu := (hC u (Finset.max'_mem C h)).2
    have hlu : l ≤ u := Finset.min'_le C u (Finset.max'_mem C h)
    have hsub : C ⊆ Finset.Icc l u := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le C n hn, Finset.le_max' C n hn⟩
    have hc := Finset.card_le_card hsub
    have hcard : C.card ≤ u + 1 - l := by
      simpa only [Nat.card_Icc, Nat.add_sub_assoc (by omega : l ≤ u + 1)] using hc
    have hcast : (C.card : ℝ) ≤ (u : ℝ) + 1 - (l : ℝ) := by
      have hh : C.card + l ≤ u + 1 := by omega
      have hh' : (C.card : ℝ) + (l : ℝ) ≤ (u : ℝ) + 1 := by exact_mod_cast hh
      linarith
    linarith
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he]
    linarith

/-- Actual effective residual count in one original smooth chart.
The physical lower bound and complete product cap are supplied by the
original licensed source, not by a residual quotient. -/
theorem capOriginalChart_count (k P : ℕ) (i : Fin k) (R Δ : ℝ)
    (χ ψ : ℝ → ℝ) (L : ℤ) (j : Fin k → ℕ)
    (W : (Fin k → Fin (P+1)) → ℝ)
    (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) (hΔhi : Δ ≤ 1/2)
    (ψlo : ∀ s ≤ 1, ψ s = 1) (ψhi : ∀ s ≥ 2, ψ s = 0)
    {r X : ℝ} (hr : 0 < r) (hX : 0 ≤ X)
    (hgeom : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 →
      (∀ s, r ≤ ((t s).val : ℝ)) ∧ (labelledProduct t : ℝ) ≤ X) :
    let T := (capBand k P i R (Δ*R)).filter (fun t =>
      capResidual i R χ (fun p => W p * originalDyadicChartWeight ψ L j p) t ≠ 0)
    (T.card : ℝ) ≤ (4*Δ + 1/r) * ((5:ℝ)^k*X) := by
  dsimp only
  let T := (capBand k P i R (Δ*R)).filter (fun t =>
    capResidual i R χ (fun p => W p * originalDyadicChartWeight ψ L j p) t ≠ 0)
  let U := ProperPowerOriginalChart.originalChartUpper L j
  change (T.card : ℝ) ≤ _
  have hparts (t : Fin k → Fin (P+1)) (ht : t ∈ T) :
      t ∈ labelledPrimeTuples k P ∧
      (R - Δ*R ≤ ((t i).val : ℝ) ∧ ((t i).val : ℝ) ≤ R + Δ*R) ∧
      W t ≠ 0 ∧ originalDyadicChartWeight ψ L j t ≠ 0 := by
    obtain ⟨hb, hn⟩ := Finset.mem_filter.mp ht
    obtain ⟨hp, hb'⟩ := Finset.mem_filter.mp hb
    unfold capResidual at hn
    have hmul := (mul_ne_zero_iff.mp hn).1
    exact ⟨hp,hb',(mul_ne_zero_iff.mp hmul).1,(mul_ne_zero_iff.mp hmul).2⟩
  by_cases hT : T.Nonempty
  · obtain ⟨t,ht⟩ := hT
    have ht' := hparts t ht
    obtain ⟨hlower,hprod⟩ := hgeom t ht'.1 ht'.2.2.1
    obtain ⟨hUlower,hvol⟩ :=
      ProperPowerOriginalChart.originalChart_geometry_of_witness ψ L j t ψlo ψhi
        ht'.2.2.2 hlower hprod
    have hU (p : Fin k → Fin (P+1)) (hp : p ∈ T) (s : Fin k) :
        (p s).val ≤ U s :=
      (ProperPowerOriginalChart.originalDyadicWindow_nat_bounds ψ (L+(j s : ℤ))
        (p s).val ψlo ψhi
        (ProperPowerOriginalChart.originalChart_window_ne_zero ψ L j p
          (hparts p hp).2.2.2 s)).1
    have hRle : R ≤ 2*((U i + 1 : ℕ) : ℝ) := by
      have hp : ((t i).val : ℝ) ≤ (U i : ℝ) := by exact_mod_cast hU t ht i
      have hu : (U i : ℝ) ≤ ((U i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have hΔR : Δ*R ≤ (1/2:ℝ)*R := mul_le_mul_of_nonneg_right hΔhi hR
      linarith [ht'.2.1.1]
    let C := T.image (fun p => (p i).val)
    have hC (p : Fin k → Fin (P+1)) (hp : p ∈ T) : (p i).val ∈ C :=
      Finset.mem_image_of_mem _ hp
    have hCwidth : (C.card : ℝ) ≤ 4*Δ*((U i+1:ℕ):ℝ)+1 := by
      have hb := natBand_card_le C (R-Δ*R) (R+Δ*R) (by nlinarith [mul_nonneg hΔ hR])
        (by
          intro n hn
          obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
          exact (hparts p hp).2.1)
      have hmul := mul_le_mul_of_nonneg_left hRle (show 0 ≤ 2*Δ by positivity)
      linarith
    exact capBox_card_le_relative k P U i C T hU hC hΔ hr
      ((hUlower i).trans (by exact_mod_cast Nat.le_succ (U i))) hCwidth hvol
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty, Nat.cast_zero]
    positivity

#print axioms natBand_card_le
#print axioms capOriginalChart_count
end
end ImbalancedChen.Part3.F043V4
