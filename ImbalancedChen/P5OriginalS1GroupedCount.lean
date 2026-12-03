import ImbalancedChen.P5OriginalS1SixthBudget
import ImbalancedChen.P5U6ManuscriptPhysical

namespace ImbalancedChen.P5OriginalCoefficientArithmetic

open Filter
open P5U6CausalLevelGeometry (ManuscriptU6Suppliers eventually_manuscript_Upsilon6_ge_S1)

noncomputable section

/-- The unpaired S1 count uses the original joint groups and the certified
sixth endpoint. One reserve pays the eight analytic tolerances; the other
pays the transfer from the prime sum to `D12`. -/
theorem eventually_D12_ge_S1_of_grouped_suppliers
    (hstarts : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      (3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 + 3 / 32 +
        slantedRestoration - δ) * singularNormalization N ≤
        3 * currentChenUpsilon1 N + currentChenUpsilon2 N)
    (h34 : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon3 N + currentChenUpsilon4 N ≤
        (savedU3 + savedU4 + δ) * singularNormalization N)
    (h5 : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      (savedL5 - δ) * singularNormalization N ≤ currentChenUpsilon5 N)
    (h6 : ManuscriptU6Suppliers)
    (h7 : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon7 N ≤ (savedU7 + δ) * singularNormalization N)
    (h8 : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon8 N ≤ (savedU8 + δ) * singularNormalization N)
    (h9 : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon9 N ≤ (savedU9 + δ) * singularNormalization N)
    (h1011 : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon10 N + currentChenUpsilon11 N (fun _ => False) ≤
        (savedU1011 + 2 * δ) * singularNormalization N) :
    ∀ᶠ N : ℕ in atTop, Even N → (973 / 500 : ℝ) * singularNormalization N ≤ (D12 N : ℝ) := by
  have hreserve : 0 < baselineReserve := by norm_num [baselineReserve]
  let δ := 4 * baselineReserve / 10
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hbridge := eventually_currentChenPairedPrimeSum_sub_normalized_error_le_four_D12
    (4 * baselineReserve) (by positivity)
  filter_upwards [hstarts δ hδ, h34 δ hδ, h5 δ hδ,
    eventually_manuscript_Upsilon6_ge_S1 h6 δ hδ, h7 δ hδ, h8 δ hδ, h9 δ hδ,
    h1011 δ hδ, hbridge, eventually_singularNormalization_pos]
    with N hNstarts hN34 hN5 hN6 hN7 hN8 hN9 hN1011 hNbridge hH
  intro hEven
  have hsum : (4 * s1BaselineWithSixth (30193 / 10000) + 4 * baselineReserve) *
      singularNormalization N ≤ currentChenPairedPrimeSum N (fun _ => False) := by
    have hs := hNstarts hEven
    have h34' := hN34 hEven
    have h5' := hN5 hEven
    have h6' := hN6 hEven
    have h7' := hN7 hEven
    have h8' := hN8 hEven
    have h9' := hN9 hEven
    have h1011' := hN1011 hEven
    dsimp only [δ] at hs h34' h5' h6' h7' h8' h9' h1011'
    rw [currentChenPairedPrimeSum_eq_upsilon]
    dsimp only [s1BaselineWithSixth, root]
    nlinarith only [hs, h34', h5', h6', h7', h8', h9', h1011']
  have hcoefficient := (s1BaselineWithSixth_gt_of_floor (le_refl (30193 / 10000 : ℝ))).le
  have hscaled := mul_le_mul_of_nonneg_right hcoefficient hH.le
  linarith only [hscaled, hsum, hNbridge (fun _ => False)]

end

end ImbalancedChen.P5OriginalCoefficientArithmetic
