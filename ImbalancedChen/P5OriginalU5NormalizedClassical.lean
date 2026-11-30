import ImbalancedChen.P5OriginalU5ClassicalBV
import ImbalancedChen.P5OriginalU5PrimitiveRecentering
import ImbalancedChen.P5OriginalU5ProjectionBudget

/-! The original U5 count with the full projection and the signed
primitive discrepancy above the classical cutoff. -/

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open Filter
open scoped Classical BigOperators
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

def primitiveClassicalComplement (B : ℝ) (N : ℕ) (β : ℝ)
    (P : (ℕ × ℕ) → List ℕ → Bool) : ℝ :=
  ∑ q ∈ (physicalModuli N β P).filter (fun q => panModulusCutoff N B < q),
    physicalRho N β P q * finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q

/-- The classical AP range and both outer prime costs fit in any fixed
normalized reserve together with the shared-beta projection loss. -/
theorem eventually_originalU5_normalized_count_beyond_classical (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ β : ℝ, 0 < β → β < 1 / 8 → β < b →
      ∀ᶠ N : ℕ in atTop, Even N → ∀ P : (ℕ × ℕ) → List ℕ → Bool,
        fullProjectedMainSum N P + primitiveClassicalComplement B N β P -
          δ * singularNormalization N ≤ currentChenUpsilon5 N := by
  obtain ⟨A, hA, hreserve⟩ := eventual_projection_reserve
  let η := (δ / 2) / A
  have hη : 0 < η := div_pos (half_pos hδ) hA
  have hpay : A * η = δ / 2 := by
    dsimp [η]
    field_simp [hA.ne']
  obtain ⟨b, hb, B, hB, hprojected⟩ :=
    eventually_originalU5_projected_lower_classical_paid η (δ / 4) hη (by positivity)
  refine ⟨b, hb, B, hB, ?_⟩
  intro β hβ hβ8 hβb
  filter_upwards [hprojected β hβ hβ8 hβb, hreserve,
    eventually_abs_prefixAP_sub_primitive_le (δ / 4) (by positivity)] with N hp hR hcentred
  intro heven P
  have hr := hR η hη.le
  rw [hpay] at hr
  have htail := hcentred heven β hβ hβ8 P
    ((physicalModuli N β P).filter (fun q => panModulusCutoff N B < q))
    (Finset.filter_subset _ _)
  change |classicalComplement B N β P - primitiveClassicalComplement B N β P| ≤ _ at htail
  linarith only [hp heven P, hr, (abs_le.mp htail).1]

end

end ImbalancedChen.P5OriginalU5CausalFinite
