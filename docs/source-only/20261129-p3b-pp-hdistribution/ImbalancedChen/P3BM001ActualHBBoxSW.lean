import ImbalancedChen.P3BActualMediumFamily
import ImbalancedChen.P3BWMediumDyadicBoxes

/-!
Uniform auxiliary Siegel–Walfisz on the original first Heath–Brown
occurrence, after the physical half-open modulus subdivision. The
selected signed alpha, real Möbius cutoff and complementary owner
stay on the original row. Only modulus fields are changed.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open P3BActualMediumFamily
universe u

/-- The actual first-occurrence HB family supplies the original M-001
SW predicate for every half-open physical modulus box, with auxiliary
divisor order one and a single original-target threshold. -/
theorem actualHBRow_uniformAuxiliarySW_on_boxes
    (K : ℕ) (hK : 2 ≤ K) {b kappa width kap zeta : ℝ}
    (hwidth : 0 < width) (hkap : 0 < kap) (hzeta : 0 < zeta)
    (hgap : 1/(1+kap) < 1-kappa-width) :
    ∃ N0 : ℕ, ∀ {J : Type u} (r : J → Row K b kappa width zeta)
      (box : J → ℕ × ℕ × ℕ) (g₁ g₂ g₃ : J → ℕ → ℂ),
      (∀ j, N0 ≤ (r j).N) →
      UniformAuxiliarySW (fun j =>
        ({ (r j).atom with gamma1 := g₁ j, gamma2 := g₂ j, gamma3 := g₃ j
          }).halfOpenModulusBox (box j)) 1 := by
  obtain ⟨N0,h⟩ := exists_actual_medium_family_nonmodulus_licences
    K hK (b := b) hwidth hkap hzeta hgap
  let I := {s : Row K b kappa width zeta // N0 ≤ s.N}
  have hSW : UniformAuxiliarySW (fun s : I => s.val.atom) 1 := h.1
  refine ⟨N0, ?_⟩
  intro J r box g₁ g₂ g₃ hr
  exact uniformAuxiliarySW_halfOpenModulusBox (fun s : I => s.val.atom) 1 hSW
    (fun j => ⟨r j,hr j⟩) box g₁ g₂ g₃

end

end ImbalancedChen.Part3.M001
