import ImbalancedChen.Part3InfinityZeroActualFiberGeometricPair

/-! The original physical height dilation, independently of the spectral
construction of the continuous Poincaré vector. -/
namespace ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110

noncomputable section
open Set

def scaledSeed (m : ℤ) (ψ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ((Real.sqrt |(m : ℝ)| : ℝ) : ℂ)⁻¹ * ψ (|(m : ℝ)| * y)

theorem scaled_test (m : ℤ) (hm : m ≠ 0) (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hpos : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    Continuous (scaledSeed m ψ) ∧ HasCompactSupport (scaledSeed m ψ) ∧
      tsupport (scaledSeed m ψ) ⊆ Ioi (0 : ℝ) := by
  let c := |(m : ℝ)|
  have hC : 0 < c := abs_pos.mpr (by exact_mod_cast hm)
  let E : ℝ ≃ₜ ℝ := Homeomorph.smulOfNeZero c hC.ne'
  let g : ℝ → ℂ := ψ ∘ E
  let A : ℝ → ℂ := fun _ => ((Real.sqrt c : ℝ) : ℂ)⁻¹
  have hg : HasCompactSupport g := hc.comp_homeomorph E
  have hs : tsupport g = E ⁻¹' tsupport ψ := tsupport_comp_eq_preimage ψ E
  have hA : Continuous A := continuous_const
  have cg : Continuous g := hψ.comp E.continuous
  change Continuous (A * g) ∧ HasCompactSupport (A * g) ∧ tsupport (A * g) ⊆ Ioi 0
  refine ⟨hA.mul cg, hg.mul_left, ?_⟩
  intro y hy
  have hgy : y ∈ tsupport g := tsupport_mul_subset_right hy
  rw [hs] at hgy
  have hyc : 0 < c * y := hpos hgy
  exact (mul_pos_iff_of_pos_left hC).mp hyc

end
end ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110
