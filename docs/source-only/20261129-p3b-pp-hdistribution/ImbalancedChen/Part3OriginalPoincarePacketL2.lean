import ImbalancedChen.Part3ActualMarkedGeometricSeries

/-! The original marked spatial packets as elements of the true quotient
L². The cusp-one proof uses the same verified Fricke representative. -/
namespace ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110
noncomputable section
open Set MeasureTheory Complex
open Gamma0QuotientCellPushforward20261025a ActualContinuousPoincarePairing20261110
open CompactCuspParabolicL220261025a InfinityZeroActualQuotientL220261026b
open ActualCuspOneGeometricPairing20261112 (one_zero_vector_ae)

theorem packet_L2 (N : ℕ) [NeZero N] (one : Bool) (S : Finset ℕ) (w : ℕ → ℂ) (ind : ℕ → ℤ)
    (hn : ∀ b ∈ S, ind b ≠ 0) (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hpos : tsupport ψ ⊆ Ioi (0 : ℝ)) : MemLp (packet N one S w ind ψ) 2 (carrierPushforward N) := by
  apply memLp_finsetSum S
  intro b hb
  obtain ⟨h₁, h₂, h₃⟩ := scaled_test (ind b) (hn b hb) ψ hψ hc hpos
  apply MemLp.const_mul'
  cases one
  · exact compactCuspPoincare_memLp_two N (ind b) _ h₁ h₂ h₃
  · exact (memLp_congr_ae (one_zero_vector_ae N (ind b) _ h₂ h₃)).mpr
      ((zeroCuspPoincare_memLp_two N (NeZero.pos N) (ind b) _ h₁ h₂ h₃).const_mul
        (_root_.fourier (ind b) ((-(1 / (N : ℝ)) : ℝ) : UnitAddCircle)))

end
end ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110
