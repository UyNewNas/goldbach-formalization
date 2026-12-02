import ImbalancedChen.Part3CompactCuspParabolicL2
import Mathlib.MeasureTheory.Function.L2Space

/-! Compatibility of the original parabolic trace with the actual
level action and its compact-support bound. -/
namespace ImbalancedChen.Part3.CompactCuspParabolicPairing20261025a

noncomputable section
open Set MeasureTheory Filter
open scoped UpperHalfPlane Pointwise
open ImbalancedChen.Part3.ActualInfinityKloostermanSeed20261025a
open ImbalancedChen.Part3.CompactCuspParabolicL220261025a
open ImbalancedChen.Part3.GammaInfinityTranslationStrip20261025a
open ImbalancedChen.Part3.Gamma0ParabolicCosetRows20261025a
open ImbalancedChen.Part3.Gamma0ParabolicEffectiveDecomposition20261025a
open ImbalancedChen.Part3.Gamma0ActualParabolicUnfolding20261025a
open ImbalancedChen.Part3.Gamma0EffectiveActionKernel20261024z
open ImbalancedChen.Part3.Gamma0EffectiveFiniteUnfolding20261025a
open ImbalancedChen.Part3.Gamma0ComplexL1PoincareUnfolding20261025a
open ImbalancedChen.Part3.Gamma0CompactGlobalOverlap20261025a
open ImbalancedChen.Part3.Gamma0CompactTensorPoincareC2Core20261025a
open ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a
open ImbalancedChen.Part3.Gamma0CarrierAESection20261025a
open ImbalancedChen.Part3.Gamma0CarrierMeasurableInverse20261025a

/-- The actual H parabolic trace equals its effective compact-indicator
trace everywhere; finite compact overlap licenses the complex reindex. -/
theorem compactCusp_trace_eq_full (N : ℕ) (m : ℤ) (ψ : ℝ → ℂ)
    (hc : HasCompactSupport ψ) (hpos : tsupport ψ ⊆ Ioi (0 : ℝ)) (z : UpperHalfPlane) :
    parabolicTraceComplex N (fourierRadialSeed m ψ) z = complexSeedTrace N (cuspStripSeed m ψ) z := by
  obtain ⟨M, hM, hfinite⟩ := compact_seed_uniform_finite_support N (cuspStripSeed m ψ)
    (cuspSupportK_isCompact ψ hc hpos) (cuspStripSeed_support_subset m ψ)
  obtain ⟨S, _hcard, hzero⟩ := hfinite z
  have hs : Summable (fun e : effectiveGamma0 N => cuspStripSeed m ψ (effectiveMatrixAction N e z)) :=
    summable_of_ne_finset_zero (s := S) hzero
  have hprod := (parabolicEffectiveEquiv N).summable_iff.mpr hs
  have hprod' : Summable (fun p : GammaInfinityCosets N × ℤ =>
      cuspStripSeed m ψ (translate p.2 (parabolicRepresentative N p.1 • z))) := by
    apply hprod.congr
    rintro ⟨q, k⟩
    exact congrArg (cuspStripSeed m ψ) (parabolicPair_action N q k z)
  symm
  change (∑' e : effectiveGamma0 N, cuspStripSeed m ψ (effectiveMatrixAction N e z)) = _
  calc
    _ = ∑' p : GammaInfinityCosets N × ℤ,
        cuspStripSeed m ψ (effectiveMatrixAction N (parabolicEffectiveEquiv N p) z) :=
      ((parabolicEffectiveEquiv N).tsum_eq _).symm
    _ = ∑' p : GammaInfinityCosets N × ℤ,
        cuspStripSeed m ψ (translate p.2 (parabolicRepresentative N p.1 • z)) := by
      apply tsum_congr
      rintro ⟨q, k⟩
      exact congrArg (cuspStripSeed m ψ) (parabolicPair_action N q k z)
    _ = ∑' q : GammaInfinityCosets N, ∑' k : ℤ,
        cuspStripSeed m ψ (translate k (parabolicRepresentative N q • z)) := hprod'.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro q
      exact periodic_strip_indicator_tsum _ (fourierRadialSeed_periodic m ψ) _

/-- Genuine Gamma0 invariance of the actual parabolic trace on H. -/
theorem compactCusp_trace_gamma0_invariant (N : ℕ) (m : ℤ) (ψ : ℝ → ℂ)
    (hc : HasCompactSupport ψ) (hpos : tsupport ψ ⊆ Ioi (0 : ℝ))
    (γ : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    parabolicTraceComplex N (fourierRadialSeed m ψ) (γ • z) =
      parabolicTraceComplex N (fourierRadialSeed m ψ) z := by
  rw [compactCusp_trace_eq_full N m ψ hc hpos, compactCusp_trace_eq_full N m ψ hc hpos]
  unfold complexSeedTrace
  calc
    (∑' q : effectiveGamma0 N, translatedSeed N (cuspStripSeed m ψ) q (γ • z)) =
      ∑' q : effectiveGamma0 N, translatedSeed N (cuspStripSeed m ψ) (q * QuotientGroup.mk γ) z := by
      apply tsum_congr
      intro q
      unfold translatedSeed
      rw [← effectiveMatrixAction_mk_gamma N γ z, ← effectiveMatrixAction_mul]
    _ = ∑' q : effectiveGamma0 N, translatedSeed N (cuspStripSeed m ψ) q z := by
      let F := fun q : effectiveGamma0 N => translatedSeed N (cuspStripSeed m ψ) q z
      exact (Equiv.mulRight (QuotientGroup.mk γ : effectiveGamma0 N)).tsum_eq F

/-- The global bound comes from the actual compact transporter, not from
an assumed boundedness of an automorphic or periodic function. -/
theorem compactCusp_trace_global_bound (N : ℕ) (m : ℤ) (ψ : ℝ → ℂ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hpos : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      ‖parabolicTraceComplex N (fourierRadialSeed m ψ) z‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := cuspStripSeed_bound m ψ hψ hc
  obtain ⟨M, _, hfinite⟩ := compact_seed_uniform_finite_support N (cuspStripSeed m ψ)
    (cuspSupportK_isCompact ψ hc hpos) (cuspStripSeed_support_subset m ψ)
  refine ⟨(M : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB, ?_⟩
  intro z
  rw [compactCusp_trace_eq_full N m ψ hc hpos]
  obtain ⟨S, hcard, hzero⟩ := hfinite z
  rw [complexSeedTrace]
  change ‖∑' q : effectiveGamma0 N, cuspStripSeed m ψ (effectiveMatrixAction N q z)‖ ≤ _
  rw [tsum_eq_sum hzero]
  calc
    _ ≤ ∑ q ∈ S, ‖translatedSeed N (cuspStripSeed m ψ) q z‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ S, B := Finset.sum_le_sum (fun q _ => hb _)
    _ = (S.card : ℝ) * B := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

end
end ImbalancedChen.Part3.CompactCuspParabolicPairing20261025a
