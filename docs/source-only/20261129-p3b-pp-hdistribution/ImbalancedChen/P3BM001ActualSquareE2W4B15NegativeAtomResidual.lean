import ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeAtomL2
import ImbalancedChen.Part3ActualFrameL2Fourier
import ImbalancedChen.Part3ActualQuotientConstantL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Fourier.AddCircle

/-! Both original B15 packets have zero projection to the physical
constant line on their own finite-volume quotient. -/

namespace ImbalancedChen.Part3.OriginalResidualPoincarePackets20261110

noncomputable section
open Set MeasureTheory Filter Complex
open scoped MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b
open ActualContinuousPoincarePairing20261110 OriginalContinuousPoincarePackets20261110

local instance periodOne_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem constant_horizontal (N : ℕ) [NeZero N] (g : SL(2, ℤ)) (m : ℤ)
    (hm : m ≠ 0) (y : ℝ) (hy : 0 < y) :
    frameFourier N (NeZero.pos N) g (fun _ => 1) m y = 0 := by
  rw [frameFourier_positive_height N _ g _ m hy]
  simp only [mul_one, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hC : _root_.fourierCoeff (_root_.fourier (T := (1 : ℝ)) (-m)) 0 = 0 := by
    simpa [Pi.single_apply, hm, Ne.symm hm] using
      congrFun (_root_.fourierCoeff_fourier (T := (1 : ℝ)) (-m)) 0
  have HI := _root_.fourierCoeff_eq_intervalIntegral
    (_root_.fourier (T := (1 : ℝ)) (-m)) 0 (0 : ℝ)
  simpa only [hC, neg_zero, _root_.fourier_zero, one_smul, zero_add, one_div_one]
    using HI.symm

private theorem seed_zero (N : ℕ) [NeZero N] (one : Bool) (m : ℤ) (hm : m ≠ 0)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    (∫ u, originalPoincare N one m ψ u ∂carrierPushforward N) = 0 := by
  have H : (∫ u, star (originalPoincare N one m ψ u) ∂carrierPushforward N) = 0 := by
    rw [original_eq_framed N one m ψ hc hp]
    have J := framePoincare_pairing_eq_fourier N (NeZero.pos N) (originalFrame one) m ψ hψ hc hp
      (fun _ => (1 : ℂ)) (constant_memLp_two N)
    simp only [mul_one] at J
    rw [J]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [constant_horizontal N (originalFrame one) m hm y hy, mul_zero, smul_zero]
    rfl
  simpa only [Complex.star_def, ← integral_conj, Complex.conj_conj, map_zero]
    using congrArg (starRingEnd ℂ) H

private theorem packet_zero (N : ℕ) [NeZero N] (one : Bool) (S : Finset ℕ) (w : ℕ → ℂ)
    (ind : ℕ → ℤ) (hn : ∀ b ∈ S, ind b ≠ 0) (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    (∫ u, packet N one S w ind ψ u ∂carrierPushforward N) = 0 := by
  let : IsFiniteMeasure (carrierPushforward N) := ⟨carrierPushforward_finite N⟩
  have hI (b : ℕ) (hb : b ∈ S) : Integrable (fun u => star (w b) *
      originalPoincare N one (ind b) (scaledSeed (ind b) ψ) u) (carrierPushforward N) := by
    have hn' (n : ℕ) (h : n ∈ ({b} : Finset ℕ)) : ind n ≠ 0 := by
      rw [Finset.mem_singleton.mp h]
      exact hn b hb
    have hLp := (packet_L2 N one {b} w ind hn' ψ hψ hc hp).integrable (by norm_num)
    unfold packet at hLp
    simpa only [Finset.sum_singleton] using hLp
  change (∫ u, ∑ b ∈ S, star (w b) *
    originalPoincare N one (ind b) (scaledSeed (ind b) ψ) u ∂carrierPushforward N) = 0
  rw [integral_finsetSum S hI]
  apply Finset.sum_eq_zero
  intro b hb
  obtain ⟨h₁, h₂, h₃⟩ := scaled_test (ind b) (hn b hb) ψ hψ hc hp
  rw [integral_const_mul, seed_zero N one (ind b) (hn b hb) _ h₁ h₂ h₃, mul_zero]

/-- The physical constant projection is zero for the original packet L²
class, with nonzero marks and the original scaled compact tests. -/
theorem packet_constant_projection_zero (N : ℕ) [NeZero N] (one : Bool) (S : Finset ℕ)
    (w : ℕ → ℂ) (ind : ℕ → ℤ) (hn : ∀ b ∈ S, ind b ≠ 0) (ψ : ℝ → ℂ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    (ℂ ∙ constantL2 N).starProjection
      ((packet_L2 N one S w ind hn ψ hψ hc hp).toLp (packet N one S w ind ψ)) = 0 := by
  rw [Submodule.starProjection_singleton, constantL2_inner,
    integral_congr_ae (packet_L2 N one S w ind hn ψ hψ hc hp).coeFn_toLp,
    packet_zero N one S w ind hn ψ hψ hc hp, zero_div, zero_smul]

end
end ImbalancedChen.Part3.OriginalResidualPoincarePackets20261110

namespace ImbalancedChen.Part3.M001

noncomputable section
open Gamma0ActualConstantMode20261025a
open OriginalResidualPoincarePackets20261110 (packet_constant_projection_zero)
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorWindows20261112 (pattern_test right_test)
open CommonIntervalFourier (commonBlock)
open P3NativePeriod64SamplingSourceOnly (D4)

/-- The actual cusp-one and infinity vectors of the fixed B15 opposite
atom have zero projection to the constant line of the same level. -/
theorem f041B15_negativeAtom_constant_projections_zero
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (l : D4 → ℤ)
    (z : ℕ) [NeZero z] (ξ : Modes) :
    (ℂ ∙ constantL2 z).starProjection
      (f041B15_negativeAtom_cuspOneVector a k S i y p₁ t₀ H p Y Z negativeU negativeM l z ξ) = 0 ∧
    (ℂ ∙ constantL2 z).starProjection (f041B15_negativeAtom_infinityVector p X j l z ξ) = 0 := by
  constructor
  · unfold f041B15_negativeAtom_cuspOneVector
    obtain ⟨hφ, hcφ, hpφ⟩ := right_test ξ.1.2 ξ.2.2
    refine packet_constant_projection_zero _ _ _ _ _ ?_ _ hφ hcφ hpφ
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
    let h (q : F041BetaKey) := if negativeM then -(a.residue * q.1) else a.residue * q.1
    have hh : h q < 0 := (Finset.mem_filter.mp hq).2.2
    change h ((Encodable.decode (Encodable.encode q) : Option F041BetaKey).getD (0, z)) ≠ 0
    rw [Encodable.encodek]
    exact hh.ne
  · unfold f041B15_negativeAtom_infinityVector
    obtain ⟨hψ, hcψ, hpψ⟩ := pattern_test ξ.1.1 ξ.2.1
    refine packet_constant_projection_zero _ _ _ _ _ ?_ _ hψ hcψ hpψ
    intro n hn
    have hI : n ∈ Finset.Ico (2 ^ j)
        (min (2 ^ (j + 1)) (f041CommonPoissonCutoff (2 ^ p.1) (2 ^ p.2.1) X + 1)) := hn
    have hpos := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hI).1
    exact_mod_cast hpos.ne'

end
end ImbalancedChen.Part3.M001
