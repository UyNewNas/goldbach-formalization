import ImbalancedChen.P5ZU1011OriginalSixteenJointNearCapCompiler

/-!
F043.6.roles: reconstruct the physical Z<=N obligation from the
actual original all16 near-cap compiler and joint selector, not from a
new cutoff premise. This is a fresh candidate, NOT a recovery of the
missing original draft P5All16CanonicalFineWordNoZGuard.
-/
namespace ImbalancedChen.P5Z.F043V4PhysicalCutoff
noncomputable section
open ImbalancedChen
open Classical
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap

theorem all16_physical_Z_le_N {n N : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {E : ℕ × ℕ → Prop} {t : Four}
    (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E) :
    U1011OriginalSixteenJointNearCapCompiler.Z n N eta t ≤ (N : ℝ) := by
  have hlegal := U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht
  have hs : t ∈ jointSelector N E := (Finset.mem_filter.mp ht).1
  have hp := (mem_chenAdditivePrimeCarrier.mp (joint_carrier_order hs).1).1
  have hpN : t.1.1 ≤ N := by omega
  exact hlegal.2.2.1.trans (by exact_mod_cast hpN)

#print axioms all16_physical_Z_le_N
end
end ImbalancedChen.P5Z.F043V4PhysicalCutoff
