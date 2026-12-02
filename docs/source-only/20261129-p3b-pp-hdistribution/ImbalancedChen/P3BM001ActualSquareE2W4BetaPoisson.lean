import ImbalancedChen.P3BM001ActualSquareE2W4Beta
import ImbalancedChen.Part3PhysicalSmoothReciprocalPoisson

/-! F041, ana:off-diagonal-kernel through the exact physical Poisson formula.
The actual signed beta and its b,c-independent coefficient are unchanged.
The fixed dyadic cutoff is the original bump (centre 3/2, outer radius 1),
so its full support lies in the actual [D/2,5D/2] majorant carrier.
This is a source instantiation, not a spectral estimate: no Kuznetsov,
regular/exceptional norm, packet, or returned-polynomial bound is assumed.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators
open CommonSmoothCutoff OriginalSmoothPoissonTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry (reciprocalPhase)
open private reciprocalAt reciprocalAt_eq from ImbalancedChen.Part3E3FixedDTransport

private theorem f041DyadicCutoff_mem_majorant {D : ℝ} (hD : 0 < D)
    (b : ℕ) (hb : scaledDyadicCutoff D b ≠ 0) :
    b ∈ smoothMajorantCarrier D := by
  have hs : (b : ℝ) / D ∈ tsupport (dyadicBump : ℝ → ℝ) :=
    subset_closure (show (b : ℝ) / D ∈ Function.support (dyadicBump : ℝ → ℝ) from hb)
  rw [dyadicBump.tsupport_eq] at hs
  change |(b : ℝ) / D - 3 / 2| ≤ 1 at hs
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  have hlo : D / 2 ≤ (b : ℝ) := by
    have h := (le_div_iff₀ hD).mp (show (1 : ℝ) / 2 ≤ (b : ℝ) / D by linarith)
    linarith
  have hup : (b : ℝ) ≤ 5 * D / 2 := by
    have h := (div_le_iff₀ hD).mp (show (b : ℝ) / D ≤ 5 / 2 by linarith)
    linarith
  exact mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hup⟩

private theorem f041ReciprocalAt_eq_residuePhase {c : ℕ} [NeZero c]
    (b z : ℕ) (a y : ℤ) (hz : z.Coprime c) :
    reciprocalAt c (b * z) (a * y) =
      Physical.residuePhase a y (z : ℤ) (b : ZMod c) := by
  have hzunit : IsUnit (z : ZMod c) := (ZMod.isUnit_iff_coprime z c).mpr hz
  have hgate : IsUnit ((b : ZMod c) * (z : ZMod c)) ↔ IsUnit (b : ZMod c) :=
    ⟨isUnit_of_mul_isUnit_left, fun h => h.mul hzunit⟩
  rw [reciprocalAt_eq]
  unfold reciprocalPhase Physical.residuePhase
  simp only [Nat.cast_mul, Int.cast_natCast, hgate]

private theorem f041ReciprocalAt_eq_zero_of_level_not_coprime {c : ℕ} [NeZero c]
    (b z : ℕ) (a y : ℤ) (hz : ¬ z.Coprime c) :
    reciprocalAt c (b * z) (a * y) = 0 := by
  rw [reciprocalAt_eq]
  unfold reciprocalPhase
  simp only [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_left, hz, and_false, if_false]

/-- The literal actual kernel with its original b and c support equals
the complete signed integer-frequency Kloosterman series. The level gate
is exactly the unit condition already present in the actual reciprocal
phase. `frequency` includes D/c and the positive m*inverse(z) sign. -/
theorem f041BetaKernel_eq_poisson (a : MediumAtom) (p : F041W4Block)
    (z : F041BetaKey) :
    f041BetaKernel a dyadicCutoff p z =
      ∑ c ∈ smoothMajorantCarrier ((2 : ℝ) ^ p.2.1),
        if z.2.Coprime c then
          (scaledDyadicCutoff ((2 : ℝ) ^ p.2.1) c : ℂ) *
            ∑' m : ℤ, frequency ((2 : ℝ) ^ p.1) c a.residue z.1 (z.2 : ℤ) m
        else 0 := by
  unfold f041BetaKernel
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  have hcpos := smoothMajorantCarrier_pos
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hc
  let : NeZero c := ⟨hcpos.ne'⟩
  by_cases hz : z.2.Coprime c
  · rw [if_pos hz]
    have hzunit : IsUnit ((z.2 : ℤ) : ZMod c) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime z.2 c).mpr hz
    rw [← Physical.finiteKernel_poisson (c := c) (by positivity)
      (smoothMajorantCarrier ((2 : ℝ) ^ p.1))
      (f041DyadicCutoff_mem_majorant (by positivity)) a.residue z.1 (z.2 : ℤ) hzunit]
    unfold Physical.finiteKernel
    rw [mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [f041ReciprocalAt_eq_residuePhase b z.2 a.residue z.1 hz]
    by_cases hbc : b.Coprime c
    · simp only [Physical.residuePhase_nat, if_pos hbc,
        f041W4SmoothWeight, scaledDyadicCutoff, Complex.ofReal_mul]
      ring
    · simp only [Physical.residuePhase_nat, if_neg hbc, mul_zero]
  · rw [if_neg hz]
    apply sum_eq_zero
    intro b hb
    rw [f041ReciprocalAt_eq_zero_of_level_not_coprime b z.2 a.residue z.1 hz]
    simp

/-- The manuscript's actual off-diagonal term now has the exact Poisson
kernel. The original zero-determinant diagonal is kept separately, and
both signs of the nonzero determinant and every integer m remain. -/
theorem f041W4SmoothBlock_eq_diagonal_add_poissonOffDiagonal
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) :
    (f041W4SmoothBlock a k S i y p₁ t H dyadicCutoff p : ℂ) =
      (∑ z ∈ (f041BetaImage a k S i y H p).filter (fun z => z.1 = 0),
        f041ActualBeta a k S i y p₁ t H p z * f041BetaKernel a dyadicCutoff p z) +
      ∑ z ∈ (f041BetaImage a k S i y H p).filter (fun z => z.1 ≠ 0),
        f041ActualBeta a k S i y p₁ t H p z *
          (∑ c ∈ smoothMajorantCarrier ((2 : ℝ) ^ p.2.1),
            if z.2.Coprime c then
              (scaledDyadicCutoff ((2 : ℝ) ^ p.2.1) c : ℂ) *
                ∑' m : ℤ, frequency ((2 : ℝ) ^ p.1) c a.residue z.1 (z.2 : ℤ) m
            else 0) := by
  rw [f041W4SmoothBlock_eq_diagonal_add_offDiagonal]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [f041BetaKernel_eq_poisson]

end
end ImbalancedChen.Part3.M001

