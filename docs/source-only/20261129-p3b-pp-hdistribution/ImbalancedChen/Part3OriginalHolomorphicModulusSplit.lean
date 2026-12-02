import ImbalancedChen.Part3OriginalHolomorphicProjectionMarks
import ImbalancedChen.Part3OriginalFullModulusTestJets

/-! The original positive Kloosterman sum as its holomorphic contribution,
its exact collision term, and the unchanged residual series. -/
namespace ImbalancedChen.Part3.OriginalHolomorphicWeightSum20261112
noncomputable section
open Set
open ActualPositiveHolomorphicDiagonal20261112 (diagonalMoment)
open OriginalOppositeMarkedKuznetsov20261112 (modulusTerm)
open InfinityZeroActualFiberFourier20261026a (zeroModulus)
open OriginalFullModulusTestJets20261102 (spectralTest_tsupport_strict)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

private theorem compact_modulus_norm_summable (z m : ℕ) [NeZero z] (h : ℤ)
    (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun d : ℕ+ => ‖modulusTerm (spectralTest ell Y) z m h d‖) := by
  let K : ℝ := 4*Real.pi*Real.sqrt ((m : ℝ)*(h.natAbs : ℝ))
  have hz : 0 < Real.sqrt (z : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos z))
  let b := Real.sqrt (z : ℝ) * (Y/16)
  have hb : 0 < b := mul_pos hz (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (K/b)
  have hMpos : 0 < M := Nat.cast_pos.mp (lt_of_le_of_lt (div_nonneg (by dsimp [K]; positivity) hb.le) hM)
  let F : Finset ℕ+ := Finset.Icc 1 ⟨M, hMpos⟩
  apply summable_of_ne_finset_zero (s := F)
  intro d hd
  have htail : M < (d : ℕ) := lt_of_not_ge (fun hle => hd (Finset.mem_Icc.mpr ⟨d.property, hle⟩))
  have hD : 0 < zeroModulus z d := mul_pos hz (Nat.cast_pos.mpr d.property)
  have hsmall : K / zeroModulus z d < Y / 16 := by
    apply (div_lt_iff₀ hD).mpr
    have H := (div_lt_iff₀ hb).mp (hM.trans (Nat.cast_lt.mpr htail))
    convert H using 1
    dsimp [b, zeroModulus]
    ring
  have hzero : spectralTest ell Y (K / zeroModulus z d) = 0 := by
    by_contra hne
    exact (not_lt_of_ge (spectralTest_tsupport_strict ell hY (subset_tsupport _ hne)).1.le) hsmall
  by_cases hc : z.Coprime (d : ℕ)
  · simp only [modulusTerm, dif_pos hc]
    change ‖_ * spectralTest ell Y (K / zeroModulus z d)‖ = 0
    rw [hzero, mul_zero, norm_zero]
  · simp [modulusTerm, hc]

/-- The exact original transform is split at the same positive marks and
physical moduli. All three modulus series have absolute convergence. -/
theorem positive_modulus_split (z m : ℕ) [NeZero z] {h : ℤ} (hm : 0 < m) (hh : 0 < h)
    (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    let Φ := spectralTest ell Y
    let R := OriginalPositiveStrip20261112.residual ell Y
    Summable (fun d : ℕ+ => ‖modulusTerm Φ z m h d‖) ∧
    Summable (fun d : ℕ+ => ‖modulusTerm (oddProjection ell Y) z m h d‖) ∧
    Summable (fun d : ℕ+ => ‖modulusTerm R z m h d‖) ∧
    (∑' d : ℕ+, modulusTerm Φ z m h d) =
      holSpectrum z m h.natAbs Φ +
        (if z = 1 ∧ (m : ℤ) = h then diagonalMoment 0 Φ / (2 * (Real.pi : ℂ)) else 0) +
        ∑' d : ℕ+, modulusTerm R z m h d := by
  intro Φ R
  have hf := compact_modulus_norm_summable z m h ell hY
  have ho := positive_mark_holomorphic z m hm hh ell hY
  have split (d : ℕ+) : modulusTerm Φ z m h d =
      modulusTerm (oddProjection ell Y) z m h d + modulusTerm R z m h d := by
    by_cases hd : z.Coprime (d : ℕ)
    · simp only [modulusTerm, dif_pos hd, oddProjection, Φ, R]
      ring
    · simp [modulusTerm, hd]
  have hr : Summable (fun d : ℕ+ => modulusTerm R z m h d) :=
    (hf.of_norm.sub ho.1.of_norm).congr (fun d => by rw [split d, add_sub_cancel_left])
  refine ⟨hf, ho.1, hr.norm, ?_⟩
  simp_rw [split]
  rw [ho.1.of_norm.tsum_add hr, ho.2]

end
end ImbalancedChen.Part3.OriginalHolomorphicWeightSum20261112
