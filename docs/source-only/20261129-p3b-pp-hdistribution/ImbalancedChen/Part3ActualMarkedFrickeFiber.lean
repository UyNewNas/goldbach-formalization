import ImbalancedChen.Part3ActualMarkedBruhatTest
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp

/-! The fixed positive-denominator integral in the original oriented
cusp-one chart, with the positive common mark and the signed B15 mark. -/
namespace ImbalancedChen.Part3.ActualMarkedFrickeFiber

noncomputable section
open Set MeasureTheory Complex
open OriginalSmoothPoissonTail
open OriginalSmoothPoissonTail.Physical
open OriginalNonzeroCuspOneSource20261102
open InfinityZeroActualFiberFourier20261026a
open InfinityZeroActualFiberGeometricPair20261026a
open OriginalContinuousPoincarePackets20261110
open ActualMarkedBruhatTest20261112
open ImbalancedChen.Part3.M001 (F041BetaKey)

private theorem star_stdAddChar {c : ℕ} [NeZero c] (x : ZMod c) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hn : ‖ZMod.stdAddChar x‖ = 1 := by
    simpa only [ZMod.stdAddChar_apply] using Circle.norm_coe (ZMod.toCircle x)
  have hneg : ZMod.stdAddChar (-x) * ZMod.stdAddChar x = 1 := by
    rw [← ZMod.stdAddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hstar : star (ZMod.stdAddChar x) * ZMod.stdAddChar x = 1 := by
    rw [mul_comm]
    change ZMod.stdAddChar x * (starRingEnd ℂ) (ZMod.stdAddChar x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]
  exact (eq_inv_of_mul_eq_one_left hstar).trans (eq_inv_of_mul_eq_one_left hneg).symm

private theorem star_kloosterman {c : ℕ} [NeZero c] (m n : ℤ) :
    star (kloosterman c m n) = kloosterman c (-m) (-n) := by
  rw [kloosterman_eq_zmod (c := c), kloosterman_eq_zmod (c := c)]
  simp only [star_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : IsUnit u
  · simp only [if_pos hu, star_stdAddChar, Int.cast_neg]
    congr 1
    ring
  · simp only [if_neg hu, star_zero]

theorem f041_oriented_scaled_fiber (a : MediumAtom) (q : F041BetaKey) (hz : 0 < q.2)
    (d : ℕ+) (m : ℕ) (hm : 0 < m) (negativeM : Bool)
    (hmark : a.residue * q.1 ≠ 0) (ψ φ : ℝ → ℂ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hposψ : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hposφ : tsupport φ ⊆ Ioi (0 : ℝ)) :
    letI : NeZero (d : ℕ) := ⟨d.property.ne'⟩
    let h : ℤ := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let C := zeroModulus q.2 d
    let u := 4 * Real.pi * Real.sqrt ((m : ℝ) * (h.natAbs : ℝ)) / C
    star (∫ y : ℝ, mixedFiberPairSlice q.2 hz d (m : ℤ) h
      (scaledSeed (m : ℤ) ψ) (scaledSeed h φ) y) =
        if hd : q.2.Coprime (d : ℕ) then
          P3Period64NativeReconstructionSourceOnly.e (-(h : ℝ) / (q.2 : ℝ)) *
            cuspOneMatrixSum q.2 d hd (m : ℤ) h *
            (orbitTest h.sign ψ φ u / (C : ℂ))
        else 0 := by
  let _ : NeZero q.2 := ⟨hz.ne'⟩
  let _ : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  intro h C u
  have hnz : h ≠ 0 := by dsimp [h]; split_ifs <;> simpa only [neg_ne_zero] using hmark
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨Hψ, Hcψ, Hpψ⟩ := scaled_test (m : ℤ) hmz ψ hψ hcψ hposψ
  obtain ⟨Hφ, Hcφ, Hpφ⟩ := scaled_test h hnz φ hφ hcφ hposφ
  rw [integrated_actualMixedFiber_eq_geometric q.2 hz d (m : ℤ) h _ _
    Hψ Hcψ Hpψ Hφ Hcφ Hpφ]
  by_cases hd : q.2.Coprime (d : ℕ)
  · rw [if_pos hd, dif_pos hd, star_mul, star_kloosterman]
    rw [neg_neg, neg_mul, neg_neg]
    rw [physical_kloosterman_eq_cuspOne q.2 d hz hd, orbit_integral q.2 d m hm h hnz]
    simp only [neg_div]
    exact mul_comm _ _
  · simp only [if_neg hd, dif_neg hd, zero_mul, star_zero]

end
end ImbalancedChen.Part3.ActualMarkedFrickeFiber
