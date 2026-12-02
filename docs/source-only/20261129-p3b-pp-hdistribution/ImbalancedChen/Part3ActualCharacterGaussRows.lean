import ImbalancedChen.Part3ActualCharacterSpatialContinuity
import ImbalancedChen.Part3PowerSeedFourierLaplaceFubini

/-! The finite residue evaluation in the original physical Fourier row.
The conjugated character is evaluated at the signed integer quotient. -/
namespace ImbalancedChen.Part3.ActualCharacterPoissonRows20261110

noncomputable section
open PowerSeedFourierLaplaceFubini

def shift (c q : ℕ) (p : ZMod q × ZMod c) : ℝ :=
  (p.1.val : ℝ) / ((c : ℝ)*q) + (p.2.val : ℝ) / c

private theorem phase_residue (m : ℕ) [NeZero m] (b : ℤ) (r : ZMod m) :
    fourierPhase (-b) ((r.val : ℝ)/m) = ZMod.stdAddChar ((b : ZMod m)*r) := by
  have he : (b : ZMod m)*r = ((b*(r.val : ℤ) : ℤ) : ZMod m) := by simp
  rw [he,ZMod.stdAddChar_coe]
  unfold fourierPhase
  congr 1
  push_cast
  ring

private theorem phase_add (n : ℤ) (x y : ℝ) :
    fourierPhase n (x+y) = fourierPhase n x * fourierPhase n y := by
  unfold fourierPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem gauss_ne_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : gauss χ ≠ 0 := by
  intro h
  have hF : ZMod.dft (χ : ZMod q → ℂ) = 0 := by
    ext k
    simpa [gauss] using (hχ.fourierTransform_eq_inv_mul_gaussSum k).trans
      (by rw [show gaussSum χ ZMod.stdAddChar = 0 from h,mul_zero])
  have h0 : (χ : ZMod q → ℂ) = 0 := ZMod.dft.injective (by simpa using hF)
  simpa using congrFun h0 1

theorem phase_sum (c q : ℕ) [NeZero c] [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ℤ) :
    (∑ p : ZMod q × ZMod c, χ p.1 * fourierPhase (-n) (shift c q p)) =
      if (c : ℤ) ∣ n then (c : ℂ)*star (χ ((n/(c : ℤ) : ℤ) : ZMod q))*gauss χ
      else 0 := by
  classical
  have hu : (∑ u : ZMod c, fourierPhase (-n) ((u.val : ℝ)/c)) =
      if (c : ℤ) ∣ n then (c : ℂ) else 0 := by
    simp_rw [phase_residue c n, mul_comm (n : ZMod c)]
    rw [AddChar.sum_mulShift (n : ZMod c) (ZMod.isPrimitive_stdAddChar c)]
    simp only [ZMod.card, ZMod.intCast_zmod_eq_zero_iff_dvd]
    split_ifs <;> simp
  calc
    _ = (∑ v : ZMod q, χ v * fourierPhase (-n) ((v.val : ℝ)/((c : ℝ)*q))) *
        (∑ u : ZMod c, fourierPhase (-n) ((u.val : ℝ)/c)) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [shift,phase_add,mul_assoc]
    _ = _ := by
      rw [hu]
      split_ifs with hd
      · obtain ⟨b,hb⟩ := hd
        have hdiv : n/(c : ℤ) = b := by
          rw [hb,Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne c)]
        have hp (v : ZMod q) : fourierPhase (-n) ((v.val : ℝ)/((c : ℝ)*q)) =
            ZMod.stdAddChar ((b : ZMod q)*v) := by
          rw [← phase_residue, hb]
          unfold fourierPhase
          congr 1
          push_cast
          field_simp [show (c : ℂ) ≠ 0 by exact_mod_cast NeZero.ne c,
            show (q : ℂ) ≠ 0 by exact_mod_cast NeZero.ne q]
        have hg := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (b : ZMod q)
        simp_rw [hp]
        rw [hdiv,MulChar.star_apply']
        change gaussSum χ (ZMod.stdAddChar.mulShift (b : ZMod q)) * c = _
        rw [hg,gauss]
        ring
      · exact mul_zero _

end
end ImbalancedChen.Part3.ActualCharacterPoissonRows20261110
