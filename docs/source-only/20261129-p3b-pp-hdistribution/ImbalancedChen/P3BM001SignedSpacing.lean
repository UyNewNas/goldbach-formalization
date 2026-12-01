import Mathlib

/-!
The signed quotient used in the first bare E2 change of variables.
The arithmetic depends only on the physical congruence, the two original
sample intervals and invertibility at the actual reciprocal modulus.
-/

namespace ImbalancedChen.Part3.M001

/-- The original signed difference after division by its physical q*d. -/
def actualE3Spacing (q d n₁ n₂ : ℕ) : ℤ :=
  ((n₁:ℤ)-n₂) / ((q*d:ℕ):ℤ)

/-- The physical congruence supplies exact signed division. -/
theorem actualE3Spacing_mul_of_modEq {q d n₁ n₂ : ℕ}
    (hmod : Nat.ModEq (q*d) n₁ n₂) :
    ((q*d:ℕ):ℤ) * actualE3Spacing q d n₁ n₂ = (n₁:ℤ)-n₂ := by
  have hdvd : ((q*d:ℕ):ℤ) ∣ ((n₁:ℤ)-n₂) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
  unfold actualE3Spacing
  rw [mul_comm]
  exact Int.ediv_mul_cancel hdvd

private theorem actualE3Spacing_natAbs_of_modEq {q d n₁ n₂ : ℕ}
    (hmod : Nat.ModEq (q*d) n₁ n₂) :
    ((n₁:ℤ)-n₂).natAbs = q*d*(actualE3Spacing q d n₁ n₂).natAbs := by
  have hmul := actualE3Spacing_mul_of_modEq hmod
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using (congrArg Int.natAbs hmul).symm

/-- A nonzero separated difference recovers the physical q exactly. -/
theorem actualE3Spacing_nonzero_recover_q_of_modEq {q d n₁ n₂ : ℕ}
    (hmod : Nat.ModEq (q*d) n₁ n₂) (hd : 0 < d) (hne : n₁ ≠ n₂) :
    actualE3Spacing q d n₁ n₂ ≠ 0 ∧
      q = ((n₁:ℤ)-n₂).natAbs / (d*(actualE3Spacing q d n₁ n₂).natAbs) := by
  have hmul := actualE3Spacing_mul_of_modEq hmod
  have hne' : actualE3Spacing q d n₁ n₂ ≠ 0 := by
    intro hz
    have hΔ : (0:ℤ) = (n₁:ℤ)-n₂ := by simpa only [hz,mul_zero] using hmul
    apply hne
    exact_mod_cast (show (n₁:ℤ)=n₂ by omega)
  refine ⟨hne', ?_⟩
  rw [actualE3Spacing_natAbs_of_modEq hmod,mul_assoc,
    Nat.mul_div_cancel _ (Nat.mul_pos hd (Int.natAbs_pos.mpr hne'))]

/-- The exact lower separation and upper diameter bounds at q*d. -/
theorem actualE3Spacing_abs_bounds_of_modEq {U T : ℝ} {q d n₁ n₂ : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hmod : Nat.ModEq (q*d) n₁ n₂)
    (hn₁ : U≤(n₁:ℝ) ∧ (n₁:ℝ)≤2*U) (hn₂ : U≤(n₂:ℝ) ∧ (n₂:ℝ)≤2*U)
    (hsep : T ≤ |(n₁:ℝ)-n₂|) :
    T / ((q:ℝ)*d) ≤ ((actualE3Spacing q d n₁ n₂).natAbs:ℝ) ∧
      ((actualE3Spacing q d n₁ n₂).natAbs:ℝ) ≤ U / ((q:ℝ)*d) := by
  have habs := actualE3Spacing_natAbs_of_modEq hmod
  have hcast : (((n₁:ℤ)-n₂).natAbs:ℝ) = |(n₁:ℝ)-n₂| := by
    have h := congrArg (fun t : ℤ => (t:ℝ)) (Int.natCast_natAbs ((n₁:ℤ)-n₂))
    simpa only [Int.cast_natCast,Int.cast_abs,Int.cast_sub] using h
  have hreal : ((q:ℝ)*d)*((actualE3Spacing q d n₁ n₂).natAbs:ℝ) = |(n₁:ℝ)-n₂| := by
    have hreal' : ((q:ℝ)*d)*((actualE3Spacing q d n₁ n₂).natAbs:ℝ) =
        (((n₁:ℤ)-n₂).natAbs:ℝ) := by exact_mod_cast habs.symm
    exact hreal'.trans hcast
  have hp : 0 < (q:ℝ)*d := mul_pos (by exact_mod_cast hq) (by exact_mod_cast hd)
  refine ⟨(div_le_iff₀ hp).mpr ?_, (le_div_iff₀ hp).mpr ?_⟩
  · simpa only [mul_comm] using hsep.trans_eq hreal.symm
  · rw [mul_comm,hreal]
    exact abs_le.mpr ⟨by linarith [hn₂.2,hn₁.1],by linarith [hn₁.2,hn₂.1]⟩

/-- Exact cancellation in the finite reciprocal character argument.
The residue and frequency remain signed integers. -/
theorem actualE3Spacing_zmod_inverse_cancel
    {q d n₁ n₂ L : ℕ} [NeZero L] (hmod : Nat.ModEq (q*d) n₁ n₂)
    (A h : ℤ) (b c : ZMod L) (hb : IsUnit b) (hc : IsUnit c)
    (hbc : b = c*((q*d:ℕ):ZMod L)) :
    ((A*h*((n₁:ℤ)-n₂):ℤ):ZMod L)*b⁻¹ =
      ((A*h*actualE3Spacing q d n₁ n₂:ℤ):ZMod L)*c⁻¹ := by
  let p := ((q*d:ℕ):ZMod L)
  have hInv : p*b⁻¹ = c⁻¹ := by
    calc
      _ = (c⁻¹*c)*(p*b⁻¹) := by rw [ZMod.inv_mul_of_unit _ hc,one_mul]
      _ = c⁻¹*(b*b⁻¹) := by rw [hbc]; dsimp only [p]; ring
      _ = _ := by rw [ZMod.mul_inv_of_unit _ hb,mul_one]
  have hΔ : ((((n₁:ℤ)-n₂):ℤ):ZMod L) = p*(actualE3Spacing q d n₁ n₂:ZMod L) := by
    simpa only [Int.cast_mul,Int.cast_natCast,p] using
      (congrArg (fun t : ℤ => (t:ZMod L)) (actualE3Spacing_mul_of_modEq hmod)).symm
  simp only [Int.cast_mul]
  rw [hΔ]
  calc
    _ = (A:ZMod L)*(h:ZMod L)*(actualE3Spacing q d n₁ n₂:ZMod L)*(p*b⁻¹) := by ring
    _ = _ := by rw [hInv]

end ImbalancedChen.Part3.M001
