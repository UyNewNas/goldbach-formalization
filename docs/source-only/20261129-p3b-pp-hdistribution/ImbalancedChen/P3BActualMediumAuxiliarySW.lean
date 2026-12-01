import ImbalancedChen.P3BActualMediumRoleProfile
import ImbalancedChen.P3BActualSmoothRoughCutoff

/-!
# Auxiliary Siegel–Walfisz for the actual normalized medium role

Use the half-open interval owned by the chosen occurrence, with the real
Möbius cutoff when that role is selected. The other atom fields are
supplied by the complementary and modulus factors.
-/

namespace ImbalancedChen.P3BActualMediumAuxiliarySW

noncomputable section
open Part3 P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P3BActualSmoothRoughCutoff P3BActualMediumRoleProfile

/-- Put the selected occurrence and its Mellin mode into a medium atom. -/
def attachRole (d : MediumAtom) (K k : ℕ) (j : Fin 2 → ℕ) (y t : ℝ) (r : Role) :
    MediumAtom :=
  let U : ℝ := ((2 ^ k : ℕ) : ℝ)
  let H : ℝ := ((2 ^ (k + 1) : ℕ) : ℝ)
  { d with
    U := U
    intervalLo := U
    intervalHi := if r = .mobius then min H y else H
    alpha := fun n => roleCoefficient (chartRoughness K j) U r n *
      (n : ℂ) ^ (Complex.I * (t : ℂ)) }

theorem attachRole_alphaCarrier (d : MediumAtom) (K k : ℕ) (j : Fin 2 → ℕ)
    (y t : ℝ) (r : Role) :
    (attachRole d K k j y t r).alphaCarrier = roleCarrier k y r := by
  classical
  have hH : 2 * ((2 ^ k : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
    simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  ext n
  rw [mem_roleCarrier]
  unfold MediumAtom.alphaCarrier
  simp only [attachRole, hH, Nat.ceil_natCast, Nat.floor_natCast, Finset.mem_filter,
    Finset.mem_Icc, Owns]
  by_cases hr : r = .mobius
  · simp only [hr, if_pos, le_min_iff, true_implies]
    constructor
    · rintro ⟨⟨_, hhi⟩, hlo, _, hy⟩
      exact ⟨⟨by exact_mod_cast hlo, hhi⟩, hy⟩
    · rintro ⟨⟨hlo, hhi⟩, hy⟩
      exact ⟨⟨hlo.le, hhi⟩, by exact_mod_cast hlo, by exact_mod_cast hhi, hy⟩
  · simp only [hr, if_false, false_implies, and_true]
    constructor
    · rintro ⟨⟨_, hhi⟩, hlo, _⟩
      exact ⟨by exact_mod_cast hlo, hhi⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨⟨hlo.le, hhi⟩, by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- The scalar recovers the original signed role on its exact carrier. -/
theorem attachRole_alpha_mul_scalar (d : MediumAtom) (K k n : ℕ) (j : Fin 2 → ℕ)
    (y t : ℝ) (r : Role) (hU : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ))
    (hn : n ∈ (attachRole d K k j y t r).alphaCarrier) :
    (roleScalar ((2 ^ k : ℕ) : ℝ) r : ℂ) * (attachRole d K k j y t r).alpha n =
      blockValue (chartRoughness K j) y r (.dyadic k) n *
        (n : ℂ) ^ (Complex.I * (t : ℂ)) := by
  rw [attachRole_alphaCarrier] at hn
  rw [blockValue_eq_roleCarrier_mul_coefficient _ _ _ _ _ hU, if_pos hn]
  simp only [attachRole, mul_assoc]

/-- A genuine auxiliary SW estimate on the selected rough role, uniform
in the original auxiliary coprimality condition and all Mellin modes in
the stated logarithmic range. -/
theorem uniformAuxiliarySW_of_attached_roles {ι : Type*}
    (F : ι → MediumAtom) (K : ℕ) (k : ι → ℕ) (j : ι → Fin 2 → ℕ)
    (y t : ι → ℝ) (r : ι → Role) (P X : ℝ) (hP : 0 ≤ P)
    (hU : ∀ i, 1 < ((2 ^ k i : ℕ) : ℝ))
    (hV : ∀ i, 1 ≤ (F i).V)
    (hscale : ∀ i, X ≤ (attachRole (F i) K (k i) (j i) (y i) (t i) (r i)).scale →
      (attachRole (F i) K (k i) (j i) (y i) (t i) (r i)).scale ≤
        (2 : ℝ) ^ (6 * K + 2) * chartXplus (j i))
    (hfreq : ∀ i, X ≤ (attachRole (F i) K (k i) (j i) (y i) (t i) (r i)).scale →
      |t i| ≤ Real.log (attachRole (F i) K (k i) (j i) (y i) (t i) (r i)).scale ^ P) :
    UniformAuxiliarySW (fun i => attachRole (F i) K (k i) (j i) (y i) (t i) (r i)) 1 := by
  let G (i : ι) := attachRole (F i) K (k i) (j i) (y i) (t i) (r i)
  let f (i : ι) (x : ℝ) : ℂ := (roleProfile (G i).U (r i) x : ℂ)
  let X' := max X (Real.exp 1)
  have hX (i : ι) (hi : X' ≤ (G i).scale) : X ≤ (G i).scale :=
    (le_max_left _ _).trans hi
  change UniformAuxiliarySW G 1
  apply uniformAuxiliarySW_of_chart_mellin_totalVariation G K
    (fun i => chartXplus (j i)) t (fun i => decide (r i = .mobius)) f P 1 X' zero_le_one
  · exact fun i _ => hU i
  · exact fun i _ => hV i
  · exact fun i hi => hscale i (hX i hi)
  · intro i _ n hn
    have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hlow : (G i).U ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn'.1)
    have hhigh : (n : ℝ) ≤ 2 * (G i).U :=
      (show (n : ℝ) ≤ (Nat.floor (2 * (G i).U) : ℝ) by exact_mod_cast hn'.2).trans
        (Nat.floor_le (by have h := hU i; change 1 < (G i).U at h; linarith))
    have hrange : roleProfile (G i).U (r i) (n : ℝ) ∈ Set.Icc 0 1 :=
      roleProfile_mem_Icc (hU i) ⟨hlow, hhigh⟩ (r i)
    change ‖(roleProfile (G i).U (r i) (n : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrange.1]
    exact hrange.2
  · intro i _ n _
    by_cases hr : r i = .mobius <;>
      simp [G, attachRole, f, roleCoefficient, chartRoughness, hr, mul_right_comm]
  · intro i hi
    have hs : Real.exp 1 ≤ (G i).scale := (le_max_right _ _).trans hi
    have hlog : 1 ≤ Real.log (G i).scale := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hs
    have hvar := roleProfile_variation_le (hU i : 1 < (G i).U) (r i)
    exact hvar.trans (ENNReal.ofReal_le_ofReal
      (by simpa only [one_mul] using Real.one_le_rpow hlog hP))
  · exact fun i hi => hfreq i (hX i hi)

end
end ImbalancedChen.P3BActualMediumAuxiliarySW
