import ImbalancedChen.P5HBRightClosedDyadicRoles
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The normalized role on a medium Heath–Brown occurrence

The dyadic owner remains open on the left and closed on the right. The
Möbius role restricts that interval by its original real cutoff.
-/

namespace ImbalancedChen.P3BActualMediumRoleProfile

noncomputable section

open Classical
open ImbalancedChen.Part3
open P5Z.ActualRoughHeathBrownWords
open P5Z.HBRightClosedDyadicRoles

/-- The actual integer interval of the selected dyadic role. -/
def roleCarrier (k : ℕ) (y : ℝ) (r : Role) : Finset ℕ :=
  (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter
    (fun n => r = .mobius → (n : ℝ) ≤ y)

theorem mem_roleCarrier {k n : ℕ} {y : ℝ} {r : Role} :
    n ∈ roleCarrier k y r ↔
      Owns (.dyadic k) n ∧ (r = .mobius → (n : ℝ) ≤ y) := by
  simp only [roleCarrier, Finset.mem_filter, Finset.mem_Ioc, Owns]

/-- Only the logarithm role contributes a scalar. -/
def roleScalar (U : ℝ) : Role → ℝ
  | .logarithm => Real.log (2 * U)
  | _ => 1

/-- The real part of the smooth role weight before its Mellin phase. -/
def roleProfile (U : ℝ) : Role → ℝ → ℝ
  | .logarithm, x => Real.log x / Real.log (2 * U)
  | _, _ => 1

/-- The normalized profile multiplies the original rough arithmetic base. -/
def roleCoefficient (z U : ℝ) (r : Role) (n : ℕ) : ℂ :=
  (roleProfile U r (n : ℝ) : ℂ) *
    (if r = .mobius then roughMoebiusSlot z n else roughOneSlot z n)

theorem roleScalar_pos {U : ℝ} (hU : 1 < U) (r : Role) :
    0 < roleScalar U r := by
  cases r with
  | mobius => exact zero_lt_one
  | one => exact zero_lt_one
  | logarithm => exact Real.log_pos (by linarith)

theorem roleProfile_mem_Icc {U x : ℝ} (hU : 1 < U)
    (hx : x ∈ Set.Icc U (2 * U)) (r : Role) :
    roleProfile U r x ∈ Set.Icc 0 1 := by
  cases r with
  | mobius => exact ⟨zero_le_one, le_rfl⟩
  | one => exact ⟨zero_le_one, le_rfl⟩
  | logarithm =>
      have hden : 0 < Real.log (2 * U) := roleScalar_pos hU .logarithm
      have hxpos : 0 < x := zero_lt_one.trans (hU.trans_le hx.1)
      have hlog := Real.log_le_log hxpos hx.2
      refine ⟨div_nonneg (Real.log_nonneg (hU.le.trans hx.1)) hden.le, ?_⟩
      exact (div_le_iff₀ hden).mpr (by simpa only [one_mul] using hlog)

/-- Restore the literal block coefficient, including zero outside its role interval. -/
theorem blockValue_eq_roleCarrier_mul_coefficient (z y : ℝ) (r : Role) (k n : ℕ)
    (hU : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ)) :
    blockValue z y r (.dyadic k) n =
      if n ∈ roleCarrier k y r then
        (roleScalar ((2 ^ k : ℕ) : ℝ) r : ℂ) *
          roleCoefficient z ((2 ^ k : ℕ) : ℝ) r n
      else 0 := by
  by_cases hOwn : Owns (.dyadic k) n
  · cases r with
    | mobius =>
        by_cases hcut : (n : ℝ) ≤ y
        · have hmem : n ∈ roleCarrier k y .mobius :=
            mem_roleCarrier.mpr ⟨hOwn, fun _ => hcut⟩
          simp [blockValue, hOwn, hmem, actual, roughMuTrunc, hcut,
            roleScalar, roleCoefficient, roleProfile]
        · have hmem : n ∉ roleCarrier k y .mobius :=
            fun hn => hcut ((mem_roleCarrier.mp hn).2 rfl)
          simp [blockValue, hOwn, hmem, actual, roughMuTrunc, hcut]
    | one =>
        have hmem : n ∈ roleCarrier k y .one := mem_roleCarrier.mpr ⟨hOwn, by simp⟩
        simp [blockValue, hOwn, hmem, actual, roleScalar, roleCoefficient, roleProfile]
    | logarithm =>
        have hmem : n ∈ roleCarrier k y .logarithm :=
          mem_roleCarrier.mpr ⟨hOwn, by simp⟩
        let U : ℝ := ((2 ^ k : ℕ) : ℝ)
        have hden : Real.log (2 * U) ≠ 0 := (roleScalar_pos hU .logarithm).ne'
        have hrestore : Real.log (2 * U) *
            (Real.log (n : ℝ) / Real.log (2 * U)) = Real.log (n : ℝ) := by
          field_simp [hden]
        have hne : Role.logarithm ≠ Role.mobius := by decide
        rw [blockValue, if_pos hOwn, if_pos hmem]
        simp only [actual, roughLog, roleScalar, roleCoefficient, roleProfile,
          if_neg hne]
        change (Real.log (n : ℝ) : ℂ) * roughOneSlot z n =
          (Real.log (2 * U) : ℂ) *
            (((Real.log (n : ℝ) / Real.log (2 * U) : ℝ) : ℂ) * roughOneSlot z n)
        rw [← mul_assoc, ← Complex.ofReal_mul, hrestore]
  · have hmem : n ∉ roleCarrier k y r := fun hn => hOwn (mem_roleCarrier.mp hn).1
    simp [blockValue, hOwn, hmem]

theorem roleCoefficient_norm_le {z y : ℝ} {r : Role} {k n : ℕ}
    (hU : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ)) (hn : n ∈ roleCarrier k y r) :
    ‖roleCoefficient z ((2 ^ k : ℕ) : ℝ) r n‖ ≤ 1 := by
  have hb : (2 ^ k : ℕ) < n ∧ n ≤ (2 ^ (k + 1) : ℕ) :=
    (mem_roleCarrier.mp hn).1
  have hlo : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb.1.le
  have hhi : (n : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
    have h : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hb.2
    simpa only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using h
  have hprofile := roleProfile_mem_Icc hU ⟨hlo, hhi⟩ r
  have hrough : ‖(if r = .mobius then roughMoebiusSlot z n else roughOneSlot z n)‖ ≤ 1 := by
    split_ifs
    · exact roughMoebiusSlot_norm_le z n
    · exact roughOneSlot_norm_le z n
  rw [roleCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hprofile.1]
  calc
    _ ≤ 1 * 1 := mul_le_mul hprofile.2 hrough (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

/-- The normalized role profile has bounded variation on the whole dyadic interval. -/
theorem roleProfile_variation_le {U : ℝ} (hU : 1 < U) (r : Role) :
    eVariationOn (fun x => (roleProfile U r x : ℂ)) (Set.Icc U (2 * U)) ≤
      ENNReal.ofReal 1 := by
  have hUle : U ≤ 2 * U := by linarith
  have hleft := Set.left_mem_Icc.mpr hUle
  have hright := Set.right_mem_Icc.mpr hUle
  have hmono : MonotoneOn (roleProfile U r) (Set.Icc U (2 * U)) := by
    cases r with
    | mobius => exact fun _ _ _ _ _ => le_rfl
    | one => exact fun _ _ _ _ _ => le_rfl
    | logarithm =>
        intro x hx v _ hxv
        have hxpos : 0 < x := zero_lt_one.trans (hU.trans_le hx.1)
        exact div_le_div_of_nonneg_right (Real.log_le_log hxpos hxv)
          (roleScalar_pos hU .logarithm).le
  have hcast : eVariationOn (fun x => (roleProfile U r x : ℂ)) (Set.Icc U (2 * U)) =
      eVariationOn (roleProfile U r) (Set.Icc U (2 * U)) := by
    simp only [eVariationOn, Complex.isometry_ofReal.edist_eq]
  rw [hcast]
  have hvar := hmono.eVariationOn_eq hleft hright
  rw [Set.inter_self] at hvar
  rw [hvar]
  exact ENNReal.ofReal_le_ofReal
    ((sub_le_self _ (roleProfile_mem_Icc hU hleft r).1).trans
      (roleProfile_mem_Icc hU hright r).2)

end
end ImbalancedChen.P3BActualMediumRoleProfile
