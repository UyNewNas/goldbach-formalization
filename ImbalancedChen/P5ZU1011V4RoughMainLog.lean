import ImbalancedChen.P5ZU1011V4RoughErrorMass
import ImbalancedChen.P5ZU1011V4ActualLogArgument

/-! F086 V4: exact normalization of the actual rough-count main term.
SOURCE_ONLY until compiled. No prime-complement distribution is asserted. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical LiLiuPrereqBuchstab
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

def roughLogKernel (v : Fin 4 → ℝ) : ℝ :=
  buchstab ((1 - (v 0 + v 1 + v 2 + v 3)) / v 2) / v 2

theorem roughRowMain_eq_logKernel {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : Label} (ht : t ∈ jointSelector N E) :
    roughRowMain N t =
      ((N : ℝ) / Real.log N) *
        (roughLogKernel (actualPrimeTupleLog N (jointBoxSlots t)) /
          (multiplier t : ℝ)) := by
  obtain ⟨h1,h2,h3,h4,_,_,_⟩ := joint_carrier_order ht
  have hp1 : (0 : ℝ) < t.1.1 := by exact_mod_cast (mem_chenAdditivePrimeCarrier.mp h1).2.1.pos
  have hp2 : (1 : ℝ) < t.1.2 := by exact_mod_cast (mem_chenAdditivePrimeCarrier.mp h2).2.1.one_lt
  have hp3 : (0 : ℝ) < t.2.1 := by exact_mod_cast (mem_chenAdditivePrimeCarrier.mp h3).2.1.pos
  have hp4 : (0 : ℝ) < t.2.2 := by exact_mod_cast (mem_chenAdditivePrimeCarrier.mp h4).2.1.pos
  have hp2pos : (0 : ℝ) < t.1.2 := by linarith
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hB : (0 : ℝ) < multiplier t := by exact_mod_cast joint_multiplier_pos ht
  have hL := Real.log_pos hn
  have hY := Real.log_pos hp2
  have hlogB : Real.log (multiplier t : ℝ) =
      Real.log (t.1.1 : ℝ) + Real.log (t.1.2 : ℝ) +
        Real.log (t.2.1 : ℝ) + Real.log (t.2.2 : ℝ) := by
    simp only [multiplier,Nat.cast_mul]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hp1.ne' hp2pos.ne') hp3.ne') hp4.ne',
      Real.log_mul (mul_ne_zero hp1.ne' hp2pos.ne') hp3.ne',
      Real.log_mul hp1.ne' hp2pos.ne']
  have harg :
      (1 - (actualPrimeTupleLog N (jointBoxSlots t) 0 +
        actualPrimeTupleLog N (jointBoxSlots t) 1 +
        actualPrimeTupleLog N (jointBoxSlots t) 2 +
        actualPrimeTupleLog N (jointBoxSlots t) 3)) /
        actualPrimeTupleLog N (jointBoxSlots t) 2 =
      Real.log ((N : ℝ)/(multiplier t : ℝ)) / Real.log (t.1.2 : ℝ) := by
    rw [Real.log_div hn0.ne' hB.ne',hlogB]
    simp [actualPrimeTupleLog,jointBoxSlots]
    field_simp [hL.ne',hY.ne']
    <;> ring
  unfold roughRowMain roughLogKernel
  rw [harg]
  simp [actualPrimeTupleLog,jointBoxSlots]
  field_simp [hL.ne',hY.ne',hB.ne']
  <;> ring

theorem roughLogKernel_nonneg_on_joint {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : Label} (ht : t ∈ jointSelector N E) :
    0 ≤ roughLogKernel (actualPrimeTupleLog N (jointBoxSlots t)) := by
  have h := joint_actual_log_argument hN ht
  have harg : (1 : ℝ) ≤
      (1 - (actualPrimeTupleLog N (jointBoxSlots t) 0 +
        actualPrimeTupleLog N (jointBoxSlots t) 1 +
        actualPrimeTupleLog N (jointBoxSlots t) 2 +
        actualPrimeTupleLog N (jointBoxSlots t) 3)) /
        actualPrimeTupleLog N (jointBoxSlots t) 2 := by
    change (77/38 : ℝ) < _ ∧ _ < 5000/417 at h
    have hh := h.1
    change (77/38 : ℝ) < (1 - (actualPrimeTupleLog N (jointBoxSlots t) 0 +
        actualPrimeTupleLog N (jointBoxSlots t) 1 +
        actualPrimeTupleLog N (jointBoxSlots t) 2 +
        actualPrimeTupleLog N (jointBoxSlots t) 3)) /
        actualPrimeTupleLog N (jointBoxSlots t) 2 at hh
    linarith
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hp : (1 : ℝ) < t.1.2 := by
    exact_mod_cast (mem_chenAdditivePrimeCarrier.mp (joint_carrier_order ht).2.1).2.1.one_lt
  have hz : 0 < actualPrimeTupleLog N (jointBoxSlots t) 2 := by
    simpa [actualPrimeTupleLog,jointBoxSlots] using div_pos (Real.log_pos hp) (Real.log_pos hn)
  exact div_nonneg (buchstab_nonneg harg) hz.le

theorem roughMain_sum_eq_logKernel {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {S : Finset Label} (hS : S ⊆ jointSelector N E) :
    (∑ t ∈ S, roughRowMain N t) =
      ((N : ℝ)/Real.log N) * ∑ t ∈ S,
        roughLogKernel (actualPrimeTupleLog N (jointBoxSlots t)) /
          (multiplier t : ℝ) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t ht => roughRowMain_eq_logKernel hN (hS ht))

end
end ImbalancedChen.P5U1011JointOverlap
