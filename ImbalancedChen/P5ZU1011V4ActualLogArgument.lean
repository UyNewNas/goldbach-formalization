import ImbalancedChen.P5ZU1011V4SubcarrierUnitBudget
import ImbalancedChen.FinitePrimeGeometryCore

/-! F086 V4: bind the strict Buchstab interval to the original decreasing
prime coordinates. No numerical or distribution estimate is added. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical
open ImbalancedChen.P5U10OriginalMean
noncomputable section

theorem joint_actual_log_argument {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : Label} (ht : t ∈ jointSelector N E) :
    let v := actualPrimeTupleLog N (![t.2.2,t.2.1,t.1.2,t.1.1] : Fin 4 → ℕ)
    (77 / 38 : ℝ) < (1 - (v 0 + v 1 + v 2 + v 3)) / v 2 ∧
      (1 - (v 0 + v 1 + v 2 + v 3)) / v 2 < 5000 / 417 := by
  let p : Fin 4 → ℕ := ![t.2.2,t.2.1,t.1.2,t.1.1]
  let v := actualPrimeTupleLog N p
  change (77 / 38 : ℝ) < (1 - (v 0 + v 1 + v 2 + v 3)) / v 2 ∧
      (1 - (v 0 + v 1 + v 2 + v 3)) / v 2 < 5000 / 417
  obtain ⟨h1,h2,h3,h4,h12,h23,h34⟩ := joint_carrier_order ht
  obtain ⟨ha,hh,hd,_⟩ := joint_band_and_mask ht
  have hp : ∀ i, 0 < p i := by
    intro i
    fin_cases i
    · simpa [p] using (mem_chenAdditivePrimeCarrier.mp h4).2.1.pos
    · simpa [p] using (mem_chenAdditivePrimeCarrier.mp h3).2.1.pos
    · simpa [p] using (mem_chenAdditivePrimeCarrier.mp h2).2.1.pos
    · simpa [p] using (mem_chenAdditivePrimeCarrier.mp h1).2.1.pos
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hp0 : (N : ℝ) ^ v 0 = (t.2.2 : ℝ) := by
    simpa [v,p] using actualPrimeTupleLog_rpow hN p hp 0
  have hp1 : (N : ℝ) ^ v 1 = (t.2.1 : ℝ) := by
    simpa [v,p] using actualPrimeTupleLog_rpow hN p hp 1
  have hp2 : (N : ℝ) ^ v 2 = (t.1.2 : ℝ) := by
    simpa [v,p] using actualPrimeTupleLog_rpow hN p hp 2
  have hp3 : (N : ℝ) ^ v 3 = (t.1.1 : ℝ) := by
    simpa [v,p] using actualPrimeTupleLog_rpow hN p hp 3
  have hv3 : (417 / 5000 : ℝ) ≤ v 3 := by
    apply (Real.rpow_le_rpow_left_iff hn).mp
    rw [hp3]
    exact ha
  have hv32 : v 3 ≤ v 2 := by
    apply (Real.rpow_le_rpow_left_iff hn).mp
    rw [hp3,hp2]
    exact_mod_cast h12.le
  have hv21 : v 2 ≤ v 1 := by
    apply (Real.rpow_le_rpow_left_iff hn).mp
    rw [hp2,hp1]
    exact_mod_cast h23.le
  have hv10 : v 1 ≤ v 0 := by
    apply (Real.rpow_le_rpow_left_iff hn).mp
    rw [hp1,hp0]
    exact_mod_cast h34.le
  have hv1 : v 1 < (19 / 125 : ℝ) := by
    apply (Real.rpow_lt_rpow_left_iff hn).mp
    rw [hp1]
    exact hh
  have hv0 : v 0 < (59 / 250 : ℝ) := by
    apply (Real.rpow_lt_rpow_left_iff hn).mp
    rw [hp0]
    exact hd
  exact switched_argument_of_ordered_exponents hv3 hv32 hv21 hv1 hv0 (by linarith)

end
end ImbalancedChen.P5U1011JointOverlap

