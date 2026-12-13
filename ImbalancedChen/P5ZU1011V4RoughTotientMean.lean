import ImbalancedChen.P5ZU1011V4RoughMainLog
import ImbalancedChen.P5ZU1011V4RoughErrorPayment

/-! F086 V4: the actual unsifted mass is dominated by the totient
harmonic test on the SAME labelled subcarrier. No PP distribution claim.
SOURCE_ONLY until compiled and kernel replayed. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical Filter Topology
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

def roughTotientMean (N : ℕ) (S : Finset Label) : ℝ :=
  ∑ t ∈ S, roughLogKernel (actualPrimeTupleLog N (jointBoxSlots t)) /
    (Nat.totient (multiplier t) : ℝ)

theorem roughMain_sum_le_totientMean {N : ℕ} (hN : 1<N)
    {E : ℕ × ℕ → Prop} {S : Finset Label} (hS : S ⊆ jointSelector N E) :
    (∑ t ∈ S, roughRowMain N t) ≤
      ((N : ℝ)/Real.log N) * roughTotientMean N S := by
  rw [roughMain_sum_eq_logKernel hN hS]
  have hn : (1 : ℝ)<N := by exact_mod_cast hN
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg N) (Real.log_pos hn).le)
  unfold roughTotientMean
  apply Finset.sum_le_sum
  intro t ht
  have hj := hS ht
  have hb := joint_multiplier_pos hj
  have hp : (0 : ℝ) < Nat.totient (multiplier t) := by
    exact_mod_cast (Nat.totient_pos.mpr hb)
  have hle : (Nat.totient (multiplier t) : ℝ) ≤ multiplier t := by
    exact_mod_cast Nat.totient_le (multiplier t)
  exact div_le_div_of_nonneg_left (roughLogKernel_nonneg_on_joint hN hj) hp hle

theorem eventually_unsifted_mass_le_totientMean (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ S : Finset Label,
      S ⊆ jointSelector N E →
      ((unsiftedNonunitLabels N S).card : ℝ) ≤
        ((N : ℝ)/Real.log N) * (roughTotientMean N S + ε) := by
  filter_upwards [eventually_unsifted_nonunit_buchstab_paid ε hε,
    eventually_gt_atTop (1:ℕ)] with N hu hN E S hS
  calc
    _ ≤ (∑ t ∈ S, roughRowMain N t) + ε*((N:ℝ)/Real.log N) := hu E S hS
    _ ≤ ((N:ℝ)/Real.log N)*roughTotientMean N S + ε*((N:ℝ)/Real.log N) :=
      add_le_add_right (roughMain_sum_le_totientMean hN hS) _
    _ = _ := by ring

end
end ImbalancedChen.P5U1011JointOverlap
