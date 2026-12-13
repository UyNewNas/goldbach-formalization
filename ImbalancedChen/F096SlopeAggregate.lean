import Mathlib.Tactic.NormNum

/-!
V4 F096.slope: exact aggregate arithmetic from the frozen 20261106
finite-construction-data.json / five_cost_slope_certificate.
This module certifies the two retained row-slope sums and their single
Chen-quarter normalization. It does NOT replace C5_parent.md's
1,011,131 per-cell checks of 0 <= s_B <= A_B/K0.
-/
namespace ImbalancedChen.F096SlopeAggregate

def Q : ℕ := 2^80
def retainedU10Numerator : ℕ := 1277985388931956822
def retainedU11Numerator : ℕ := 7976183963523684871
def retainedU1011 : ℚ :=
  5783855845284776058125 / 302231454903657293676544

def slopeTotal : ℚ :=
  (10000 * (retainedU10Numerator + retainedU11Numerator) : ℚ) /
    (4 * Q)

theorem retainedU10_pos : 0 < retainedU10Numerator := by norm_num [retainedU10Numerator]
theorem retainedU11_pos : 0 < retainedU11Numerator := by norm_num [retainedU11Numerator]

theorem slopeTotal_eq_frozen_endpoint :
    slopeTotal = retainedU1011 := by
  norm_num [slopeTotal, retainedU1011, Q,
    retainedU10Numerator, retainedU11Numerator]

theorem slopeTotal_pos : 0 < slopeTotal := by
  rw [slopeTotal_eq_frozen_endpoint]
  norm_num [retainedU1011]

theorem chen_quarter_slope_identity :
    slopeTotal =
      (10000 * (1277985388931956822 + 7976183963523684871) :
        ℚ) / (4 * 2^80) := by
  rfl

end ImbalancedChen.F096SlopeAggregate
