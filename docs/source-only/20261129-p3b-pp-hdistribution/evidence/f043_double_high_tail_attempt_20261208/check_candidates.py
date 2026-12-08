"""Exact rational checks for the bounded B13 route assessment.

This checks a proposed algebraic implication and exponent arithmetic only.
It is not a Lean certificate, actual-rho support witness, discrepancy lower
bound, or new certified finite coverage for F043. No compiler is invoked.
"""
from fractions import Fraction as F
import json
from pathlib import Path


def q(value):
    return str(value.numerator) + "/" + str(value.denominator)


def full_left(t, j):
    return sum(t[:j], F(0)) + 2 * t[j]


def selected_left(t, selected, j):
    return sum((t[i] for i in selected), F(0)) + sum(
        (t[i] for i in range(j) if i not in selected), F(0)
    ) + 2 * t[j]


alpha = F(191, 384)
physical_cap = F(3, 5)
cofactor_cap = physical_cap - alpha
assert cofactor_cap == F(197, 1920)
theta = F(7, 32)
ell = F(591, 1000)
zeta = F(1, 10000)
t = [F(n, 1000) for n in [196, 194, 100, 50, 10]]
assert all(t[j] > t[j + 1] > 0 for j in range(len(t) - 1))
assert t[0] < F(19, 96)
original = [full_left(t, j) for j in range(len(t))]
assert all(v < ell for v in original)
chosen = {0}
b_chosen = sum((t[i] for i in chosen), F(0))
chosen_tests = [selected_left(t, chosen, j) for j in range(len(t)) if j not in chosen]
assert all(v < ell for v in chosen_tests)
theta_cov = ell + 2 * zeta  # q0 = alpha0 = 1 in this exponent example.
v0 = 2 * theta_cov - 1
u1 = (2 - (2 + 2 * theta) * theta_cov) / (3 - 4 * theta)
u2 = (2 - 2 * theta_cov - theta) / 3
u0 = min(u1, u2)
assert v0 < b_chosen < u0
assert v0 == F(114, 625) and u0 == F(11977, 60000)

deleted = {4}
b_deleted = sum((t[i] for i in deleted), F(0))
level = ell - b_deleted
survivors = [j for j in range(len(t)) if j not in deleted]
remaining = [sum((t[i] for i in range(j) if i not in deleted), F(0)) + 2 * t[j]
             for j in survivors]
failures = [j + 1 for j, v in zip(survivors, remaining) if not v <= level]
assert failures == [2, 3, 4]
for j, value in zip(survivors, remaining):
    slack = ell - full_left(t, j)
    future_deleted = sum((t[i] for i in deleted if i > j), F(0))
    assert value - level == future_deleted - slack
    assert (value <= level) == (future_deleted <= slack)

physical_exponent = sum(t, F(0))
conductor_exponent = physical_exponent - b_deleted
assert physical_exponent == F(11, 20) <= physical_cap
assert conductor_exponent == F(27, 50) > alpha
assert 0 < b_deleted < cofactor_cap

# The actual parameter upper bound is kappa <= zeta/400000,
# with zeta <= 1/1000. The following is its worst allowed endpoint.
kappa_max = F(1, 1000) / 400000
gamma_at_max = (1 - 4 * kappa_max) / (10 * (1 + kappa_max))
assert kappa_max < F(1, 4) and gamma_at_max > 0
assert physical_cap + 1 / (2 * (1 + kappa_max)) == 1 + gamma_at_max

# Exponent check for ordinary Holder moments after multiplicative LS:
# sum 1/(2 k_i)=1 implies -1 + sum 1/k_i=1, preserving f*sqrt(x).
moment_patterns = [(1, 1), (1, 2, 2), (2, 2, 2, 2), (3, 3, 3, 3, 3, 3)]
for ks in moment_patterns:
    assert sum((F(1, 2 * k) for k in ks), F(0)) == 1
    assert -1 + sum((F(1, k) for k in ks), F(0)) == 1

report = {
    "base_commit": "d0964ea5dc07684bd2ae15194871349550cdb06b",
    "validation_kind": "exact rational source checks; not Lean/kernel acceptance",
    "conductor_cutoff_exponent": q(alpha),
    "physical_cap_exponent": q(physical_cap),
    "cofactor_exponent_upper_bound": q(cofactor_cap),
    "candidate_implication_counterexample": {
        "claim_tested": "original full squares + one admissible original selected set + high remaining conductor imply residual full squares after deleting conductor cofactor slots",
        "ell": q(ell), "zeta": q(zeta), "q0": "1/1", "alpha0": "1/1",
        "slot_exponents": [q(x) for x in t],
        "strictly_decreasing": True,
        "original_full_left_sides": [q(x) for x in original],
        "original_full_squares_strict": True,
        "original_selected_slots_one_based": [1],
        "original_selected_squares_strict": True,
        "v0": q(v0), "u0": q(u0), "original_selected_mass": q(b_chosen),
        "original_selected_admissible": True,
        "deleted_slots_one_based": [5], "deleted_mass": q(b_deleted),
        "reduced_level": q(level), "residual_full_left_sides": [q(x) for x in remaining],
        "failed_original_slot_indices": failures,
        "physical_exponent": q(physical_exponent),
        "remaining_conductor_exponent": q(conductor_exponent),
        "deletion_slack_identity_checked": True,
        "actual_policy_membership_asserted": False,
        "actual_character_or_discrepancy_nonzero_asserted": False,
    },
    "cofactor_as_selected_group": {
        "necessary_condition": "q0 * (ell + 191/384 - ell_beta) + 4*zeta < 1",
        "eventually_excluded_when": "ell >= 193/384 + ell_beta; x <= T*N with fixed T and zeta > 0",
        "threshold_without_attachment": q(1 - alpha),
        "extra_hypothesis_x_le_N_used": False,
    },
    "positive_majorant_barrier": {
        "actual_prefix": "U=ceil(2*d.U), V=ceil(2*d.V), U*V >= 4*d.scale",
        "actual_moving_scale": "N <= d.scale^(1+kappa)",
        "exponent": "3/5 + 1/(2*(1+kappa)) = 1 + (1-4*kappa)/(10*(1+kappa))",
        "kappa_max": q(kappa_max),
        "gamma_at_kappa_max": q(gamma_at_max),
        "gamma_positive": True,
        "ordinary_holder_patterns_checked": [list(v) for v in moment_patterns],
        "scope": "the chosen full-pool positive LS majorant, not the actual signed tail",
    },
    "new_lean_declarations": 0,
    "new_kernel_acceptances": 0,
    "new_certified_finite_coverage": 0,
    "new_frozen_formulas_closed": 0,
    "new_S1_roots_closed": 0,
    "root_closed": False,
    "verdict": "All exact checks passed; the three proposed routes do not supply the tail estimate.",
}
destination = Path(__file__).resolve().with_name("CANDIDATE_CHECKS.json")
destination.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
print(json.dumps(report, indent=2, ensure_ascii=False))
