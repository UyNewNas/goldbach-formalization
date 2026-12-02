"""Exact S1 scheduling audit, not a proof of any physical endpoint.

Inputs are frozen literal saved endpoints from P5OriginalCoefficientArithmetic
at C head b6a454b7e12d9b3bb4834a3e9c4abec455c1cb0f, blob
6836653337106815e5a2fe2bde6691d7689a136e. No R_base back-calculation occurs.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse
import hashlib
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--record0572", type=Path,
                    default=Path(__file__).resolve().parent.parent /
                    "20261202-f089-original-m1600/f089-source/record-0572.json")
record_path = parser.parse_args().record0572
record = json.loads(record_path.read_bytes())["selected_result"]

saved = {
    "L1": F(16277054284462455830437051, 1208925819614629174706176),
    "L2": F(8586547972866441938526945, 1208925819614629174706176),
    "L5": F(1435297520488717065538013, 604462909807314587353088),
    "L6": F(3650774173156900914101685, 1208925819614629174706176),
    "U3": F(24556212011015763559960381, 1208925819614629174706176),
    "U4": F(16995904880905900972965867, 1208925819614629174706176),
    "U7": F(1672464594622060236183097, 1208925819614629174706176),
    "U8": F(4904703865205402441361491, 1208925819614629174706176),
    "U9": F(3937512077512215599969887, 1208925819614629174706176),
    "U1011": F(408427750921032759710349, 604462909807314587353088),
}
weights = dict(L1=3, L2=1, L5=1, L6=1, U3=-1, U4=-1,
               U7=-2, U8=-1, U9=-1, U1011=-1)
aux = {
    "Bord": -F(141178561378510030798830300751831, 2596148429267413814265248164610048),
    "Hrem": F(43198430030913582340978331223541, 2596148429267413814265248164610048),
    "Rest": F(5900940623085383187303, 1208925819614629174706176),
    "P": F(106520738437439293219, 604462909807314587353088),
    "T312": F(1332969598935451086936362257, 1298074214633706907132624082305024),
    "T430": F(282218209595396890358020075, 1298074214633706907132624082305024),
    "Bbase": F(2504748318091942808229694219379799307550987,
               5485905019957289209587556738836463616000000000),
}
six = {f"I{r}_{s}": F(record[f"I{r}_{s}"]) for r in (3, 4, 5) for s in ("a", "h")}
root = sum(weights[k] * value for k, value in saved.items()) / 4
assert root == F(9382962514662675908971291, 4835703278458516698824704)
base = root + (aux["Bord"] - aux["Hrem"]) / 4 - 2 * aux["Bbase"]
c = F(973, 500)
k = F(3380883, 500000)
z = F(1, 7)
log_upper_candidate = 2 * sum(z ** (2*j+1) / (2*j+1) for j in range(4)) + 2*z**9/(9*(1-z*z))

def scalar(value):
    return {"exact": str(value), "display_only": float(value)}

variants = []
for floor in (F(1, 10), F(19, 200), F(3, 32)):
    for restoration in (False, True):
        endpoint = base + (floor + (aux["Rest"] if restoration else 0)) / 4
        variants.append({
            "I3h_floor": str(floor),
            "use_existing_restoration": restoration,
            "saved_endpoint_candidate_after_two_reserves": scalar(endpoint),
            "slack_above_c1": scalar(endpoint-c),
            "maximum_signed_root_charge_for_c1": scalar(4*(endpoint-c)),
            "exact_scalar_comparison_passes": c < endpoint,
            "actual_math_status": "CONDITIONAL_FEASIBILITY_ONLY",
        })

direct_at_K0 = root + aux["P"] + (
    aux["Bord"] - aux["Hrem"] +
    sum((3 if s == "a" else 1)*six[f"I{r}_{s}"] for r in (3, 4, 5) for s in ("a", "h")) +
    aux["Rest"]
) / 4
assert direct_at_K0 == F(10169845841606139705128569148493405,
                        5192296858534827628530496329220096)
record_0572_bridge_residual = direct_at_K0 - aux["Rest"]/4 - F(
    record["independent_ordinary_and_H_assembly_lower"])
assert record_0572_bridge_residual == F(1, 2417851639229258349412352)

out = {
    "status": "EXACT_RATIONAL_SCHEDULING_AUDIT_NOT_LEAN_CERTIFICATE",
    "phase": "S1",
    "source": {
        "repository": "UyNewNas/goldbach-formalization",
        "commit": "b6a454b7e12d9b3bb4834a3e9c4abec455c1cb0f",
        "arithmetic_blob": "6836653337106815e5a2fe2bde6691d7689a136e",
        "frozen_paper_commit": "b09e5791235ea2249ebc100db9d728251b276efa",
        "numerical_appendix_blob": "428e5fb4cd92b01b72119d795b8eeb01c67e3ccd",
        "record_0572_sha256": hashlib.sha256(record_path.read_bytes()).hexdigest(),
    },
    "root_weights_before_quarter": weights,
    "root_saved_values": {k: scalar(v) for k, v in saved.items()},
    "auxiliary_values": {k: scalar(v) for k, v in aux.items()},
    "six_saved_values": {k: scalar(v) for k, v in six.items()},
    "savedRoot": scalar(root),
    "directAtK0": scalar(direct_at_K0),
    "directAtK0_minus_restore_quarter_minus_record_0572": scalar(record_0572_bridge_residual),
    "signed_base_after_two_original_reserves": scalar(base),
    "candidate_c1": scalar(c),
    "candidate_K1": scalar(k),
    "K_star": scalar(F(6761767, 1000000)),
    "action_constant_comparison": k < F(6761767, 1000000),
    "L4_rational_candidate": scalar(log_upper_candidate),
    "terminal_rational_margin_if_log_bound_supplied": scalar(c-k*log_upper_candidate),
    "I3h_threshold_without_restore": scalar(4*(c-base)),
    "I3h_threshold_with_restore": scalar(4*(c-base)-aux["Rest"]),
    "variants": variants,
    "required_actual_suppliers": [
        "All eleven actual root counts with exact signed directions; savedL6 is NOT an actual integral proof.",
        "Same original historical I3_h bound, with inherited parent cap and common parameters.",
        "Nonnegativity and valid omission of the other five actual gains, with same policy and limit order.",
        "If used, existing certified sourceBank restoration at the same rho, not another existential rho.",
        "Actual ordinary starts and full removed H248 correction, with their exact baseline identity.",
        "Two independent finite-approximation/compilation reserves and actual physical analytic estimates.",
        "A/B actual hUpper(K1), signed PP and original marked-family licenses.",
    ],
    "frozen_F089_closed": False,
    "S1_hLower_closed": False,
    "new_Lean_numeric_cells": 0,
}
Path(__file__).with_name("s1_budget_audit.json").write_text(json.dumps(out, indent=2)+"\n")
print(json.dumps({
    "status": out["status"],
    "signed_base": scalar(base),
    "I3h_threshold_with_restore": out["I3h_threshold_with_restore"],
    "terminal_rational_margin": out["terminal_rational_margin_if_log_bound_supplied"],
    "variant_count": len(variants),
}, indent=2))
