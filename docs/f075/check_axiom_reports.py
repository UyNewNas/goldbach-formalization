#!/usr/bin/env python3
"""Fail closed if any explicit Lean axiom query is missing or has an extra axiom.
This audits the output of a real successful Lean process; it is NOT kernel replay.
"""
import pathlib
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    root, log = (pathlib.Path(p) for p in sys.argv[1:])
    expected = re.findall(r"^#print axioms\s+([\w.]+)\s*$",
                          root.read_text(), re.MULTILINE)
    text = log.read_text()
    reports = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
        r"does not depend on any axioms)", text, re.MULTILINE)
    if not expected:
        raise ValueError("no expected axiom queries")
    if len(reports) != len(expected):
        raise ValueError(f"missing or extra reports: {len(reports)} != {len(expected)}")
    for (actual, payload), wanted in zip(reports, expected):
        if not (actual == wanted or actual.endswith("." + wanted)):
            raise ValueError(f"unexpected report: {actual} != {wanted}")
        axioms = {x.strip() for x in payload.split(",") if x.strip()}
        if axioms - ALLOWED:
            raise ValueError(f"{actual}: disallowed axioms: {sorted(axioms - ALLOWED)}")
    print(f"AXIOM_AUDIT_PASS: {len(reports)} explicit queries; "
          "kernel replay remains independently required")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as exc:
        print("AXIOM_AUDIT_FAIL:", exc, file=sys.stderr)
        sys.exit(1)
