"""Verify this diagnostic against the 39 exact historical compiler exports."""
import json
from pathlib import Path
import os
import sys

path = Path(__file__).resolve().parent
expected = json.loads((path / "expected.json").read_text())
assert len(expected) == 39
seen = {}
failures = []
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.startswith("R3_RELOCATION "):
        continue
    row = json.loads(line.removeprefix("R3_RELOCATION "))
    name = row.pop("name")
    owner = row.pop("owner")
    if name in seen:
        failures.append([name, "duplicate"])
    want = expected.get(name)
    if want is None:
        failures.append([name, "unexpected"])
    else:
        for key in ("kind", "type", "axioms"):
            if row.get(key) != want[key]:
                failures.append([name, key + " differs"])
    if owner != "ImbalancedChen.FinitePrimeGeometryCore":
        failures.append([name, "owner differs", owner])
    seen[name] = owner
failures.extend([name, "absent"] for name in sorted(set(expected) - set(seen)))
result = {"status": "FAILED" if failures else "PASS_RELOCATION_ONLY",
          "observed_owners": seen, "failures": failures, "round3_accepted": False,
          "round6_accepted": False}
summary = json.dumps(result, indent=2)
Path(os.environ["RUNNER_TEMP"], "lean-verification-logs", "r3-relocation-result.json").write_text(summary + "\n")
print(summary)
sys.exit(bool(failures))
