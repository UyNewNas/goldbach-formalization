import json
from pathlib import Path
import sys
root = Path(__file__).resolve().parent
want = json.loads((root / "expected.json").read_text())
lines = Path(sys.argv[1]).read_text().splitlines()
rows = [json.loads(line.removeprefix("R6_DEFEQ ")) for line in lines if line.startswith("R6_DEFEQ ")]
assert len(rows) == 1, "missing or duplicate checked diagnostic"
out = rows[0]
assert out["historical_ascribed_type"] == want["type"], "kernel-ascribed historical string differs from frozen export"
assert want["type"].count(want["old_helper"]) == 1
assert out["current_type"] == want["type"].replace(want["old_helper"], want["new_helper"]), "more than the isolated reference changed"
assert out["old_helper_type"] == out["new_helper_type"], "helper type strings differ"
print(json.dumps({"status":"PASS_PROOF_REFERENCE_DEFEQ_ONLY","round3_accepted":False,"round6_accepted":False,"F086_accepted":False}))
