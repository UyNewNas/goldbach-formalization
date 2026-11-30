#!/usr/bin/env python3
"""Extract closed finite block certificates from the existing 143-block source,
preserving its exact original proposition and actual typed data block.
No new mathematical assumption; decide +kernel replaces original decide.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

DEFAULT_SOURCE = Path("/workspace/blue-member-build/ImbalancedChen/P1HistoricalFifthTypedHistoryAdmission.lean")
DEFAULT_OUTPUT = Path("/workspace/decl-audit-20261129/p1a-index-check")
RE = re.compile(
    r"theorem block(?P<idx>\d{3})_original_history_admission\s*:\s*"
    r"∀ raw ∈ Data\.P1HistoricalFifthSavedDataBlock(?P<data>\d{3})\.rows\.toList,\s*"
    r"originalHistoryAdmission raw := by\s*decide\b",
    re.MULTILINE,
)

def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    a = argparse.ArgumentParser()
    a.add_argument("--source", type=Path, default=DEFAULT_SOURCE)
    a.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    a.add_argument("--start", type=int, default=4)
    a.add_argument("--end", type=int, default=142)
    opts = a.parse_args()
    assert 1 <= opts.start <= opts.end <= 142
    text = opts.source.read_text(encoding="utf8")
    raw = list(RE.finditer(text))
    assert len(raw) == 143, f"Expected 143 original statements, got {len(raw)}"
    indices = [int(m.group("idx")) for m in raw]
    assert indices == list(range(143)), "Source theorem ordering/count mismatch"
    assert all(m.group("idx") == m.group("data") for m in raw), "Source block mismatch"
    assert all((opts.source.parent/"Data"/f"P1HistoricalFifthSavedDataBlock{i:03d}.lean").is_file()
               for i in range(143)), "An original archived data block is missing"
    out = opts.output
    out.mkdir(parents=True, exist_ok=True)
    manifest = {
        "schema": "p1a-original-history-admission-blocks-v1",
        "scope": "finite integer history admission; not Full87 policy",
        "source": str(opts.source),
        "source_sha256": sha256(opts.source),
        "source_statement_count": 143,
        "block0_not_regenerated": True,
        "proof_command": "decide +kernel",
        "generated_range": [opts.start, opts.end],
        "generated": [],
    }
    for i in range(opts.start, opts.end+1):
        n = f"{i:03d}"
        dest = out/f"P1HistoricalFifthHistoryAdmissionBlock{n}.lean"
        contents = f"""import ImbalancedChen.P1HistoricalFifthHistoryAdmissionBlock000
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock{n}

/-!
Exact original archived history admission for source block {n}.
Reuses original integer formula and data, no new assumption.
This is not an actual dynamic Full87 owner or signed gain statement.
-/
namespace ImbalancedChen.P1HistoricalFifthHistoryAdmission

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem block{n}_original_history_admission :
    ∀ raw ∈ ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock{n}.rows.toList,
      originalHistoryAdmission raw := by
  decide +kernel

end ImbalancedChen.P1HistoricalFifthHistoryAdmission
"""
        if dest.exists():
            old = dest.read_text(encoding="utf8")
            assert f"theorem block{n}_original_history_admission" in old
            assert f"Data.P1HistoricalFifthSavedDataBlock{n}.rows.toList" in old
            assert "decide +kernel" in old
            action = "existing_not_overwritten"
        else:
            dest.write_text(contents, encoding="utf8")
            action = "generated"
        manifest["generated"].append({
            "block": i,
            "file": str(dest),
            "sha256": sha256(dest),
            "action": action,
            "original_statement_sha256": hashlib.sha256(raw[i].group(0).encode("utf8")).hexdigest(),
        })
    target = out/"original_history_admission_manifest.json"
    target.write_text(json.dumps(manifest, indent=2, ensure_ascii=False)+"\n", encoding="utf8")
    print(json.dumps({"source_statement_count": len(raw),
                      "generated_file_count": len(manifest["generated"]),
                      "range": manifest["generated_range"],
                      "source_sha256": manifest["source_sha256"],
                      "manifest": str(target)}, ensure_ascii=False))
if __name__ == "__main__":
    main()

