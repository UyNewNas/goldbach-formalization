"""Generate necessary F031 log-width certificates from immutable input IDs."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
INPUT_SHA256 = "5f3295d5ac2e187b1a9a0a54406dc39b266db60bd8160a7b75f336a3c477c690"
VALUE_SHA256 = "15e4beeec6b6e6447c9d4f3c052dfb39d21757b47611adfcebb99a024b225795"
MAP_SHA256 = "4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", type=Path,
                        default=ROOT/"P2OriginalCompactQ80LogWidths0000To0031.lean",
                        help="Path to the immutable accepted pilot module")
    args = parser.parse_args()
    for name, expected in [("log_width_inputs.json", INPUT_SHA256), ("log_width_values.json", VALUE_SHA256)]:
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == expected
    inputs = json.loads((ROOT/"log_width_inputs.json").read_text())
    values = json.loads((ROOT/"log_width_values.json").read_text())
    assert inputs["input_map_sha256"] == values["input_map_sha256"] == MAP_SHA256
    rows = values["rows"]
    assert [r["id"] for r in rows] == list(range(2366))
    assert [(r["lo"], r["hi"]) for r in rows] == [(r["lo"], r["hi"]) for r in inputs["rows"]]
    output = ROOT/"width_modules"
    output.mkdir(exist_ok=True)
    pilot = args.pilot.resolve()
    assert hashlib.sha256(pilot.read_bytes()).hexdigest() == "8b643664248fbf770af7caf0ccbefcc6eb5ffe636339271304cf9f8f2f53e020"
    (output/pilot.name).write_bytes(pilot.read_bytes())
    prelude = """open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

"""
    modules = [{"module": pilot.stem, "first": 0, "last": 31, "count": 32,
                "source_sha256": hashlib.sha256(pilot.read_bytes()).hexdigest()}]
    reuse = {1679: "logY_exact", 2330: "logX_exact"}
    for start in range(32, 2366, 128):
        end = min(start+128, 2366)
        name = f"P2OriginalCompactQ80LogWidths{start:04d}To{end-1:04d}"
        src = "import ImbalancedChen.P2OriginalCompactQ80Arithmetic\nimport Mathlib.Tactic.NormNum\n"
        if any(i in reuse for i in range(start, end)):
            src += "import ImbalancedChen.P2OriginalCompactQ80FinalLeaf1932451\n"
        src += f"""\n/-!
Exact source log32 certificate for immutable F031 width IDs {start} through {end-1}.
Input-map SHA256: {MAP_SHA256}.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/\nnamespace ImbalancedChen.{name}\n\n"""
        src += prelude
        for row in rows[start:end]:
            i, lo, hi, lower, upper, a, b = (row[k] for k in
                ["id", "lo", "hi", "lower", "upper", "numerator", "denominator"])
            src += f"theorem w{i:04d}_exact : logarithmicWidth {lo} {hi} =\n    ⟨{lower},{upper}⟩ := by\n"
            if i in reuse:
                expected = (122825932800, 123188674560) if i == 1679 else (155109949440, 155835432960)
                assert (lo, hi) == expected
                src += f"  exact P2OriginalCompactQ80FinalLeaf1932451.{reuse[i]}\n\n"
            else:
                src += f"""  change logI ({hi} / {lo} : ℚ) = _
  have hp := rationalPoint {a} {b} (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show ({hi} / {lo} : ℚ) = {a}/{b} by norm_num,
    logI, hp]
  rfl

"""
        src += "\n".join(f"#print axioms w{i:04d}_exact" for i in range(start,end))
        src += f"\n\nend ImbalancedChen.{name}\n"
        path = output/(name+".lean")
        path.write_text(src)
        modules.append({"module":name,"first":start,"last":end-1,"count":end-start,
                        "source_sha256":hashlib.sha256(path.read_bytes()).hexdigest()})
    ids = [i for m in modules for i in range(m["first"],m["last"]+1)]
    assert ids == list(range(2366))
    manifest = {"input_map_sha256":MAP_SHA256,"widths":2366,"reused_final_leaf_width_ids":[1679,2330],
                "modules":modules,"new_closed_formulas":0}
    (ROOT/"log_width_modules.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print(json.dumps({"modules":len(modules),"widths":len(ids),"bytes":sum(p.stat().st_size for p in output.glob("*.lean"))}))

if __name__ == "__main__":
    main()
