#!/usr/bin/env python3
"""Externally audit the original G16 cell00 literals in the actual Lean source.

This deliberately reads only the generated literalVertices/literalRows syntax.
It never imports or executes the producer and never uses eval.  Its PASS is a
source-provenance comparison, not a Lean proof of the parsed archive binding,
a compiler/kernel result, or an integral lower bound.
"""

from __future__ import annotations

import argparse
import ast
from datetime import datetime, timedelta, timezone
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys


DEFAULT_ROOT = Path("/workspace/p1a-g16-cell00-20261203")
EXPECTED_RAW_SHA256 = "360a9ef6bbe76fe38fc8146a16e821f43ade93e9e41911bc3a2dfd8b49067ee6"
EXPECTED_IDS = list(range(8))
FULL_ENDPOINT = "1222997719565324892497827 / 2^96"
FIELDS = (
    ("simplexId", "simplex_id", "nat"),
    ("vertexIds", "vertex_ids", "nat_array"),
    ("physicalVolume", "physical_volume", "rat"),
    ("meanGap", "mean_gap", "rat"),
    ("factorMaxima", "factor_maxima", "rat_array"),
    ("gapWeightedMeans", "gap_weighted_means", "rat_array"),
    ("maxBound", "max_bound", "rat"),
    ("jensenBound", "jensen_bound", "rat"),
    ("maxFloor", "max_floor_Q96", "int"),
    ("jensenFloor", "jensen_floor_Q96", "int"),
)


class AuditError(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AuditError(message)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def mask_noncode(source: str) -> str:
    """Preserve offsets/newlines while masking Lean comments and strings."""
    out = list(source)
    i, depth = 0, 0
    mode = "code"
    while i < len(source):
        ch = source[i]
        pair = source[i:i + 2]
        if mode == "block":
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                out[i:i + 2] = "  "
                i += 2
                if depth == 0:
                    mode = "code"
                continue
        elif mode == "line":
            if ch == "\n":
                mode = "code"
        elif mode == "string":
            if ch == "\\":
                out[i] = " "
                i += 1
                if i < len(source) and source[i] != "\n":
                    out[i] = " "
                i += 1
                continue
            if ch == '"':
                out[i] = " "
                mode = "code"
                i += 1
                continue
        else:
            if pair == "/-":
                mode, depth = "block", 1
                out[i:i + 2] = "  "
                i += 2
                continue
            if pair == "--":
                mode = "line"
                out[i:i + 2] = "  "
                i += 2
                continue
            if ch == '"':
                mode = "string"
                out[i] = " "
            i += 1
            continue
        if ch != "\n":
            out[i] = " "
        i += 1
    require(mode not in ("block", "string"), "Unterminated Lean comment/string")
    return "".join(out)


def literal_array(code: str, name: str, type_text: str) -> tuple[str, int]:
    """Read this template's complete array RHS; reject computed continuations."""
    pattern = re.compile(r"^[ \t]*def[ \t]+" + re.escape(name) +
                         r"\b([^\n]*?):=[ \t]*", re.MULTILINE)
    matches = list(pattern.finditer(code))
    require(len(matches) == 1, f"Expected exactly one def {name}, found {len(matches)}")
    match = matches[0]
    annotation = re.sub(r"\s+", "", match.group(1))
    require(annotation == ":" + re.sub(r"\s+", "", type_text),
            f"Unexpected type annotation for {name}: {match.group(1).strip()}")
    start = match.end()
    while start < len(code) and code[start].isspace():
        start += 1
    require(code.startswith("#[", start), f"{name} is not a literal array")
    depth, end = 0, None
    for i in range(start + 1, len(code)):
        if code[i] == "[":
            depth += 1
        elif code[i] == "]":
            depth -= 1
            if depth == 0:
                end = i + 1
                break
    require(end is not None, f"Unclosed array in {name}")
    tail = code[end:]
    next_code = tail.lstrip()
    require(not next_code or re.match(
        r"(?:def|theorem|lemma|abbrev|namespace|end|attribute|set_option|#print)\b",
        next_code) is not None,
        f"{name} has a computed RHS continuation or unsupported following syntax")
    return code[start:end], code.count("\n", 0, match.start()) + 1


def parse_literal(expression: str, arithmetic_kind: str = "rat"):
    """Only lists, decimal integers, unary minus and exact rational division."""
    require(arithmetic_kind in ("nat", "int", "rat"), "Unknown numeric field kind")
    require(re.fullmatch(r"[\s0-9#\[\](),/\-]+", expression) is not None,
            "Nonliteral token in a Lean numeric field")
    normalized = expression.replace("#[", "[")
    require("#" not in normalized, "Unsupported # token")
    try:
        tree = ast.parse(normalized.strip(), mode="eval")
    except SyntaxError as exc:
        raise AuditError(f"Invalid numeric literal: {exc.msg}") from exc

    def visit(node):
        if isinstance(node, ast.List):
            return [visit(item) for item in node.elts]
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return Fraction(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            require(arithmetic_kind != "nat", "Unary minus is forbidden in Nat fields")
            value = visit(node.operand)
            require(isinstance(value, Fraction), "Unary minus applied to a list")
            return -value
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            require(arithmetic_kind == "rat", "Division is forbidden in Nat/Int fields")
            numerator, denominator = visit(node.left), visit(node.right)
            require(isinstance(numerator, Fraction) and isinstance(denominator, Fraction),
                    "Division applied to a list")
            require(denominator != 0, "Zero denominator in Lean literal")
            return numerator / denominator
        raise AuditError(f"Disallowed AST node: {type(node).__name__}")

    return visit(tree.body)


def parse_rows(rhs: str) -> list[dict]:
    """Each original record field must occupy one line; no record updates."""
    body = rhs[2:-1]
    rows, position = [], 0
    names = [field[0] for field in FIELDS]
    kinds = {name: kind.removesuffix("_array") for name, _, kind in FIELDS}
    while True:
        while position < len(body) and body[position].isspace():
            position += 1
        if position == len(body):
            break
        require(body[position] == "{", "Expected a literal SimplexRecord")
        end = body.find("}", position + 1)
        require(end >= 0, "Unclosed SimplexRecord")
        record_text = body[position + 1:end]
        require("{" not in record_text, "Nested record/update syntax is unsupported")
        record = {}
        for line in record_text.splitlines():
            line = line.strip()
            if not line:
                continue
            match = re.fullmatch(r"([A-Za-z][A-Za-z0-9]*)\s*:=\s*(.+?)\s*,?", line)
            require(match is not None, f"Unsupported record field syntax: {line[:120]}")
            name, value = match.groups()
            require(name in names and name not in record, f"Unexpected/duplicate field {name}")
            record[name] = parse_literal(value, kinds[name])
        require(list(record) == names, f"SimplexRecord field set/order differs: {list(record)}")
        rows.append(record)
        position = end + 1
        while position < len(body) and body[position].isspace():
            position += 1
        if position < len(body):
            require(body[position] == ",", "Missing comma between original rows")
            position += 1
    return rows


def rational(value, context: str) -> Fraction:
    require(type(value) in (int, str) or isinstance(value, Fraction),
            f"{context}: expected an exact integer/rational string")
    if isinstance(value, str):
        require(re.fullmatch(r"-?[0-9]+(?:/-?[0-9]+)?", value) is not None,
                f"{context}: expected the original integer or numerator/denominator format")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise AuditError(f"{context}: invalid exact rational") from exc


def canonical(value, kind: str, context: str):
    if kind.endswith("_array"):
        require(isinstance(value, list), f"{context}: expected an array")
        return [canonical(item, kind[:-6], f"{context}[{i}]") for i, item in enumerate(value)]
    q = rational(value, context)
    if kind in ("nat", "int"):
        require(q.denominator == 1, f"{context}: expected an integer")
        require(kind != "nat" or q >= 0, f"{context}: expected a natural number")
        return q.numerator
    return f"{q.numerator}/{q.denominator}"


def payload_hash(payload: dict) -> str:
    return sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8"))


def run_audit(root: Path, report: dict) -> None:
    source_path = root / "src/ImbalancedChen/P2OriginalSaving16Cell00Numerics.lean"
    raw_path = root / "evidence/cell00.witness.json"
    manifest_path = root / "evidence/INPUT_MANIFEST.json"
    inputs = report["inputs"] = {}
    loaded = {}
    for name, path in (("lean_source", source_path), ("raw_witness", raw_path),
                       ("input_manifest", manifest_path)):
        content = path.read_bytes()
        loaded[name] = content
        inputs[name] = {"path": str(path), "bytes": len(content), "sha256": sha256(content)}
    require(inputs["raw_witness"]["sha256"] == EXPECTED_RAW_SHA256,
            "Original witness SHA-256 does not match the frozen cell00 source")
    raw = json.loads(loaded["raw_witness"].decode("utf-8"))
    manifest = json.loads(loaded["input_manifest"].decode("utf-8"))
    require(type(raw) is dict and type(manifest) is dict, "Expected JSON objects")
    manifest_ids = manifest.get("original_row_ids")
    require(isinstance(manifest_ids, list) and all(type(x) is int for x in manifest_ids) and
            manifest_ids == EXPECTED_IDS,
            "Manifest original_row_ids is not exactly the ordered IDs 0..7")
    require(manifest.get("source_sha256") == EXPECTED_RAW_SHA256,
            "Manifest raw-source SHA-256 is inconsistent")
    require(manifest.get("source_bytes") == len(loaded["raw_witness"]),
            "Manifest raw-source byte count is inconsistent")
    require(type(manifest.get("cell_id")) is int and manifest["cell_id"] == 0 and
            type(manifest.get("vertices")) is int and manifest["vertices"] == 16,
            "Manifest cell identity/count is inconsistent")
    declared_source_hash = manifest.get("generated_source_sha256")
    require(declared_source_hash is None or declared_source_hash == inputs["lean_source"]["sha256"],
            "Manifest generated_source_sha256 is stale or mismatched")
    if "full_g16_endpoint_unchanged" in manifest:
        require(manifest["full_g16_endpoint_unchanged"] == FULL_ENDPOINT,
                "Manifest full G16 endpoint changed")
    inputs["input_manifest"]["original_row_ids"] = manifest["original_row_ids"]
    inputs["input_manifest"]["declared_generated_source_sha256"] = declared_source_hash

    require(all(type(raw.get(key)) is int and raw[key] == value for key, value in
                (("cell_id", 0), ("dimension", 8), ("physical_jacobian", 1))),
            "Original witness header differs")
    code = mask_noncode(loaded["lean_source"].decode("utf-8"))
    vertices_rhs, vertices_line = literal_array(code, "literalVertices", "Array (Array ℚ)")
    rows_rhs, rows_line = literal_array(code, "literalRows", "Array SimplexRecord")
    actual_vertices, actual_rows = parse_literal(vertices_rhs), parse_rows(rows_rhs)
    expected_vertices, expected_rows = raw["vertices"], raw["simplices"]
    require(isinstance(actual_vertices, list) and isinstance(expected_vertices, list) and
            len(actual_vertices) == len(expected_vertices) == 16, "Expected exactly 16 vertices")
    require(isinstance(expected_rows, list) and len(actual_rows) == len(expected_rows) == 8,
            "Expected exactly eight original simplex records")
    expected_payload, actual_payload = {"vertices": [], "rows": []}, {"vertices": [], "rows": []}
    errors = []
    for v, (actual, expected) in enumerate(zip(actual_vertices, expected_vertices)):
        require(isinstance(actual, list) and isinstance(expected, list) and
                len(actual) == len(expected) == 8, f"Vertex {v}: expected eight coordinates")
        av = canonical(actual, "rat_array", f"Lean vertex {v}")
        ev = canonical(expected, "rat_array", f"JSON vertex {v}")
        actual_payload["vertices"].append(av)
        expected_payload["vertices"].append(ev)
        for coordinate, (aq, eq) in enumerate(zip(av, ev)):
            if aq != eq:
                errors.append(f"Vertex {v}, coordinate {coordinate}: Lean {aq} != JSON {eq}")
    for ordinal, (actual, expected) in enumerate(zip(actual_rows, expected_rows)):
        require(type(expected) is dict, f"Original row {ordinal}: expected an object")
        ar, er = {}, {}
        for lean_name, json_name, kind in FIELDS:
            require(json_name in expected, f"Original row {ordinal}: missing {json_name}")
            ar[lean_name] = canonical(actual[lean_name], kind, f"Lean row {ordinal}.{lean_name}")
            er[lean_name] = canonical(expected[json_name], kind, f"JSON row {ordinal}.{json_name}")
            if ar[lean_name] != er[lean_name]:
                errors.append(f"Row {ordinal}, field {lean_name}: exact value/order mismatch")
        require(er["simplexId"] == ordinal, f"Original row order/ID mismatch at {ordinal}")
        require(len(er["vertexIds"]) == 9 and all(0 <= x < 16 for x in er["vertexIds"]),
                f"Original row {ordinal}: invalid vertex IDs")
        require(len(er["factorMaxima"]) == len(er["gapWeightedMeans"]) == 10,
                f"Original row {ordinal}: expected ten entries in each factor array")
        actual_payload["rows"].append(ar)
        expected_payload["rows"].append(er)
    original_floor_total = str(sum(r["jensenFloor"] for r in expected_payload["rows"]))
    literal_floor_total = str(sum(r["jensenFloor"] for r in actual_payload["rows"]))
    if "original_floor_total" in manifest:
        require(type(manifest["original_floor_total"]) is str and
                manifest["original_floor_total"] == original_floor_total,
                "Manifest original_floor_total is inconsistent with the frozen row fields")
    report["comparison"] = {
        "literal_vertices_declaration_line": vertices_line,
        "literal_rows_declaration_line": rows_line,
        "vertex_count": 16, "coordinates_per_vertex": 8, "coordinates_compared": 128,
        "row_count": 8, "original_row_ids": EXPECTED_IDS,
        "record_fields_per_row": len(FIELDS), "record_fields_compared": len(FIELDS) * 8,
        "record_field_names": [field[0] for field in FIELDS],
        "lean_literal_payload_sha256": payload_hash(actual_payload),
        "original_json_payload_sha256": payload_hash(expected_payload),
        "jensen_floor_total_from_original_json": original_floor_total,
        "jensen_floor_total_from_lean_literals": literal_floor_total,
        "errors": errors,
    }
    require(not errors, f"{len(errors)} exact field/coordinate comparisons failed")
    report["status"] = "PASS_EXTERNAL_LITERAL_SOURCE_AUDIT"


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=DEFAULT_ROOT)
    args = parser.parse_args(argv)
    root = args.root.resolve()
    output = root / "evidence/LITERAL_SOURCE_AUDIT.json"
    report = {
        "schema_version": 1,
        "generated_at_beijing": datetime.now(timezone(timedelta(hours=8))).isoformat(),
        "status": "FAIL_EXTERNAL_LITERAL_SOURCE_AUDIT",
        "audit_script_sha256": sha256(Path(__file__).read_bytes()),
        "scope": {
            "kind": "External exact-field source-provenance audit",
            "kernel_parsed_archive_binding": "OPEN_NOT_ESTABLISHED_BY_THIS_AUDIT",
            "lean_compilation_or_kernel_replay_established": False,
            "integral_lower_bound_established": False,
            "full_g16_endpoint_unchanged": FULL_ENDPOINT,
            "newly_closed_frozen_formulas": 0,
            "note": "外部原字段来源核验不等于核内 parsed archive 绑定；本报告不证明数值定理或积分端点。",
        },
    }
    try:
        run_audit(root, report)
    except (AuditError, OSError, UnicodeError, ValueError, KeyError, TypeError, RecursionError) as exc:
        report["error"] = f"{type(exc).__name__}: {exc}"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "output": str(output),
                      "error": report.get("error")}, ensure_ascii=False))
    return 0 if report["status"] == "PASS_EXTERNAL_LITERAL_SOURCE_AUDIT" else 1


if __name__ == "__main__":
    sys.exit(main())
