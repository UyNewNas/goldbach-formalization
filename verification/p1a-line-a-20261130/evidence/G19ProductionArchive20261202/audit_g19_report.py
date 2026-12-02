"""Archive and audit one uploaded G19 receipt, without compiling any Lean.

All row counts and Q96 arithmetic use Python integers. Decimal timing fields
are preserved as strings in derived JSON. No source, olean, or log digest in
the uploaded receipt is treated as independently verified file content.
"""
from pathlib import Path
from collections import Counter
from decimal import Decimal
import argparse
import gzip
import hashlib
import json
import re

OUT = Path(__file__).resolve().parent
ORIGINAL_ATTACHMENT_NAME = "production-full-summary(1).json"
EXPECTED_SHA = "12f9c1606b9c75315f488c6339358c133562bfafce40fcc15d29d373e2b9f7c9"
EXPECTED_BYTES = 4916899
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SHA = re.compile(r"[0-9a-f]{64}\Z")
ROW_NAME = re.compile(r"G19ProdCell(\d+)LocalRows(\d+)To(\d+)\Z")
ENDPOINT_NAME = re.compile(r"G19ProdCell(\d+)Endpoint\Z")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def decimal_json(value):
    if isinstance(value, Decimal):
        return str(value)
    raise TypeError(type(value).__name__)


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2,
                               default=decimal_json) + "\n")


def runs(indices):
    """Integer indices to disjoint half-open intervals."""
    answer = []
    for i in indices:
        if answer and answer[-1][1] == i:
            answer[-1][1] = i + 1
        else:
            answer.append([i, i + 1])
    return answer


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", nargs="?", type=Path,
                    help="Optional raw JSON or gzip input; default is local raw JSON, then adjacent gzip.")
    args = ap.parse_args()
    original_path = OUT / "production-full-summary.json"
    gzip_path = OUT / "production-full-summary.json.gz"
    input_path = args.input or (original_path if original_path.exists() else gzip_path)
    input_bytes = input_path.read_bytes()
    raw = gzip.decompress(input_bytes) if input_path.suffix == ".gz" else input_bytes
    assert len(raw) == EXPECTED_BYTES and digest(raw) == EXPECTED_SHA
    duplicate_json_keys = []

    def object_pairs(pairs):
        value = {}
        for key, child in pairs:
            if key in value:
                duplicate_json_keys.append(key)
            value[key] = child
        return value

    report = json.loads(raw, parse_float=Decimal, object_pairs_hook=object_pairs)
    modules = report["modules"]
    cells = {c["cell"]: c for c in report["cells"]}
    issues = []
    if duplicate_json_keys:
        issues.append({"kind": "duplicate_json_keys", "keys": duplicate_json_keys})
    if len(cells) != len(report["cells"]):
        issues.append({"kind": "duplicate_cell_ids"})
    if set(cells) != set(range(13)):
        issues.append({"kind": "unexpected_cell_id_set", "actual": sorted(cells)})

    evidence = {}
    axiom_patterns = Counter()
    audit_declarations = 0
    module_issues = []
    internal_edges = []
    internal_hash_issues = []
    external = {}
    bad_digest_fields = []
    for name, record in modules.items():
        errors = []
        key = record["key"]
        if record["module"] != name:
            errors.append("module_name_mismatch")
        if key["lean"] != report["toolchain"] or key["mathlib"] != report["mathlib"]:
            errors.append("toolchain_top_level_mismatch")
        for field, value in (("key.source_sha256", key.get("source_sha256", "")),
                             ("key.lean_path_sha256", key.get("lean_path_sha256", "")),
                             ("normal_log_sha256", record.get("normal_log_sha256", ""))):
            if not isinstance(value, str) or not SHA.fullmatch(value):
                errors.append("invalid_digest:" + field)
                bad_digest_fields.append([name, field])
        if record["status"] == "PASS":
            for phase in ("normal", "kernel"):
                result = record.get(phase, {})
                if (result.get("exit"), result.get("timeout"), result.get("memory_limit")) != (0, False, False):
                    errors.append("non_success_" + phase)
            for field in ("olean_sha256", "kernel_log_sha256"):
                if not SHA.fullmatch(record.get(field, "")):
                    errors.append("invalid_digest:" + field)
                    bad_digest_fields.append([name, field])
            expected = {f"ImbalancedChen.{name}.{suffix}" for suffix in record.get("expected_audits", [])}
            actual = record.get("audits", {})
            if set(actual) != expected:
                errors.append("expected_axiom_declaration_set_mismatch")
            if len(expected) != len(record.get("expected_audits", [])):
                errors.append("duplicate_expected_audit")
            if not actual:
                errors.append("empty_axiom_audit_map")
            for declaration, axioms in actual.items():
                audit_declarations += 1
                axiom_patterns[tuple(axioms)] += 1
                if len(axioms) != len(set(axioms)) or not set(axioms) <= ALLOWED_AXIOMS:
                    errors.append("nonstandard_axiom_list:" + declaration)
        evidence[name] = record["status"] == "PASS" and not errors
        if errors:
            module_issues.append({"module": name, "issues": errors})
        for imported, artifact in key["imports"].items():
            if not SHA.fullmatch(artifact.get("sha256", "")):
                bad_digest_fields.append([name, "imports." + imported])
            short = imported.removeprefix("ImbalancedChen.")
            if short in modules:
                internal_edges.append((name, short))
                if artifact["sha256"] != modules[short].get("olean_sha256"):
                    internal_hash_issues.append({"consumer": name, "supplier": short,
                                                 "imported_sha256": artifact["sha256"],
                                                 "supplier_record_sha256": modules[short].get("olean_sha256")})
            else:
                item = external.setdefault(imported, {"sha256s": set(), "paths": set(), "consumer_count": 0})
                item["sha256s"].add(artifact["sha256"])
                item["paths"].add(artifact["path"])
                item["consumer_count"] += 1

    dependency_lists = {name: [] for name in modules}
    for consumer, supplier in internal_edges:
        dependency_lists[consumer].append(supplier)
    visiting, visited, graph_cycles, depths = set(), set(), [], {}

    def visit(name, stack):
        if name in visiting:
            graph_cycles.append(stack[stack.index(name):] + [name])
            return 0
        if name in visited:
            return depths[name]
        visiting.add(name)
        depth = 1 + max((visit(s, stack + [name]) for s in dependency_lists[name]), default=0)
        visiting.remove(name)
        visited.add(name)
        depths[name] = depth
        return depth

    for name in modules:
        visit(name, [])

    range_issues = []
    used_row_modules = []
    coverage = []
    endpoint_records = []
    endpoints_in_modules = sorted(int(m[1]) for name in modules if (m := ENDPOINT_NAME.fullmatch(name)))
    reported_completed = report["completed_cell_endpoints"]
    if len(reported_completed) != len(set(reported_completed)):
        range_issues.append({"kind": "duplicate_completed_cell_endpoint"})
    for cell_id, cell in sorted(cells.items()):
        row_count = cell["rows"]
        cell_ranges = report["terminal_ranges"].get(str(cell_id), [])
        counts = [0] * row_count
        seen_ranges = Counter()
        rejected_ranges = []
        expected_range_names = set()
        for item in cell_ranges:
            lo, hi, name = item["lo"], item["hi"], item["module"]
            errors = []
            if not (type(lo) is int and type(hi) is int and 0 <= lo < hi <= row_count):
                errors.append("invalid_half_open_bounds")
            match = ROW_NAME.fullmatch(name)
            if not match or (int(match[1]), int(match[2]), int(match[3]) + 1) != (cell_id, lo, hi):
                errors.append("module_name_range_mismatch")
            if item.get("status") != "PASS" or not evidence.get(name):
                errors.append("range_lacks_complete_reported_pass_evidence")
            if name in modules and modules[name]["key"]["role"] != "row-lift-batch":
                errors.append("module_role_mismatch")
            seen_ranges[(lo, hi)] += 1
            used_row_modules.append(name)
            expected_range_names.add(name)
            if errors:
                rejected_ranges.append({"range": item, "issues": errors})
            else:
                for j in range(lo, hi):
                    counts[j] += 1
        unique_rows = sum(n > 0 for n in counts)
        gaps = runs(i for i, n in enumerate(counts) if n == 0)
        overlaps = runs(i for i, n in enumerate(counts) if n > 1)
        endpoint_name = f"G19ProdCell{cell_id:02d}Endpoint"
        endpoint = modules.get(endpoint_name)
        endpoint_ok = evidence.get(endpoint_name, False)
        endpoint_row_imports = set()
        if endpoint:
            endpoint_row_imports = {n.removeprefix("ImbalancedChen.") for n in endpoint["key"]["imports"]
                                    if ROW_NAME.fullmatch(n.removeprefix("ImbalancedChen."))}
            if endpoint_row_imports != expected_range_names:
                range_issues.append({"cell": cell_id, "kind": "endpoint_row_imports_mismatch",
                                     "missing": sorted(expected_range_names - endpoint_row_imports),
                                     "extra": sorted(endpoint_row_imports - expected_range_names)})
            endpoint_records.append({"cell": cell_id, "module": endpoint_name, "status": endpoint["status"],
                                     "reported_q96_total_decimal": str(cell["q96_total"]),
                                     "source_sha256": endpoint["key"]["source_sha256"],
                                     "olean_sha256": endpoint.get("olean_sha256"),
                                     "normal_log_sha256": endpoint.get("normal_log_sha256"),
                                     "kernel_log_sha256": endpoint.get("kernel_log_sha256"),
                                     "normal": endpoint["normal"], "kernel": endpoint.get("kernel"),
                                     "audits": endpoint.get("audits"),
                                     "all_terminal_range_modules_imported": endpoint_row_imports == expected_range_names})
        declared_rows = report["verified_rows"].get(str(cell_id))
        if declared_rows is not None and declared_rows != unique_rows:
            range_issues.append({"cell": cell_id, "kind": "verified_rows_count_mismatch"})
        if (cell_id in reported_completed) != (endpoint_ok and unique_rows == row_count and not overlaps):
            range_issues.append({"cell": cell_id, "kind": "completed_endpoint_coverage_mismatch"})
        coverage.append({"cell": cell_id, "vertices": cell["vertices"], "rows_expected": row_count,
                         "reported_q96_total_decimal": str(cell["q96_total"]),
                         "reported_verified_rows": declared_rows,
                         "reported_verified_rows_field_present": declared_rows is not None,
                         "terminal_range_records": len(cell_ranges),
                         "accepted_unique_rows_with_complete_receipt_evidence": unique_rows,
                         "rejected_ranges": rejected_ranges,
                         "duplicate_exact_ranges": [{"lo": lo, "hi": hi, "copies": count}
                                                     for (lo, hi), count in seen_ranges.items() if count > 1],
                         "duplicate_credited_rows": sum(max(n - 1, 0) for n in counts),
                         "overlap_ranges_half_open": overlaps, "gap_ranges_half_open": gaps,
                         "missing_rows": row_count - unique_rows,
                         "reported_endpoint_present": endpoint is not None,
                         "reported_endpoint_evidence_complete": endpoint_ok,
                         "reported_endpoint_complete_cell": endpoint_ok and unique_rows == row_count and not overlaps})
    used_counts = Counter(used_row_modules)
    duplicate_range_module_refs = {n: c for n, c in used_counts.items() if c > 1}
    row_modules = {n for n, m in modules.items() if m["key"]["role"] == "row-lift-batch"}
    row_modules_not_in_ranges = sorted(row_modules - set(used_row_modules))
    unknown_range_modules = sorted(set(used_row_modules) - row_modules)
    total_rows = sum(c["rows"] for c in cells.values())
    unique_rows = sum(c["accepted_unique_rows_with_complete_receipt_evidence"] for c in coverage)
    verified_sum = sum(report["verified_rows"].values())
    completed_cell_rows = sum(cells[i]["rows"] for i in reported_completed)
    credit_values = [unique_rows, verified_sum, completed_cell_rows, report["completed_rows_credit"]]
    credit_agrees = len(set(credit_values)) == 1
    all_complete = sorted(c["cell"] for c in coverage if c["reported_endpoint_complete_cell"])
    if not credit_agrees:
        range_issues.append({"kind": "credit_aggregates_disagree", "values": credit_values})
    if sorted(reported_completed) != all_complete or endpoints_in_modules != all_complete:
        range_issues.append({"kind": "endpoint_id_sets_disagree"})
    if set(report["terminal_ranges"]) != set(report["verified_rows"]) or set(report["verified_rows"]) != {str(i) for i in reported_completed}:
        range_issues.append({"kind": "range_verified_endpoint_key_sets_disagree"})
    if any(x["rejected_ranges"] or x["duplicate_exact_ranges"] or x["overlap_ranges_half_open"] for x in coverage):
        range_issues.append({"kind": "range_validation_overlap_or_duplicate_issue"})
    if duplicate_range_module_refs or row_modules_not_in_ranges or unknown_range_modules:
        range_issues.append({"kind": "row_module_reference_set_issue"})

    source_records = []
    for cell_id, cell in sorted(cells.items()):
        for filename, value in cell["sources"].items():
            source_records.append({"cell": cell_id, "file": filename, **value})
            if not SHA.fullmatch(value["sha256"]) or type(value["bytes"]) is not int or value["bytes"] <= 0:
                issues.append({"kind": "invalid_witness_source_metadata", "cell": cell_id, "file": filename})
    failures = [{"module": n, **m} for n, m in modules.items() if m["status"] != "PASS"]
    all_q96 = sum(c["q96_total"] for c in cells.values())
    completed_q96 = sum(cells[i]["q96_total"] for i in all_complete)
    issues += [{"kind": "module_evidence_issue", **x} for x in module_issues]
    issues += [{"kind": "internal_import_hash_issue", **x} for x in internal_hash_issues]
    issues += range_issues
    if graph_cycles:
        issues.append({"kind": "internal_import_cycles", "cycles": graph_cycles})
    if bad_digest_fields:
        issues.append({"kind": "invalid_digest_fields", "fields": bad_digest_fields})

    # Preserve the exact attachment bytes inside gzip. A raw copy is optional.
    compressed = gzip_path.read_bytes() if gzip_path.exists() else gzip.compress(raw, compresslevel=9, mtime=0)
    gzip_path.write_bytes(compressed)
    assert gzip.decompress(compressed) == raw
    assert input_path.read_bytes() == input_bytes

    audit = {
        "audit_kind": "UPLOADED_RECEIPT_INTERNAL_CONSISTENCY_AND_COVERAGE_AUDIT",
        "archive_date": "2026-12-02",
        "input": {"original_attachment_name": ORIGINAL_ATTACHMENT_NAME, "bytes": len(raw), "sha256": digest(raw)},
        "artifact": {"payload_decompressed": {"name": original_path.name, "bytes": len(raw),
                                               "sha256": digest(raw), "required_on_disk": False},
                     "gzip_copy": gzip_path.name,
                     "gzip_bytes": len(compressed), "gzip_sha256": digest(compressed),
                     "gzip_decompressed_sha256": digest(gzip.decompress(compressed)), "round_trip_equal": True},
        "scope": {"new_lean_compiler_invocations": 0, "new_independent_kernel_invocations": 0,
                  "newly_verified_rows_this_archive": 0, "newly_closed_original_formulas": 0,
                  "source_files_retrieved_or_rebuilt": False, "olean_or_log_files_read": False,
                  "declaration_type_or_proof_dependency_audit_performed": False,
                  "user_jobs_stopped_or_modified": False, "original_proof_status_changed": False,
                  "evidence_boundary": "All PASS, kernel, axiom and dependency records below are attributed to the uploaded report; only JSON/byte/hash/count/range consistency is independently checked here."},
        "active_policy": {"default_phase": "S1", "b": "3/4", "G19_scheduling": "DEFERRED_PHASE_II_CANDIDATE",
                          "s1_omission_proved": False, "s1_budget_and_actual_declaration_DAG_audit_still_required": True,
                          "original_G19_status_preserved": report["status"],
                          "policy_snapshot": "goldbach-lean-accelerator 0.1.5; short@3d34cbc3cd9982c6664e3666f6edf6299f45a458"},
        "report_metadata": {k: report[k] for k in ("mode", "engine", "status", "fresh_branch_build", "toolchain", "mathlib", "workers", "worker_memory_mib", "phase_timeout")},
        "module_evidence": {
            "records": len(modules), "status_counts": dict(Counter(m["status"] for m in modules.values())),
            "role_counts": dict(Counter(m["key"]["role"] for m in modules.values())),
            "reported_PASS_with_consistent_normal_kernel_axiom_evidence": sum(evidence.values()),
            "normal_exit_zero_records": sum(m["normal"].get("exit") == 0 for m in modules.values()),
            "kernel_exit_zero_records": sum(m.get("kernel", {}).get("exit") == 0 for m in modules.values()),
            "kernel_record_absent": [n for n, m in modules.items() if "kernel" not in m],
            "reported_PASS_resumed_true": sum(m.get("resumed") is True and m["status"] == "PASS" for m in modules.values()),
            "reported_PASS_without_resumed_flag": sum("resumed" not in m and m["status"] == "PASS" for m in modules.values()),
            "absence_of_resumed_flag_means_fresh_build": False,
            "expected_axiom_declarations_present": audit_declarations,
            "axiom_patterns": [{"axioms": list(pattern), "declarations": count} for pattern, count in axiom_patterns.items()],
            "nonstandard_axioms_found": any("nonstandard_axiom_list" in e for x in module_issues for e in x["issues"]),
            "module_issues": module_issues,
            "source_sha256_records": len(modules), "unique_source_sha256s": len({m["key"]["source_sha256"] for m in modules.values()}),
            "source_hashes_checked_against_source_bytes": False,
            "all_module_toolchains_match_top_level": not any("toolchain_top_level_mismatch" in x["issues"] for x in module_issues),
            "lean_path_sha256s": sorted({m["key"]["lean_path_sha256"] for m in modules.values()}),
            "project_git_commit_or_branch_present": any(k in report for k in ("commit", "git_commit", "source_commit", "branch", "source_branch")),
            "build_command_lines_present": False,
            "raw_log_bodies_present": False},
        "receipt_module_import_graph": {
            "internal_edges": len(internal_edges), "internal_import_olean_hash_mismatches": internal_hash_issues,
            "acyclic": not graph_cycles, "maximum_internal_module_depth": max(depths.values()),
            "external_or_unreported_dependency_count": len(external),
            "external_or_unreported_dependencies": {n: {"sha256s": sorted(v["sha256s"]), "paths": sorted(v["paths"]), "consumer_count": v["consumer_count"]}
                                                    for n, v in external.items()},
            "is_actual_declaration_DAG_or_transitive_closure_audit": False},
        "coverage": {
            "cells_requested": len(cells), "rows_requested": total_rows,
            "completed_cells_with_consistent_endpoint_and_range_receipts": all_complete,
            "completed_cell_count": len(all_complete),
            "terminal_range_records": len(used_row_modules), "unique_terminal_range_modules": len(set(used_row_modules)),
            "accepted_unique_rows_with_complete_receipt_evidence": unique_rows,
            "sum_reported_verified_rows": verified_sum,
            "reported_completed_rows_credit": report["completed_rows_credit"],
            "sum_rows_in_reported_completed_cells": completed_cell_rows,
            "all_credit_counts_equal": credit_agrees, "remaining_rows": total_rows - unique_rows,
            "duplicate_credited_rows": sum(c["duplicate_credited_rows"] for c in coverage),
            "duplicate_range_module_refs": duplicate_range_module_refs,
            "row_modules_not_in_terminal_ranges": row_modules_not_in_ranges,
            "terminal_refs_not_row_modules": unknown_range_modules,
            "cells": coverage, "range_issues": range_issues,
            "reported_q96_metadata_sum_all_cells_decimal": str(all_q96),
            "reported_q96_metadata_sum_completed_cells_decimal": str(completed_q96),
            "reported_q96_metadata_sum_missing_cells_decimal": str(all_q96 - completed_q96),
            "q96_denominator_decimal": str(2 ** 96),
            "q96_metadata_sums_are_new_Lean_endpoint_proofs": False,
            "full_endpoint_module_records": [n for n in modules if "FullEndpoint" in n],
            "full_G19_endpoint_established_by_this_audit": False},
        "endpoint_receipts": endpoint_records,
        "resource_failures": failures,
        "cell12": {
            "rows": cells[12]["rows"], "credited_rows_in_report": 0,
            "reported_q96_total_decimal": str(cells[12]["q96_total"]),
            "bank_status": modules["G19ProdCell12Bank"]["status"],
            "gates_status": modules["G19ProdCell12Gates"]["status"],
            "lift_bank": modules["G19ProdCell12LiftBank"],
            "local_row_modules_present": [n for n in modules if n.startswith("G19ProdCell12LocalRows")],
            "endpoint_module_present": "G19ProdCell12Endpoint" in modules,
            "failure_classification": "REPORTED_NORMAL_PHASE_RESOURCE_LIMIT; not a mathematical counterexample",
            "normal_log_hash_equals_empty_bytes_digest": modules["G19ProdCell12LiftBank"]["normal_log_sha256"] == digest(b"")},
        "disk_preflight": report["disk_preflight"],
        "witness_source_metadata": {"records": len(source_records), "files": source_records,
                                    "witness_bytes_available_or_checked_here": False},
        "internal_consistency_issues": issues,
        "internal_consistency_verdict": "CONSISTENT_UPLOADED_INCOMPLETE_RECEIPT" if not issues else "ISSUES_FOUND",
        "proof_verdict_unchanged": "INCOMPLETE; uploaded evidence preserved, no current-session Lean/kernel replay",
        "terminal_delta": {"active_root": "S1 b=3/4; G19 archive is scheduling evidence only",
                           "missing_before": ["cell12 successful LiftBank", "cell12 6600 row receipts", "cell12 endpoint", "full G19 endpoint and consumer binding"],
                           "reused_evidence": "uploaded immutable report and its 1458 PASS records",
                           "new_certified_finite_coverage": 0, "missing_after": "unchanged",
                           "root_closed": False,
                           "next_indispensable_action": "Publish preserved archive; continue S1 after budget and actual declaration-DAG selection. Do not automatically resume full G19 or stop user jobs."}}
    audit_path = OUT / "AUDIT.json"
    write_json(audit_path, audit)

    cell_table = "\n".join(f"| {c['cell']} | {c['rows_expected']} | {c['accepted_unique_rows_with_complete_receipt_evidence']} | {'PASS receipt' if c['reported_endpoint_complete_cell'] else 'absent'} |"
                           for c in coverage)
    readme = f'''# G19 uploaded production receipt archive — 2026-12-02

## 中文审核摘要

**原报告保持 `INCOMPLETE`。本轮完成上传凭证的字节、字段、区间、整数和哈希引用一致性审查，没有运行 Lean、独立内核或当前分支重建；新增证明覆盖与闭合公式数均为 0。**

原附件 `{ORIGINAL_ATTACHMENT_NAME}` 为 {len(raw):,} 字节，SHA-256：
`{digest(raw)}`。
[`production-full-summary.json.gz`](production-full-summary.json.gz) 无损保存附件全部原字节，解压后字节和 SHA 均与附件一致。
归档只提交该 gzip 载荷，不重复提交 4.9 MB 的未压缩 JSON；复现不需要原 `upload/` 路径。

报告包含 **1,459 个模块记录：1,458 PASS，1 个 MEMORY_LIMIT_NORMAL**。
逐条审查表明，全部 1,458 PASS 记录都有 normal/kernel `exit=0`、`timeout=false`、`memory_limit=false`，及相符的预期公理声明集合。
共 5,831 个公理条目：5,741 个为标准三项 `propext, Classical.choice, Quot.sound`，14 个为 `propext, Quot.sound`，50 个仅 `propext`，26 个为空；未见额外公理。
这些是**报告内记载及其一致性**，不是本轮生成的编译或公理审计回执。

### 单元端点与唯一行覆盖

| Cell | 原行数 | 报告内一致验收行数 | 完整 cell endpoint |
|---:|---:|---:|---|
{cell_table}

1,400 个 `terminal_ranges` 全部与各自 LocalRows 模块名、半开区间、PASS 证据及对应 endpoint 导入相符；12 个完成 cell 的区间恰好覆盖 `[0, rows)`。
**重复范围、重叠计费、缺口均为 0（限这 12 个完成 cell）**。
唯一总缺口是 cell 12 的 `[0,6600)`；报告未记录该 cell 的 LocalRows 或 Endpoint 模块。
唯一覆盖数、`sum(verified_rows)`、`completed_rows_credit` 和完成 cell 的行数之和严格同为 **22,318**；总需求 **28,918**，剩余 **6,600**。

### Cell 12 的确切阻塞

`G19ProdCell12Bank`、`G19ProdCell12Gates` 记载为 PASS。
`G19ProdCell12LiftBank` 记载 `MEMORY_LIMIT_NORMAL`：normal exit `-9`，`memory_limit=true`，`timeout=false`，耗时 `1577.521` 秒，峰值 `16387184 KiB`，该阶段预算 `16000 MiB / 1800 s`。
它没有 kernel、olean 或公理审计记录。normal log 摘要等于空字节串的 SHA-256；原日志正文未附带。
这是报告中的普通编译资源失败，不能据此称数学反例，也不能给该 cell 行覆盖信用。

### 来源、工具链与证据边界

- Lean：`4.33.0-rc1`，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`。
- Mathlib：`{report['mathlib']}`。全部模块的工具链字段相符。
- 1,459 个模块各有源 SHA；26 个 witness 文件记有 SHA/大小。附件没有这些 Lean/witness 原始文件。
- 5,684 条报告内模块导入边的 olean SHA 均对应供应模块记录，模块图无环；8 个外部或未列入报告的依赖只有导入摘要。这不是声明 type/value DAG 或完整传递证明闭包审计。
- `fresh_branch_build=false`；986 个 PASS 记录标记 `resumed=true`，其余 472 个 PASS 没有该标记，不能自动解释成当前分支新构建。
- 报告没有项目 Git commit/branch、实际构建命令或原始 normal/kernel 日志正文。工具链 commit 不是项目 commit。

报告逐 cell 的 Q96 元数据精确相加：全 13 cell 分子为 `{all_q96}`，完成 12 cell 分子为 `{completed_q96}`，缺失 cell 12 分子为 `{all_q96 - completed_q96}`，共同分母 `2^96`。
**这些整数加和不构成新 Lean 总端点证明；报告没有 FullEndpoint 模块记录。**

### 双阶段状态

默认继续 S1：`b=3/4`。G19 作为 `DEFERRED_PHASE_II_CANDIDATE` 保存，是否可从 S1 必要依赖中移出仍须严格预算和真实声明 DAG 审计。
本归档不把暂缓写成 PASS/FAIL，不改原 G19 的 `INCOMPLETE` 或任何历史单模块状态，不停止、删除或修改用户正在运行的任务。

## English audit summary

**This is an archive and internal consistency audit of an uploaded receipt, not a new Lean build or independent kernel replay. The original G19 status remains INCOMPLETE. This archive adds zero newly certified rows and zero closed formulas.**

The report records 1,458 PASS modules and one normal-phase memory-limit failure. All PASS records contain consistent successful normal/kernel phase fields and all 5,831 expected axiom entries; every listed axiom set is a subset of the three standard axioms. The attachment provides metadata and digests, not the underlying source, olean or raw log files.

The 1,400 terminal ranges uniquely cover all 22,318 rows of completed cells 0–11, with no overlap or gap in those cells. The exact integer coverage agrees with `verified_rows`, `completed_rows_credit`, and the completed-cell row totals. Cell 12 contributes no reported accepted rows: its full range `[0,6600)` remains absent, and there is no full G19 endpoint receipt.

Cell 12 Bank and Gates have PASS records. Its LiftBank failed the normal phase with exit −9, the memory-limit flag set, timeout false, 1577.521 seconds and peak RSS 16,387,184 KiB under a 16,000 MiB worker budget. No kernel phase, output olean or axiom audit is recorded for that module. This is reported resource exhaustion, not a mathematical refutation.

All 5,684 internal import hashes match the corresponding recorded olean hashes; the recorded module graph is acyclic. Eight imported dependencies have no separate module receipt in this attachment. The report says `fresh_branch_build=false`, and 986 PASS records are marked resumed. Neither these checks nor the module import graph establish a fresh current-branch build or a declaration-level transitive proof closure.

The active default is S1 at `b=3/4`. G19 remains a preserved S2 deferral candidate pending a proved one-sided budget and actual consumer-DAG audit. No historical proof status or user job is changed by this archive.

## Files and reproduction

- [`AUDIT.json`](AUDIT.json): exact counts, per-cell gaps, endpoint digests, failure record, source identities, toolchain and evidence limits. Large Q96 integers are stored as decimal strings to avoid downstream floating-point rounding.
- [`audit_g19_report.py`](audit_g19_report.py): deterministic local extraction and checks; no compiler, network or Git calls.
- [`archive-manifest.json`](archive-manifest.json) and [`SHA256SUMS`](SHA256SUMS): artifact identities.

From this archive directory, re-run `python audit_g19_report.py`. It reads an optional adjacent `production-full-summary.json` if present; otherwise it decompresses the committed `production-full-summary.json.gz` directly in memory. No original upload directory is required, and no raw JSON copy is created.

An explicit input is also accepted: `python audit_g19_report.py /path/to/receipt.json` or `python audit_g19_report.py /path/to/receipt.json.gz`. The decompressed bytes must match the frozen SHA above. These commands audit the uploaded bytes only; they do not compile Lean or alter proof status.
'''
    readme_path = OUT / "README.md"
    readme_path.write_text(readme)
    artifacts = [gzip_path, audit_path, readme_path, Path(__file__)]
    archive_manifest = {"status": "ARCHIVED_UPLOADED_RECEIPT_NOT_RECOMPILED", "original_input_sha256": digest(raw),
                        "original_input_bytes": len(raw),
                        "payload_decompressed": {"name": original_path.name, "bytes": len(raw),
                                                 "sha256": digest(raw), "required_on_disk": False,
                                                 "stored_in": gzip_path.name},
                        "committed_files": [p.name for p in artifacts] + ["archive-manifest.json", "SHA256SUMS"],
                        "files": [{"name": p.name, "bytes": p.stat().st_size,
                                                                      "sha256": digest(p.read_bytes())} for p in artifacts]}
    manifest_path = OUT / "archive-manifest.json"
    write_json(manifest_path, archive_manifest)
    (OUT / "SHA256SUMS").write_text("".join(f"{digest(p.read_bytes())}  {p.name}\n" for p in artifacts + [manifest_path]))
    assert input_path.read_bytes() == input_bytes
    print(json.dumps({"audit_verdict": audit["internal_consistency_verdict"],
                      "issues": len(issues), "PASS_modules": sum(evidence.values()),
                      "audited_declarations_in_report": audit_declarations,
                      "covered_rows_in_report": unique_rows, "remaining_rows": total_rows - unique_rows,
                      "archive_files": archive_manifest["files"]}, indent=2))


if __name__ == "__main__":
    main()
