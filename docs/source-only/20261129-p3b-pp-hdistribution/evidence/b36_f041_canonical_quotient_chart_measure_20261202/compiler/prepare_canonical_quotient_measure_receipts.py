from pathlib import Path
import hashlib
import json
import re
import sys

stage = Path.cwd()
toolchain = Path("/workspace/toolchains/lean-4.33.0-rc1-linux")
old_stage = Path("/workspace/line-b-f041-all-denominator-20261202-1qo1G9")
logs = Path("logs")
order = (
    "Part3UpperHalfPlaneHyperbolicMeasure",
    "Part3ModularFundamentalFiniteMeasure",
    "Part3Gamma0FiniteMeasureCarrier",
    "Part3Gamma0QuotientCellPushforward",
    "Part3CanonicalHyperbolicChartMeasure",
)
compile_versions = dict(zip(order, sys.argv[1:6], strict=True))
audit_version = sys.argv[6]
resolved_lean_path = [
    *map(Path, Path("ordered_lean_path.txt").read_text().strip().split(":")),
    toolchain / "lib" / "lean",
]


def bind(file, source=False):
    path = Path(file)
    content = path.read_bytes()
    result = {
        "path": str(path),
        "bytes": len(content),
        "sha256": hashlib.sha256(content).hexdigest(),
    }
    if source:
        blob_header = f"blob {len(content)}\0".encode()
        result["git_blob"] = hashlib.sha1(blob_header + content).hexdigest()
    return result


def project_source(module):
    return Path("ImbalancedChen", module + ".lean")


def project_object(module):
    return Path("lib", "ImbalancedChen", module + ".olean")


def find_object(module):
    names = module.split(".")
    rel = Path(*names).with_suffix(".olean")
    if len(names) == 1:
        return next((root / rel).resolve() for root in resolved_lean_path
                    if (root / rel).is_file())
    root = next(root for root in resolved_lean_path if (root / names[0]).is_dir())
    assert (root / rel).is_file(), f"Missing {module} in {root}"
    return (root / rel).resolve()


def import_bindings(source):
    return [
        {"module": module, "object": bind(find_object(module))}
        for module in re.findall(r"^(?:public )?import (\S+)$", source.read_text(), re.MULTILINE)
    ]


def run(phase, command, source, object_file, log, kernel=False):
    contents = log.read_text()
    assert not re.search(r"error:|uses `sorry`|sorryAx|PANIC", contents), log
    if kernel:
        assert "replaying" in contents.lower(), log
    elapsed = re.search(r"^real\s+(\d+)m([0-9.]+)s$", contents, re.MULTILINE)
    assert elapsed, log
    return {
        "phase": phase,
        "command": command,
        "exit_code": 0,
        "elapsed_seconds": 60 * int(elapsed[1]) + float(elapsed[2]),
        "source": bind(source, source=True),
        "object": bind(object_file),
        "log": bind(log),
    }


prior = bind(old_stage / "all_denominator_verification_receipts.json")
assert prior["sha256"] == "48d63bc6e2a4598cd6008b852576cc28e510c91a49d8a101658c492f125cab86"
archived_modules = order[:4] + (
    "Part3CanonicalTensorHyperbolicLaplacianForm",
    "Part3CanonicalPlanarL2Unitary",
    "Part3ActualHighStripCircleMeasure",
    "Part3MaassWeakOperatorCore",
    "Part3CompactCuspQuotientGeometricPairing",
)
archive = Path("/workspace/dev-proof-integration/ImbalancedChen")
archive_bindings = {name: bind(archive / (name + ".lean"), source=True)
                    for name in archived_modules}
compiler = str(toolchain / "bin" / "lean")
kernel_checker = str(toolchain / "bin" / "leanchecker")
runs = [
    run("compile_" + module,
        [compiler, "-j1", "-o", str(project_object(module)), str(project_source(module))],
        project_source(module), project_object(module),
        logs / f"compile_{module}_v{compile_versions[module]}.log")
    for module in order
]
audit_source = Path("AuditCanonicalQuotientMeasure.lean")
audit_object = Path("lib/AuditCanonicalQuotientMeasure.olean")
audit_log = logs / f"audit_canonical_quotient_measure_v{audit_version}.log"
runs.append(run("audit_canonical_quotient_and_exact_chart_measure",
                [compiler, "-j1", "-o", str(audit_object), str(audit_source)],
                audit_source, audit_object, audit_log))
runs.extend(
    run("kernel_" + module,
        [kernel_checker, "--verbose", "ImbalancedChen." + module],
        project_source(module), project_object(module), logs / f"kernel_{module}.log",
        kernel=True)
    for module in order
)
runs.append(run("kernel_AuditCanonicalQuotientMeasure",
                [kernel_checker, "--verbose", "AuditCanonicalQuotientMeasure"],
                audit_source, audit_object, logs / "kernel_AuditCanonicalQuotientMeasure.log",
                kernel=True))

axioms = {
    root: sorted(axiom.strip() for axiom in dependencies.split(","))
    for root, dependencies in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", audit_log.read_text())
}
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
assert len(axioms) == 9 and all(set(a) <= allowed_axioms for a in axioms.values()), axioms
graph = Path("canonical_quotient_measure_declaration_graph.json")
dependency_graph = json.loads(graph.read_text())
nodes = dependency_graph["nodes"]
assert set(dependency_graph["roots"]) == set(axioms)
assert all("type_constants" in n and "proof_value_constants" in n for n in nodes)
assert f"nodes={len(nodes)}" in audit_log.read_text()

receipt = {
    "working_directory": str(stage),
    "lean": "leanprover/lean4:v4.33.0-rc1",
    "mathlib": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
    "scope": "Actual canonical hyperbolic volume, finite Gamma0 orbit pushforward, and exact reciprocal-square density in the real-imaginary chart.",
    "source_origins": archive_bindings,
    "prior_all_denominator_verification_receipt": prior,
    "lean_path": bind("ordered_lean_path.txt"),
    "direct_import_bindings": {
        **{module: import_bindings(project_source(module)) for module in order},
        "AuditCanonicalQuotientMeasure": import_bindings(audit_source),
    },
    "fresh_replay_all_imports": False,
    "new_frozen_formula_closures": 0,
    "runs": runs,
    "axioms": axioms,
    "declaration_graph": {
        **bind(graph),
        "nodes": len(nodes),
        "modules": len({node["module"] for node in nodes}),
    },
}
out = Path("canonical_quotient_measure_verification_receipts.json")
out.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(bind(out) | {"declaration_graph": receipt["declaration_graph"]}, indent=2))
