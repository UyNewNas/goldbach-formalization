from pathlib import Path
import hashlib
import json
import re
import sys

stage = Path.cwd()
toolchain = Path("/workspace/toolchains/lean-4.33.0-rc1-linux")
old_stage = Path("/workspace/line-b-f041-quotient-ae-carrier-20261202-8p2gTU")
logs = Path("logs")
order = (
    "Part3Gamma0EffectiveFiniteUnfolding",
    "Part3Gamma0NonnegativePoincareUnfolding",
    "Part3Gamma0ComplexL1PoincareUnfolding",
    "Part3GammaInfinityTranslationStrip",
    "Part3Gamma0ParabolicEffectiveDecomposition",
    "Part3Gamma0ActualParabolicUnfolding",
)
compile_versions = dict(zip(order, sys.argv[1:7], strict=True))
audit_version = sys.argv[7]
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


prior = bind(old_stage / "ae_carrier_verification_receipts.json")
assert prior["sha256"] == "b5a6f5adc26143ab462683d720b55b33a8258655b065bba06fa7b02a65fa387e"
manifest = json.loads(Path("parabolic_unfolding_source_manifest.json").read_text())
archive_bindings = {}
for entry in manifest["ordered_sources"]:
    origin = bind(entry["origin"], source=True)
    assert origin["sha256"] == entry["origin_sha256"]
    archive_bindings[Path(entry["path"]).stem] = origin
compiler = str(toolchain / "bin" / "lean")
kernel_checker = str(toolchain / "bin" / "leanchecker")
runs = [
    run("compile_" + module,
        [compiler, "-j1", "-o", str(project_object(module)), str(project_source(module))],
        project_source(module), project_object(module),
        logs / f"compile_{module}_v{compile_versions[module]}.log")
    for module in order
]
audit_source = Path("AuditActualParabolicUnfolding.lean")
audit_object = Path("lib/AuditActualParabolicUnfolding.olean")
audit_log = logs / f"audit_actual_parabolic_unfolding_v{audit_version}.log"
runs.append(run("audit_actual_complex_parabolic_quotient_unfolding",
                [compiler, "-j1", "-o", str(audit_object), str(audit_source)],
                audit_source, audit_object, audit_log))
runs.extend(
    run("kernel_" + module,
        [kernel_checker, "--verbose", "ImbalancedChen." + module],
        project_source(module), project_object(module), logs / f"kernel_{module}.log",
        kernel=True)
    for module in order
)
runs.append(run("kernel_AuditActualParabolicUnfolding",
                [kernel_checker, "--verbose", "AuditActualParabolicUnfolding"],
                audit_source, audit_object, logs / "kernel_AuditActualParabolicUnfolding.log",
                kernel=True))

axioms = {
    root: sorted(axiom.strip() for axiom in dependencies.split(","))
    for root, dependencies in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", audit_log.read_text())
}
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
assert len(axioms) == 11 and all(set(a) <= allowed_axioms for a in axioms.values()), axioms
graph = Path("actual_parabolic_unfolding_declaration_graph.json")
dependency_graph = json.loads(graph.read_text())
nodes = dependency_graph["nodes"]
assert set(dependency_graph["roots"]) == set(axioms)
assert all("type_constants" in n and "proof_value_constants" in n for n in nodes)
assert f"nodes={len(nodes)}" in audit_log.read_text()

receipt = {
    "working_directory": str(stage),
    "lean": "leanprover/lean4:v4.33.0-rc1",
    "mathlib": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
    "scope": "Actual effective and parabolic quotient unfolding on the canonical quotient measure and the original half-open strip, with genuine absolute convergence.",
    "source_origins": archive_bindings,
    "prior_reduced_carrier_verification_receipt": prior,
    "lean_path": bind("ordered_lean_path.txt"),
    "direct_import_bindings": {
        **{module: import_bindings(project_source(module)) for module in order},
        "AuditActualParabolicUnfolding": import_bindings(audit_source),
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
out = Path("actual_parabolic_unfolding_verification_receipts.json")
out.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(bind(out) | {"declaration_graph": receipt["declaration_graph"]}, indent=2))
