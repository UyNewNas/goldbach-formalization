"""Bind the three strict builds, replay their kernels serially, then audit.

Usage: python3 validate_increment.py ACCEPTED_WORKSPACE
Run only after compile_selected.py has produced successful per-batch records.
This script does not rebuild accepted parent dependencies. It checks the two
new production modules and the one private application, then runs the original
AuditSieveApplication.lean and the independent proof-value consumption check.
"""
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


MODULES = [
    "ImbalancedChen.Part3ActualContinuousCoefficientMeasurable",
    "ImbalancedChen.Part3ActualRegularSieveApplication",
    "SieveApplicationCheck",
]
AUDIT_SOURCE = "AuditSieveApplication.lean"
AUDIT_LOG = "audit-sieve-application.log"
CLOSURE_FILE = "sieve-application-closure.json"
EDGES_FILE = "sieve-application-project-edges.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def paths_for(workspace, module):
    rel = module.replace(".", "/")
    return (
        workspace / "src" / (rel + ".lean"),
        workspace / "lib" / (rel + ".olean"),
        workspace / "lib" / (rel + ".ilean"),
    )


def run_logged(command, cwd, env, log, timeout):
    begin = time.monotonic()
    timed_out = False
    with log.open("w") as out:
        process = subprocess.Popen(
            command, cwd=cwd, env=env, stdout=out,
            stderr=subprocess.STDOUT, start_new_session=True,
        )
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            # Kill time and its Lean child together; never leave a replay
            # running while another kernel or the audit could be started.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            code = 124
            out.write("\nVALIDATION_TIMEOUT after " + str(timeout) + " seconds\n")
    return {
        "command": command,
        "cwd": str(cwd),
        "exit_code": code,
        "elapsed_seconds": time.monotonic() - begin,
        "log": str(log),
        "timed_out": timed_out,
    }


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: validate_increment.py ACCEPTED_WORKSPACE")
    w = Path(sys.argv[1]).resolve()
    lean_path_file = w / "lean-path.txt"
    lean_path = lean_path_file.read_text().strip()
    assert lean_path.split(":")[0] == str(w / "lib"), (
        "The checked new objects must be first on LEAN_PATH", lean_path,
    )
    assert (w / "src" / AUDIT_SOURCE).is_file()
    assert (w / "build_consumption.py").is_file()

    strict_records = []
    for module in MODULES:
        source, obj, ilean = paths_for(w, module)
        for path in (source, obj, ilean):
            assert path.is_file() and not path.is_symlink(), str(path)
        source_hash, object_hash = sha(source), sha(obj)
        matches = []
        for record_file in sorted(w.glob("*-records.json")):
            if record_file.name in {"compile-records.json", "kernel-records.json"}:
                continue
            data = json.loads(record_file.read_text())
            if not isinstance(data, list):
                continue
            for item in data:
                if not isinstance(item, dict):
                    continue
                if (item.get("module") == module and item.get("exit_code") == 0
                        and item.get("source_sha256") == source_hash
                        and item.get("object_sha256") == object_hash):
                    matches.append((item, record_file))
        assert matches, "No successful strict source/object match for " + module
        strict, origin = matches[-1]
        command = strict["command"]
        assert isinstance(command, list) and command[0] == "/opt/lean/bin/lean"
        assert "-DElab.async=false" in command and "-DwarningAsError=true" in command
        assert Path(strict["cwd"]).resolve() == w / "src", strict
        assert Path(command[command.index("-o") + 1]) == obj, strict
        assert Path(command[command.index("-i") + 1]) == ilean, strict
        assert (w / "src" / command[-1]).resolve() == source, strict
        assert Path(strict["log"]).is_file(), strict
        if "ilean_sha256" in strict:
            assert strict["ilean_sha256"] == sha(ilean), strict
        strict_records.append({
            **strict,
            "matched_batch_record": str(origin),
            "ilean_sha256": sha(ilean),
        })
    (w / "compile-records.json").write_text(json.dumps(strict_records, indent=2) + "\n")

    env = dict(os.environ, LEAN_PATH=lean_path)
    (w / "logs").mkdir(exist_ok=True)
    kernels = []
    for module, strict in zip(MODULES, strict_records):
        source, obj, ilean = paths_for(w, module)
        assert sha(source) == strict["source_sha256"]
        assert sha(obj) == strict["object_sha256"]
        assert sha(ilean) == strict["ilean_sha256"]
        command = [
            "/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x",
            "/opt/lean/bin/leanchecker", module,
        ]
        record = run_logged(
            command, w / "src", env,
            w / "logs" / ("kernel-" + module + ".log"), 240,
        )
        record.update({
            "module": module,
            "source_sha256": sha(source),
            "object_sha256": sha(obj),
            "ilean_sha256": sha(ilean),
            "lean_path_sha256": sha(lean_path_file),
            "execution_policy": "serial_kernel_replay_no_dependency_rebuild",
        })
        for key in ("source_sha256", "object_sha256", "ilean_sha256"):
            assert record[key] == strict[key], (module, key)
        kernels.append(record)
        (w / "kernel-records.json").write_text(json.dumps(kernels, indent=2) + "\n")
        print(json.dumps(record), flush=True)
        print(Path(record["log"]).read_text()[-2000:], flush=True)
        assert record["exit_code"] == 0, (module, record)

    # These are only this increment's derived audit outputs. An earlier file
    # must not be mistaken for output from the fresh successful audit run.
    for name in (CLOSURE_FILE, EDGES_FILE):
        output = w / "src" / name
        if output.exists():
            assert output.is_file() and not output.is_symlink(), str(output)
            output.unlink()
    audit_source = w / "src" / AUDIT_SOURCE
    audit_source_hash = sha(audit_source)
    command = [
        "/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x",
        "/opt/lean/bin/lean", "-DElab.async=false", "-DwarningAsError=true",
        AUDIT_SOURCE,
    ]
    record = run_logged(command, w / "src", env, w / "logs" / AUDIT_LOG, 360)
    assert sha(audit_source) == audit_source_hash
    record.update({
        "audit_source_sha256": audit_source_hash,
        "lean_path_sha256": sha(lean_path_file),
    })
    for name, key in ((CLOSURE_FILE, "closure_sha256"), (EDGES_FILE, "project_edges_sha256")):
        output = w / "src" / name
        if output.is_file():
            record[key] = sha(output)
    (w / "audit-record.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record), flush=True)
    if record["exit_code"] != 0:
        print(Path(record["log"]).read_text()[-20000:], flush=True)
    assert record["exit_code"] == 0, record
    assert "closure_sha256" in record and "project_edges_sha256" in record, record
    closure = json.loads((w / "src" / CLOSURE_FILE).read_text())
    assert closure["unresolved"] == []
    assert set(closure["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert closure["direct_root_count"] == 6
    assert closure["consumption_edge_kind"] == "project_value_only"
    print(json.dumps({k: v for k, v in closure.items() if k != "project_modules"}), flush=True)
    print("project_module_count=" + str(len(closure["project_modules"])), flush=True)
    for module, strict in zip(MODULES, strict_records):
        source, obj, ilean = paths_for(w, module)
        assert sha(source) == strict["source_sha256"]
        assert sha(obj) == strict["object_sha256"]
        assert sha(ilean) == strict["ilean_sha256"]
    assert lean_path_file.read_text().strip() == lean_path
    subprocess.run([sys.executable, str(w / "build_consumption.py"), str(w)], check=True)


if __name__ == "__main__":
    main()
