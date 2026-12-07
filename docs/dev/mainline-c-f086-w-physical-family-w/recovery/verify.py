from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

ROOT = Path('/workspace/c-f086-w-physical-family-W-20261207')
NAME = 'P5OriginalWPhysicalAtomFamilyW'
ENV = {**os.environ, 'LEAN_PATH': (ROOT / 'lean-path.txt').read_text().strip()}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def run(gate, command):
    started = time.time()
    result = subprocess.run(command, cwd=ROOT / 'src', env=ENV, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    log = ROOT / 'logs' / (gate + '.log')
    log.write_text(result.stdout)
    receipt = {'gate': gate, 'command': command, 'exit': result.returncode,
               'seconds': time.time() - started, 'log': str(log), 'log_sha256': sha(log)}
    write(ROOT / (gate + '-receipt.json'), receipt)
    print(json.dumps(receipt), flush=True)
    if result.returncode:
        print(result.stdout[-20000:], flush=True)
        raise RuntimeError(gate)
    return receipt, result.stdout


compiled = json.loads((ROOT / 'compile2-receipt.json').read_text())
assert compiled['exit'] == 0
assert sha(ROOT / 'src/ImbalancedChen' / (NAME + '.lean')) == compiled['source_sha256']
assert sha(ROOT / 'lib/ImbalancedChen' / (NAME + '.olean')) == compiled['olean_sha256']
write(ROOT / 'final-compile-receipts.json', [compiled])

audit, output = run('audit', ['/opt/lean/bin/lean', '-DwarningAsError=true', 'AuditWPhysicalFamilyW.lean'])
reports = re.findall(r"'([^']+)' depends on axioms: \[([\s\S]*?)\]", output)
assert len(reports) == 1, len(reports)
normalized = []
for declaration, body in reports:
    axioms = {value.strip().split('.{', 1)[0] for value in body.split(',')}
    assert axioms == {'propext', 'Classical.choice', 'Quot.sound'}, (declaration, axioms)
    normalized.append({'declaration': declaration, 'axioms': sorted(axioms)})
edges = [line for line in output.splitlines() if line.startswith('DIRECT_EDGE|')]
assert edges
write(ROOT / 'direct-dependency-edges.json', edges)
audit.update({'axiom_reports': normalized, 'direct_edges': len(edges)})
write(ROOT / 'audit-receipt.json', audit)

kernel, _ = run(NAME + '.kernel', ['/opt/lean/bin/leanchecker', '--verbose', 'ImbalancedChen.' + NAME])
kernel.update({'module': 'ImbalancedChen.' + NAME,
               'olean_sha256': sha(ROOT / 'lib/ImbalancedChen' / (NAME + '.olean'))})
write(ROOT / 'kernel-receipt.json', [kernel])

resolution, output = run('resolution', ['/opt/lean/bin/lean', '--deps', 'ResolveWPhysicalFamilyWImports.lean'])
print('RESOLVER_OUTPUT ' + json.dumps(output), flush=True)
print('STRICT_AUDIT_KERNEL_PASS', flush=True)

geometry, _ = run('P5OriginalWWholeAtomGeometry.current-kernel',
    ['/opt/lean/bin/leanchecker', '--verbose', 'ImbalancedChen.P5OriginalWWholeAtomGeometry'])
geometry.update({'scope': 'Reused unchanged Geometry checked once against C5 refreshed LogPrime; no old module rebuilt.',
 'object_sha256': sha(ROOT / 'lib/ImbalancedChen/P5OriginalWWholeAtomGeometry.olean'),
 'LogPrimeBoxMesh_object_sha256': sha(ROOT / 'lib/ImbalancedChen/LogPrimeBoxMesh.olean')})
assert geometry['object_sha256'] == '538a781d608444c7749ffdaf57745e9fbf23474fdcd6da56eec9762add2783da'
assert geometry['LogPrimeBoxMesh_object_sha256'] == '9e73c5540abaf6fe58d548dd9cbef08ad8d4d1bc4a943bde85a45cbfe8f1153e'
write(ROOT / 'evidence/geometry-current-kernel.json', geometry)
print('GEOMETRY_CURRENT_KERNEL_PASS', flush=True)
