"""Import exact P2 evidence and verify all recorded local source/log hashes."""
import base64
import hashlib
import io
import json
import sys
import tarfile
from pathlib import Path

attempt = sys.argv[1]
root = Path(__file__).resolve().parent / 'evidence'
directory = root / attempt
response = json.loads((directory / 'output_response.json').read_text())
value = json.loads(next(x['text'] for x in response['content'] if x['type'] == 'text'))
output = value['output']
bundle_line = None
for line in output.splitlines():
    try:
        item = json.loads(line)
        if 'bundle_b64' in item:
            bundle_line = line
            bundle = base64.b64decode(item['bundle_b64'], validate=True)
    except (ValueError, TypeError):
        pass
assert bundle_line is not None, 'missing artifact bundle'
with tarfile.open(fileobj=io.BytesIO(bundle), mode='r:gz') as tar:
    tar.extractall(root, filter='data')
(directory / 'job_output.log').write_text(output.replace(bundle_line, '[evidence bundle imported]'))
(directory / 'bundle_sha256.txt').write_text(hashlib.sha256(bundle).hexdigest() + '\n')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


receipt = json.loads((directory / 'receipt.json').read_text())
checks = []
for field, name in [('input_config_sha256', 'input_config.json'), ('verifier_sha256', 'verifier.py')]:
    if field in receipt:
        path = directory / name
        assert sha(path) == receipt[field], path
        checks.append({'path': str(path), 'sha256': sha(path), 'matches': True})
for stage in receipt['stages']:
    path = directory / Path(stage['log']).name
    assert path.is_file() and sha(path) == stage['log_sha256'], path
    checks.append({'path': str(path), 'sha256': sha(path), 'matches': True})
for module, source in receipt.get('sources', {}).items():
    path = directory / 'sources' / Path(*module.split('.')).with_suffix('.lean')
    assert path.is_file() and sha(path) == source['source_sha256'], path
    checks.append({'path': str(path), 'sha256': sha(path), 'matches': True})
report = {'status': receipt['status'], 'attempt': attempt, 'artifact_checks': checks}
(directory / 'local_integrity.json').write_text(json.dumps(report, indent=2) + '\n')
# Preserve the raw MCP response together with imported evidence.
print(json.dumps({'status': receipt['status'], 'attempt': attempt,
                  'error': receipt.get('error'), 'checks': len(checks),
                  'axiom_declarations': len(receipt.get('axioms', {}))}, ensure_ascii=False))
