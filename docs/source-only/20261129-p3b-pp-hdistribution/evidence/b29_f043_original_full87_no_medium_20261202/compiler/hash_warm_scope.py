"""Hash each rendered kernel type and proof value, without saving the expressions."""
import hashlib
import json
import sys
from pathlib import Path

out = {}
for raw in sys.stdin.buffer:
    if not raw.startswith(b'WARM_EXPR\t'):
        print(raw.decode(errors='replace').rstrip(), file=sys.stderr)
        continue
    _, module, name, type_value, proof_value = raw.rstrip(b'\n').split(b'\t', 4)
    assert name.decode() not in out
    out[name.decode()] = {'module': module.decode(),
                          'type_sha256': hashlib.sha256(type_value).hexdigest(),
                          'proof_value_sha256': hashlib.sha256(proof_value).hexdigest()}
expected = {row.split('\t', 1)[1] for row in Path(sys.argv[1]).read_text().splitlines()}
assert out.keys() == expected, f'{len(out)} / {len(expected)} rendered declarations'
print(json.dumps(out, indent=2, sort_keys=True))
