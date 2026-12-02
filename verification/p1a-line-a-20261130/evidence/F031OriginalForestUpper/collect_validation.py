"""Collect exact accepted module evidence; never infer acceptance from an olean."""
import base64
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path('/workspace/p1a-f031-forest-upper-20261202')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

records = []
for name in sys.argv[1:]:
    validation = json.loads((ROOT/(name+'.validation.json')).read_text())
    source = (ROOT/'src/ImbalancedChen'/(name+'.lean')).read_bytes()
    obj = (ROOT/'lib/ImbalancedChen'/(name+'.olean')).read_bytes()
    assert validation['source_sha256'] == sha(source), name
    assert validation['olean_sha256'] == sha(obj), name
    assert validation['normal']['exit_code'] == 0, name
    assert validation['kernel']['exit_code'] == 0, name
    logs = {}
    for phase in ('normal', 'kernel'):
        data = Path(validation[phase]['log']).read_bytes()
        assert validation[phase]['log_sha256'] == sha(data), (name, phase)
        logs[phase] = data.decode()
    audits = []
    for declaration, body in re.findall(
            r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", logs['normal'], re.S):
        axioms = sorted(set(x.strip() for x in body.split(',') if x.strip()))
        assert set(axioms) <= ALLOWED, (declaration, axioms)
        audits.append({'declaration': declaration, 'axioms': axioms})
    for declaration in re.findall(r"'([^']+)' does not depend on any axioms", logs['normal']):
        audits.append({'declaration': declaration, 'axioms': []})
    expected = len(re.findall(rb'^#print axioms ', source, re.M))
    assert len(audits) == expected, (name, expected, len(audits))
    assert expected or name.endswith('Data'), name
    records.append({'module': name, 'validation': validation,
                    'axiom_reports': audits, 'logs': logs, 'accepted': True})

report = {'source_commit': 'de87ba29ee434c60d25ccca485e742a13ec88b53',
          'new_closed_formulas': 0, 'formula': 'F031', 'root_state': 'OPEN',
          'context': json.loads((ROOT/'CONTEXT.json').read_text()),
          'modules': records}
raw = (json.dumps(report, indent=2)+'\n').encode()
packed = gzip.compress(raw, mtime=0)
(ROOT/'F031_FOREST_UPPER_VALIDATION.json').write_bytes(raw)
(ROOT/'F031_FOREST_UPPER_VALIDATION.json.gz').write_bytes(packed)
summary = {k:v for k,v in report.items() if k != 'modules'}
summary['modules'] = [{k:v for k,v in row.items() if k != 'logs'} for row in records]
summary['full_evidence_sha256'] = sha(raw)
summary['full_evidence_gzip_sha256'] = sha(packed)
(ROOT/'VALIDATION_SUMMARY.json').write_text(json.dumps(summary, indent=2)+'\n')
print(json.dumps({'modules':len(records), 'raw_bytes':len(raw), 'gzip_bytes':len(packed),
                  'raw_sha256':sha(raw), 'gzip_sha256':sha(packed)}))
