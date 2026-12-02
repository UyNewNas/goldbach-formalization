from fractions import Fraction as F
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import time
B = Path(__file__).resolve().parent
STEM = 'numerical-lower-shared-sieve-chord-independent-20261011'
P = 1 << 128
Q = 1 << 112
SCALE = P // Q
TARGET = 'generator-0578.py'

def up(n, d):
    assert d > 0
    return -(-n // d)

def weights(j):
    den = 840 * j ** 7
    a = (((((420 * j - 140) * j + 70) * j - 42) * j + 28) * j - 20) * j
    b = (((((420 * j - 280) * j + 210) * j - 168) * j + 140) * j - 120) * j
    c = (((((840 * j - 420) * j + 280) * j - 210) * j + 168) * j - 140) * j
    assert min(a, b, c) > 0
    return (a * P // den, up((a + 15) * P, den), b * P // den, up((b + 105) * P, den), c * P // den, up((c + 120) * P, den))

class ChordStream:

    def __init__(self, n):
        self.n = n
        self.size = n + 2
        self.L0 = [0] * self.size
        self.L1 = [0] * self.size
        self.H0 = [P] * self.size
        self.H1 = [P] * self.size
        self.index = 2 * n

    def step(self, i):
        assert i == self.index + 1
        n, size = (self.n, self.size)
        j = i - n - 1
        a, b, c, d, l, h = weights(j)
        prev, old, nextold, now = ((i - 1) % size, j % size, (j + 1) % size, i % size)
        if i <= 4 * n:
            lo, hi = (self.L0[prev] + l, self.L1[prev] + h)
        else:
            err = up(P, 12 * n * j * (j - n))
            lo = self.L0[prev] + (self.H0[old] * a + self.H0[nextold] * c) // P - err
            lo = max(self.L0[prev], lo)
            hi = self.L1[prev] + up(self.H1[old] * b + self.H1[nextold] * d, P)
        if i > 3 * n:
            err = up(P, 12 * n * j * (j - n))
            hlo = self.H0[prev] + (self.L0[old] * a + self.L0[nextold] * c) // P
            hhi = self.H1[prev] + up(self.L1[old] * b + self.L1[nextold] * d, P) + err
        else:
            hlo = hhi = P
        assert 0 <= lo <= hi and P <= hlo <= hhi
        self.L0[now], self.L1[now], self.H0[now], self.H1[now] = (lo, hi, hlo, hhi)
        self.index = i
        return (lo, hi, hlo, hhi)

class SubjectStream:

    def __init__(self, n, maximum):
        self.n, self.maximum, self.size = (n, maximum, n + 2)
        self.L0, self.L1 = ([0] * (n + 2), [0] * (n + 2))
        self.H0, self.H1 = ([Q] * (n + 2), [Q] * (n + 2))
        self.errorL, self.errorH = (up(Q, 6 * n ** 3), up(Q, 12 * n ** 3))
        self.index = 2 * n

    def step(self, i):
        assert i == self.index + 1
        j, size = (i - self.n, self.size)
        p, u, v, t = ((i - 1) % size, (j - 1) % size, j % size, i % size)
        den = 2 * j * (j - 1)
        lo = max(self.L0[p], self.L0[p] + (self.H0[u] * j + self.H0[v] * (j - 1)) // den - self.errorL)
        hi = self.L1[p] + up(self.H1[u] * j + self.H1[v] * (j - 1), den) + self.errorL
        if i > 3 * self.n:
            hlo = max(self.H0[p], self.H0[p] + (self.L0[u] * j + self.L0[v] * (j - 1)) // den - self.errorH)
            hhi = self.H1[p] + up(self.L1[u] * j + self.L1[v] * (j - 1), den) + self.errorH
        else:
            hlo = hhi = Q
        self.L0[t], self.L1[t], self.H0[t], self.H1[t] = (lo, hi, hlo, hhi)
        self.index = i
        return (lo, hi, hlo, hhi)

def transcription_controls():
    spec = importlib.util.spec_from_file_location('frozen_subject_table', B / TARGET)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.Q == Q
    rows = []
    for n in (15, 64, 129):
        source = mod.OrdinarySieve(n, 6)
        stream = SubjectStream(n, 6)
        for i in range(2 * n + 1, 6 * n + 1):
            actual = stream.step(i)
            assert actual == (source.L0[i], source.L1[i], source.H0[i], source.H1[i])
        rows.append({'mesh': n, 'maximum': 6, 'four_node_tuples_checked': 4 * n})
    return rows

def run(mesh, output):
    started = time.perf_counter()
    assert mesh >= 64 and mesh % 4 == 0
    path = B / output
    assert not path.exists()
    controls = transcription_controls()
    oracle = ChordStream(mesh)
    profiles = [(mesh // 4, 32), (mesh // 2, 12), (mesh, 32)]
    targets = [SubjectStream(n, m) for n, m in profiles]
    results = []
    for n, m in profiles:
        results.append({'mesh': n, 'maximum': m, 'function_nodes_checked': 2 * (n + 1), 'initial_nodes_exact_by_definition': 2 * (n + 1), 'minimum_noninitial_containment_slack_Q128': None, 'integer_anchor_records': []})
    for i in range(2 * mesh + 1, 32 * mesh + 1):
        o = oracle.step(i)
        for target, rec in zip(targets, results):
            ratio = mesh // target.n
            if i % ratio or i > target.maximum * mesh:
                continue
            k = i // ratio
            s = target.step(k)
            slacks = (o[0] - s[0] * SCALE, s[1] * SCALE - o[1], o[2] - s[2] * SCALE, s[3] * SCALE - o[3])
            assert min(slacks) >= 0, (target.n, k, slacks)
            rec['function_nodes_checked'] += 2
            previous = rec['minimum_noninitial_containment_slack_Q128']
            rec['minimum_noninitial_containment_slack_Q128'] = min(slacks) if previous is None else min(previous, *slacks)
            if k % target.n == 0:
                rec['integer_anchor_records'].append({'s': k // target.n, 'independent_Q128': list(map(str, o)), 'subject_Q112': list(map(str, s))})
        if i % (4 * mesh) == 0:
            print(json.dumps({'reached_s': i // mesh, 'seconds': time.perf_counter() - started}), flush=True)
    for rec in results:
        n, m = (rec['mesh'], rec['maximum'])
        assert rec['function_nodes_checked'] == 2 * ((m - 1) * n + 1)
        rec['minimum_noninitial_containment_slack_Q128'] = str(rec['minimum_noninitial_containment_slack_Q128'])
        rec['all_nodes_contained'] = True
    refs = [Path(__file__).name, STEM + '.txt', TARGET, 'generator-0567.py', 'record-0566.json', 'record-0543.json', 'generator-0617.py', 'generator-0618.py', 'record-0470.json', 'record-0469.json', 'record-0778.json', 'record-0776.json', 'record-0777.json', 'generator-0576.py', 'record-0453.json', 'generator-0455.py', 'generator-0499.py', 'record-0498.json', 'generator-0794.py', 'record-0793.json', 'generator-0459.py', 'record-0458.json', 'record-0572.json', 'record-0544.json']
    out = {'status': 'PASS_FULL_ACTUAL_LOWER_SHARED_SIEVE_NODE_ENCLOSURES' if mesh == 262144 else 'PASS_SCALED_PILOT_ONLY', 'oracle_mesh': mesh, 'oracle_maximum': 32, 'oracle_bits': 128, 'subject_bits': 112, 'method': 'Sixth/seventh alternating exact chord weights; numerator curvature integral remainder; delay ring buffers', 'subject_transcription_controls': controls, 'profiles': results, 'total_function_nodes_checked': sum((r['function_nodes_checked'] for r in results)), 'oracle_project_backend_imports': False, 'subject_code_only_loaded_for_small_controls': True, 'high_dimensional_integrals_replayed': False, 'selected_K_c_b_changed': False, 'remaining_scope': ['Source query rules are proved in the report for arbitrary rational arguments.', 'No external sieve/distribution theorem or multidimensional geometry/total has been independently re-proved here.', 'Current I3 M1600 geometry remains a one-engine refined computation; this removes the shared delayed-table primitive, not that scope boundary.'], 'bindings_sha256': {f: hashlib.sha256((B / f).read_bytes()).hexdigest() for f in refs}, 'elapsed_seconds': time.perf_counter() - started}
    with path.open('x', encoding='utf-8') as f:
        json.dump(out, f, indent=2)
        f.write('\n')
    print(json.dumps({'status': out['status'], 'nodes': out['total_function_nodes_checked'], 'seconds': out['elapsed_seconds'], 'file': output}), flush=True)
if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--mesh', type=int, default=262144)
    p.add_argument('--output', default=STEM + '.json')
    a = p.parse_args()
    run(a.mesh, a.output)
