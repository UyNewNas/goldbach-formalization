from fractions import Fraction as F
from pathlib import Path
from collections import deque
import itertools
import importlib.util
import argparse
import hashlib
import gzip
import json
import time
B = Path(__file__).resolve().parent
STEM = Path(__file__).stem

def module(name, file):
    spec = importlib.util.spec_from_file_location(name, B / file)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value
N = module('independent_interval_log', 'generator-0593.py')
D = module('independent_chord', 'generator-0580.py')
V, P = (N.V, N.P)
NU, LIMIT = (F(249, 448), F(153, 256))
MASKS = (1, 2, 3, 7, 5, 6)
START = time.monotonic()

def ceildiv(a, b):
    return -(-a // b)

def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

class Table:

    def __init__(self, mesh):
        self.mesh = mesh
        self.maximum = 32
        self.Q = D.P
        self.rows = [[0] * (2 * mesh + 1), [0] * (2 * mesh + 1), [D.P] * (2 * mesh + 1), [D.P] * (2 * mesh + 1)]
        stream = D.ChordStream(mesh)
        for i in range(2 * mesh + 1, 32 * mesh + 1):
            for row, value in zip(self.rows, stream.step(i)):
                row.append(value)
            if i % (8 * mesh) == 0:
                print(json.dumps({'stage': 'independent_table', 's': i // mesh, 'seconds': time.monotonic() - START}), flush=True)
        self.curve_error = ceildiv(self.Q, 8 * mesh * mesh)

    def numerator(self, s, upper=False):
        assert 2 <= s <= self.maximum, s
        j, r = divmod(s.numerator * self.mesh, s.denominator)
        lo, hi = self.rows[2:4] if upper else self.rows[0:2]
        if r:
            den = s.denominator
            low = ((den - r) * lo[j] + r * lo[j + 1]) // den
            high = ceildiv((den - r) * hi[j] + r * hi[j + 1], den)
            if upper:
                low -= self.curve_error
            else:
                high += self.curve_error
        else:
            low, high = (lo[j], hi[j])
        scale = P // self.Q
        return V(low * scale, high * scale, True)

    def upper(self, s):
        assert 1 <= s <= self.maximum, s
        return V(1 / s) if s <= 3 else self.numerator(s, True) / s

    def lower(self, s):
        return V(0) if s <= 2 else self.numerator(s) / s

def histories(w, mesh, depth):
    points = [F(1, mesh)]
    while points[-1] < w:
        points.append(min(w, points[-1] + F(1, mesh)))
    bins = list(zip(points, points[1:]))
    retained = []
    pending = deque(((x, y, i == j, depth) for i, x in enumerate(bins) for j, y in enumerate(bins[:i + 1])))
    visited = discarded = 0
    while pending:
        x, y, diagonal, d = pending.popleft()
        visited += 1
        if x[0] + 3 * y[0] >= NU:
            discarded += 1
            continue
        if x[1] + 3 * y[1] < NU:
            assert 2 * x[1] < NU and (x == y if diagonal else x[0] >= y[1])
            retained.append(((x, y), diagonal))
            continue
        if not d:
            discarded += 1
            continue
        if diagonal:
            assert x == y
            m = sum(x) / 2
            a = (x[0], m)
            c = (m, x[1])
            pending.extend(((a, a, True, d - 1), (c, a, False, d - 1), (c, c, True, d - 1)))
        elif x[1] - x[0] >= y[1] - y[0]:
            m = sum(x) / 2
            pending.extend((((x[0], m), y, False, d - 1), ((m, x[1]), y, False, d - 1)))
        else:
            m = sum(y) / 2
            pending.extend(((x, (y[0], m), False, d - 1), (x, (m, y[1]), False, d - 1)))
    assert len(retained) == len(set(retained))
    return (sorted(retained), {'visited_history_nodes': visited, 'discarded_history_nodes': discarded, 'grid_bins': len(bins), 'last_bin': [str(x) for x in bins[-1]]})

def moments(box):
    mass = V(4)
    centers = []
    variance = []
    error = []
    for lo, hi in box:
        log = N.ln(hi / lo)
        mean = V(hi - lo) / log
        second = V((hi * hi - lo * lo) / 2) / log
        c = (mean.lo + mean.hi) // 2
        centers.append(F(c, P))
        assert lo < centers[-1] < hi
        variance.append(F((second - mean * mean).hi, P))
        error.append(F(max(c - mean.lo, mean.hi - c), P))
        assert variance[-1] >= 0
        mass *= log
    return (mass, centers, variance, error)

def families():
    out = []
    for mask in MASKS:
        x, y, r = (int(bool(mask & 1 << j)) for j in range(3))
        out.append(((F(1, 2), F(x, 2), F(y, 2), F(r, 2)), (F(57, 64), -F(3 * x, 2), -F(3 * y, 2), -F(3 * r, 2))))
    out.append(((LIMIT, F(0), F(0), -F(3, 8)),))
    return out
GROUPS = families()

def value(p, x, y, r):
    return p[0] + p[1] * x + p[2] * y + p[3] * r

def add_root(cuts, a, b, top):
    if b:
        root = -a / b
        if 0 < root < top:
            cuts.add(root)

def merge_piece(out, left, right, p):
    if out and out[-1][1] == left and (out[-1][2] == p):
        out[-1] = (out[-1][0], right, p)
    else:
        out.append((left, right, p))

def affine_arrangement(box, centers):
    top = box[1][0]
    corners = list(itertools.product(*box))
    cuts = {F(0), top}
    flat = []
    for group in GROUPS:
        for p in group:
            tests = [(value(p, x, y, 0) - NU, p[3]) for x, y in corners]
            for q in group:
                if q == p:
                    continue
                tests.extend(((value(q, x, y, 0) - value(p, x, y, 0), q[3] - p[3]) for x, y in corners))
            for a, b in tests:
                add_root(cuts, a, b, top)
            flat.append((p, tests, value(p, *centers, 0)))
    for p, q in itertools.combinations(flat, 2):
        add_root(cuts, p[2] - q[2], p[0][3] - q[0][3], top)
    answer = []
    cuts = sorted(cuts)
    for left, right in zip(cuts, cuts[1:]):
        mid = (left + right) / 2
        active = [p for p, tests, c in flat if all((a + b * mid >= 0 for a, b in tests)) and min((value(p, x, y, mid) for x, y in corners)) > NU]
        if active:
            p = max(active, key=lambda p: value(p, *centers, mid))
            merge_piece(answer, left, right, p)
    return answer

def constant_arrangement(box):
    top = box[1][0]
    cuts = {F(0), top}
    groups = []
    for group in GROUPS:
        lines = []
        for p in group:
            a = min((value(p, x, y, 0) for x, y in itertools.product(*box)))
            lines.append((a, p[3]))
        groups.append(lines)
    flat = [p for group in groups for p in group]
    for a, b in flat:
        add_root(cuts, a - NU, b, top)
    for p, q in itertools.combinations(flat, 2):
        add_root(cuts, p[0] - q[0], p[1] - q[1], top)
    answer = []
    cuts = sorted(cuts)
    for left, right in zip(cuts, cuts[1:]):
        mid = (left + right) / 2
        lows = [min(group, key=lambda p: p[0] + p[1] * mid) for group in groups]
        p = max(lows, key=lambda p: p[0] + p[1] * mid)
        if p[0] + p[1] * mid > NU:
            merge_piece(answer, left, right, p)
    return answer

def integral(tab, d, b, left, right):
    assert d > 0 and 0 < left < right
    return (tab.numerator(d / left + b) - tab.numerator(d / right + b)) / d

def curvature_primitive(tab, s, b):
    f = tab.upper(s)
    derivative = (tab.lower(s - 1) - f) / s
    u = s - b + 1
    return derivative * (u * u) - f * (2 * u) + tab.numerator(s + 1) * 2

def curvature(tab, dlo, dhi, b, left, right):
    cuts = {left, right}
    for d in (dlo, dhi):
        r = d / (4 - b)
        if left < r < right:
            cuts.add(r)
    total = 0
    cuts = sorted(cuts)
    for a, c in zip(cuts, cuts[1:]):
        r = (a + c) / 2
        if dlo / r + b - 1 < 3 < dhi / r + b - 1:
            part = V(F(2, 3) * (1 / a ** 3 - 1 / c ** 3))
        else:
            part = (curvature_primitive(tab, dlo / a + b - 1, b) - curvature_primitive(tab, dlo / c + b - 1, b)) / dlo ** 3
        total += max(0, part.hi)
    return V(0, total, True)

def affine_lower(tab, box, mom, left, right, p):
    a, cx, cy, b = p
    mass, means, var, errors = mom
    c = (cx - 1, cy - 1)
    ds = [a + c[0] * x + c[1] * y for x, y in itertools.product(*box)]
    dlo, dhi = (min(ds), max(ds))
    left = max(left, (NU - box[0][0] - box[1][0]) / tab.maximum, dhi / (tab.maximum - b))
    if left >= right:
        return 0
    assert (NU - box[0][1] - box[1][1]) / right - 1 > 1
    mean_old = NU - sum(means)
    mean_new = a + sum((x * y for x, y in zip(c, means)))
    raw = integral(tab, mean_old, F(0), left, right) - integral(tab, mean_new, b, left, right)
    penalty = curvature(tab, dlo, dhi, b, left, right) * sum((x * x * v / 2 for x, v in zip(c, var)))
    shift = V(sum(((1 + abs(x)) * e for x, e in zip(c, errors)))) * ((1 / left ** 2 - 1 / right ** 2) / 2)
    return max(0, ((raw - penalty - shift) * mass).lo)

def constant_lower(tab, box, mom, left, right, p):
    a, b = p
    slo = box[0][0] + box[1][0]
    left = max(left, (NU - slo) / tab.maximum, (a - slo) / (tab.maximum - b))
    if left >= right:
        return 0
    gap = integral(tab, NU - slo, F(0), left, right) - integral(tab, a - slo, b, left, right)
    return max(0, (gap * mom[0]).lo)

def hybrid(tab, box):
    mom = moments(box)
    ap = affine_arrangement(box, mom[1])
    cp = constant_arrangement(box)
    cuts = sorted({F(0), box[1][0]} | {x for l, r, p in ap + cp for x in (l, r)})
    total = 0
    parts = 0
    for left, right in zip(cuts, cuts[1:]):
        mid = (left + right) / 2
        aa = [p for l, r, p in ap if l < mid < r]
        cc = [p for l, r, p in cp if l < mid < r]
        assert len(aa) <= 1 and len(cc) <= 1
        one = affine_lower(tab, box, mom, left, right, aa[0]) if aa else 0
        two = constant_lower(tab, box, mom, left, right, cc[0]) if cc else 0
        total += max(one, two)
        parts += int(bool(aa or cc))
    return (total, parts)

def strip(tab, box):
    (c, d), (a, b) = box
    assert c >= b > a > 0
    cap = NU
    for group in GROUPS:
        low = min((value(p, x, y, r) for p in group for x, y, r in itertools.product(box[0], box[1], box[1])))
        cap = max(cap, low)
    if cap <= NU:
        return 0
    old = (NU - c - 2 * a) / a
    new = (cap - c - 2 * a) / a
    assert 1 < old <= new
    if new > tab.maximum:
        return 0
    mass = 4 * N.ln(d / c) * (N.ln(b / a) / a - V(1 / a) + V(1 / b))
    assert mass.lo > 0
    return max(0, ((tab.upper(old) - tab.upper(new)) * mass).lo)

def run(mesh, table_mesh, limit, output):
    target = B / output
    assert not target.exists()
    table = Table(table_mesh)
    out = []
    for w in (F(19, 125), F(417, 5000)):
        tag = f'{w.numerator}-{w.denominator}'
        saved_path = B / f'third-hybrid-independent-{tag}-m1600-20261009.json'
        saved = json.loads(saved_path.read_text())
        witness_path = B / saved['witness_file']
        assert sha(witness_path) == saved['witness_sha256']
        witness = json.loads(gzip.decompress(witness_path.read_bytes()))
        old = {((tuple(map(F, row[0][0])), tuple(map(F, row[0][1]))), row[1]): row for row in witness['rows']}
        cells, geometry = histories(w, mesh, 8)
        if mesh == 1600:
            assert set(cells) == set(old) and len(cells) == saved['retained_outer_boxes']
        total = main_total = strip_total = diag_total = parts = below = 0
        stream = hashlib.sha256()
        chosen = cells if not limit else cells[:limit]
        for index, (box, diag) in enumerate(chosen, 1):
            main, nparts = hybrid(table, box)
            parts += nparts
            if diag:
                main //= 2
                strip_floor = 0
                diag_total += main
            else:
                strip_floor = strip(table, box)
            total += main + strip_floor
            main_total += main
            strip_total += strip_floor
            if mesh == 1600:
                row = old[box, diag]
                below += int((main + strip_floor) * (1 << 112) < int(row[4]) * P)
            stream.update((str(box) + f',{diag},{main},{strip_floor}\n').encode())
            if index % 2000 == 0:
                print(json.dumps({'cutoff': str(w), 'boxes': index, 'of': len(chosen), 'lower': float(F(total, P)), 'seconds': time.monotonic() - START}), flush=True)
        old_total = F(saved['independent_lower'])
        out.append({'cutoff': str(w), 'geometry': geometry, 'retained_outer_boxes': len(cells), 'evaluated_outer_boxes': len(chosen), 'positive_pieces': parts, 'new_lower_exact': str(F(total, P)), 'saved_lower_exact': str(old_total), 'covers_saved_lower': F(total, P) >= old_total, 'full_saved_history_cell_set_matched': mesh == 1600, 'main_exact': str(F(main_total, P)), 'ordering_strip_exact': str(F(strip_total, P)), 'diagonal_included_in_main_exact': str(F(diag_total, P)), 'new_boxes_below_saved_floor': below, 'stream_sha256': stream.hexdigest()})
    full = mesh == 1600 and limit == 0
    covers = full and all((x['covers_saved_lower'] for x in out))
    names = [Path(__file__).name, STEM + '.txt', 'generator-0593.py', 'record-0594.json', 'generator-0580.py', 'record-0579.json', 'record-0778.json', 'record-0776.json', 'record-0777.json', 'third-hybrid-independent-19-125-m1600-20261009.witness.json.gz', 'third-hybrid-independent-417-5000-m1600-20261009.witness.json.gz', 'lower-start-jensen-slice.tex', 'lower-start-jensen-independent-review.tex', 'lower-start-jensen-boundary-coverage.tex', 'lower-start-L1-L2-joint-policy.tex']
    result = {'status': 'PASS_SECOND_ENGINE_M1600_GEOMETRY_AND_LOWER_TOTALS' if covers else 'COMPLETE_NEW_LOWER_BELOW_TARGET' if full else 'PILOT_ONLY_NOT_FULL_COVERAGE', 'mesh': mesh, 'table_mesh': table_mesh, 'table_bits': 128, 'outer_bits': 160, 'limit': limit, 'complete_both_domains': full, 'covers_both_saved_lower_bounds': covers, 'results': out, 'weighted_lower': str((F(out[0]['new_lower_exact']) + 3 * F(out[1]['new_lower_exact'])) / 4), 'old_geometry_or_numeric_implementation_imported': False, 'prior_independent_arithmetic_primitives_reused': True, 'new_gain_adopted': False, 'bindings_sha256': {n: sha(B / n) for n in names}, 'seconds': time.monotonic() - START}
    with target.open('x', encoding='utf-8') as f:
        json.dump(result, f, indent=2)
        f.write('\n')
    print(json.dumps({'output': output, 'status': result['status'], 'seconds': result['seconds']}), flush=True)
if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--mesh', type=int, default=1600)
    p.add_argument('--table-mesh', type=int, default=262144)
    p.add_argument('--limit', type=int, default=0)
    p.add_argument('--output', default=STEM + '.json')
    args = p.parse_args()
    run(args.mesh, args.table_mesh, args.limit, args.output)
