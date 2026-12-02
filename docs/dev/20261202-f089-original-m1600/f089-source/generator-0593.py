from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import time
B = Path(__file__).resolve().parent
P = 1 << 160
DEGREE = 32
PIECES = 4
LOG_TERMS = 256
SOURCES = ('record-0026.json', 'record-0451.json')

def ceildiv(a, b):
    assert b > 0
    return -(-a // b)

class V:
    __slots__ = ('lo', 'hi')

    def __init__(self, value=0, hi=None, raw=False):
        if raw:
            self.lo, self.hi = (int(value), int(hi))
        else:
            x = F(value)
            self.lo = x.numerator * P // x.denominator
            self.hi = ceildiv(x.numerator * P, x.denominator)
        assert self.lo <= self.hi

    @staticmethod
    def co(value):
        return value if isinstance(value, V) else V(value)

    def __add__(self, other):
        other = self.co(other)
        return V(self.lo + other.lo, self.hi + other.hi, True)
    __radd__ = __add__

    def __neg__(self):
        return V(-self.hi, -self.lo, True)

    def __sub__(self, other):
        return self + -self.co(other)

    def __rsub__(self, other):
        return self.co(other) + -self

    def __mul__(self, other):
        other = self.co(other)
        ends = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return V(min(ends) // P, ceildiv(max(ends), P), True)
    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, V):
            assert other.lo > 0
            return self * V(P * P // other.hi, ceildiv(P * P, other.lo), True)
        other = F(other)
        assert other != 0
        if other < 0:
            return -self / -other
        return V(self.lo * other.denominator // other.numerator, ceildiv(self.hi * other.denominator, other.numerator), True)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        ans = V(1)
        for _ in range(n):
            ans = ans * self
        return ans

    def radius_add(self, error):
        e = V(error).hi
        assert e >= 0
        return V(self.lo - e, self.hi + e, True)

    def abs_upper(self):
        return F(max(abs(self.lo), abs(self.hi)), P)

    def record(self):
        return {'lower_numerator': str(self.lo), 'upper_numerator': str(self.hi), 'denominator': str(P), 'width_display': float(F(self.hi - self.lo, P))}

@lru_cache(None)
def unit_log(x):
    x = F(x)
    assert 1 <= x <= 2
    z = V(1 - 1 / x)
    power, total = (z, V(0))
    for k in range(1, LOG_TERMS + 1):
        total += power / k
        power *= z
    remainder = F(power.hi, P) / ((LOG_TERMS + 1) * (1 - F(z.hi, P)))
    return V(total.lo, total.hi + V(remainder).hi, True)

@lru_cache(None)
def ln(x):
    x = F(x)
    assert x > 0
    if x < 1:
        return -ln(1 / x)
    k = 0
    while x > 2:
        x /= 2
        k += 1
    return unit_log(x) + k * unit_log(F(2))
STATS = {'primitive_integrals': 0, 'series_panels': 0, 'max_log_ratio': F(0), 'max_denominator_ratio': F(0), 'largest_analytic_remainder': F(0)}

@lru_cache(None)
def log_affine_integral(left, right, terms, denominators):
    left, right = (F(left), F(right))
    assert left <= right
    if left == right:
        return V(0)
    STATS['primitive_integrals'] += 1
    answer = V(0)
    step = (right - left) / PIECES
    for j in range(PIECES):
        l, r = (left + j * step, left + (j + 1) * step)
        center, half = ((l + r) / 2, (r - l) / 2)
        coeff = [V(0) for _ in range(DEGREE + 1)]
        log_error = F(0)
        poly_norm = F(0)
        for multiplicity, a, b in terms:
            a, b, multiplicity = (F(a), F(b), F(multiplicity))
            v = a + b * center
            ratio = b * half / v
            assert a + b * l > 0 and a + b * r > 0 and (abs(ratio) < 1)
            STATS['max_log_ratio'] = max(STATS['max_log_ratio'], abs(ratio))
            logv = ln(v)
            coeff[0] += multiplicity * logv
            power = V(ratio)
            for k in range(1, DEGREE + 1):
                coeff[k] += multiplicity * (-1) ** (k + 1) * power / k
                power *= ratio
            ar = abs(ratio)
            log_error += abs(multiplicity) * ar ** (DEGREE + 1) / ((DEGREE + 1) * (1 - ar))
            poly_norm += abs(multiplicity) * (logv.abs_upper() + ar / (1 - ar))
        for c, d in denominators:
            c, d = (F(c), F(d))
            v = c + d * center
            ratio = d * half / v
            assert c + d * l > 0 and c + d * r > 0 and (abs(ratio) < 1)
            ar = abs(ratio)
            STATS['max_denominator_ratio'] = max(STATS['max_denominator_ratio'], ar)
            reciprocal = [V(1)]
            for k in range(1, DEGREE + 1):
                reciprocal.append(reciprocal[-1] * -ratio)
            total = V(0)
            for i in range(DEGREE + 1):
                for k in range(i % 2, DEGREE + 1, 2):
                    total += 2 * coeff[i] * reciprocal[k] / (i + k + 1)
            total *= half / v
            error = 2 * half / v * (log_error / (1 - ar) + poly_norm * ar ** (DEGREE + 1) / (1 - ar))
            STATS['largest_analytic_remainder'] = max(STATS['largest_analytic_remainder'], error)
            answer += total.radius_add(error)
        STATS['series_panels'] += 1
    return answer
U = ((F(0), F(1)),)
G = ((F(0), F(1)), (F(1), F(-1)))

def integ(left, right, terms, denominators=G):
    terms = tuple((tuple(map(F, t)) for t in terms))
    return log_affine_integral(F(left), F(right), terms, denominators)

def ordinary(parameters, kappa):
    s, s0, p1, p2, p3 = map(F, parameters)
    a0, a1, a2, a3, b = (1 / s0, 1 / p1, 1 / p2, 1 / p3, 1 / s)
    assert 2 < s < p3 < p2 < p1 < s0 <= 5
    assert a0 < (1 - a2) / 2 < F(1, 3) < a2 < F(1, 2)
    assert s0 * (1 - b) > 2
    corr = lambda t: integ(2, t - 1, ((1, -1, 1),), U)
    baseline = 4 * corr(s0) + corr(p1)
    negative = sum((integ(a0, top, ((1, s0 - 1, -s0),)) for top in (b, a2, a3)), V(0))

    def triangle(top, left=None, right=None):
        return integ(a0 if left is None else left, top if right is None else right, ((1, top, 0), (1, 1, -2), (-1, 0, 1), (-1, 1 - top, -1)))

    def rectangle(low, high):
        return integ(a0, a1, ((1, high / low, 0), (1, 1 - low, -1), (-1, 1 - high, -1)))
    pairs = triangle(a2) + rectangle(a2, a3) + triangle(a1) + rectangle(a1, a2)
    corner = (1 - a2) / 2
    bad = integ(corner, F(1, 3), ((1, a2, 0), (1, 0, 1), (-1, 1, -2), (-1, 1 - a2, -1)))
    bad += triangle(a2, F(1, 3), a2)
    bad_mass = integ(corner, F(1, 3), ((1, a2, 0), (-1, 1, -2)), U)
    bad_mass += integ(F(1, 3), a2, ((1, a2, 0), (-1, 0, 1)), U)
    omega = F(70893, 125000)
    repair = kappa * omega * s0 / 4 * bad_mass
    l01, l12, l23, l3b = map(ln, (s0 / p1, p1 / p2, p2 / p3, p3 / s))
    minima = {9: 2 * p3 - 3, 10: 2 * p2 - 2 - p2 / s, 11: 2 * p3 - p3 / p2 - 2, 12: 2 * p1 - 2 - p1 / s, 13: 2 * p2 - p2 / p1 - 1 - p2 / s, 14: 2 * s - s / p1 - 2, 15: 2 * p3 - p3 / p2 - 1 - p3 / s}
    caps = {i: max(omega, 1 / max(F(1), value)) for i, value in minima.items()}
    masses = {9: (p1 + p3) * ln(p1 / p3) - 2 * (p1 - p3), 10: (p1 - p2 * (1 + l12)) * ln(p2 / s), 11: l12 * (p2 * (l23 - 1) + p3), 12: (s0 - p1 * (1 + l01)) * l3b, 13: l01 * (p1 - p2) * ln(p2 / s), 14: l01 * (p2 * (ln(p2 / s) - 1) + s), 15: l12 * (p2 - p3) * l3b}
    masses = {i: caps[i] * value for i, value in masses.items()}
    masses.update({16: p2 * l23 ** 4 / 24, 17: p2 * l23 ** 3 * l3b / 6, 18: p3 * l23 ** 2 * l3b ** 2 / 4, 19: p3 * l12 * l3b ** 3 / 6, 20: p3 * l23 * l3b ** 4 / 24 + p2 * l3b ** 4 / 24, 21: p3 * l3b ** 6 / 720 + p3 * l3b ** 5 / 120})
    switched = kappa / 4 * sum(masses.values(), V(0))
    base = (-baseline + negative - pairs + bad - repair - switched) / 5
    return ({'baseline_excess': baseline, 'negative_ordinary': negative, 'all_pair_ordinary': pairs, 'removed_bad5_ordinary': bad, 'bad5_positive_replacement': repair, 'switched_cost': switched, 'base_seed': base}, masses, minima, caps)

def contained(value, saved, label):
    scale = int(saved['denominator'])
    assert value.lo * scale >= int(saved['lower_numerator']) * P, ('lower', label)
    assert value.hi * scale <= int(saved['upper_numerator']) * P, ('upper', label)

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def main():
    out = Path(__file__).with_suffix('.json')
    assert not out.exists(), out
    start = time.monotonic()
    rows = []
    component_checks = mass_checks = 0
    for name in SOURCES:
        source = json.loads((B / name).read_text(encoding='utf-8'))
        scale = int(source['Q'])
        for i, action in enumerate(source['actions']):
            components, masses, minima, caps = ordinary(action['parameters'], F(source['K']))
            saved_components = action['ordinary_components']
            for key, value in components.items():
                if key != 'base_seed':
                    contained(value, saved_components[key], (name, i, key))
                    component_checks += 1
            for key, value in masses.items():
                contained(value, saved_components['mass_upper_9_to_21'][str(key)], (name, i, key))
                mass_checks += 1
            assert {str(k): str(v) for k, v in minima.items()} == saved_components['omega_argument_lower']
            assert {str(k): str(v) for k, v in caps.items()} == saved_components['omega_caps']
            if 'coarse_base_lower_numerator' in action:
                lower, upper = (action['coarse_base_lower_numerator'], action['coarse_base_upper_numerator'])
            else:
                lower, upper = (action['base_lower_numerator'], action['base_upper_numerator'])
            contained(components['base_seed'], {'lower_numerator': lower, 'upper_numerator': upper, 'denominator': scale}, (name, i, 'ordinary base'))
            rows.append({'source': name, 'action': i, 'parameters': action['parameters'], 'K_anchor': source['K'], 'ordinary_base': components['base_seed'].record(), 'all_components_contained': True, 'all_13_masses_contained': True})
        print(json.dumps({'bank': name, 'actions_checked': len(source['actions']), 'elapsed_seconds_display': time.monotonic() - start}), flush=True)
    assert len(rows) == 36 and component_checks == 216 and (mass_checks == 468)
    bindings = [*SOURCES, Path(__file__).name, Path(__file__).with_suffix('.txt').name, 'generator-0027.py', 'generator-0010.py']
    report = {'status': 'ALL_36_W2_ORDINARY_BASES_AND_COST_MASSES_ENCLOSED_BY_INDEPENDENT_AFFINE_SERIES', 'date': '2026-10-10', 'arithmetic': '160-bit outward integer intervals; exact rational parameters and remainders', 'method': 'Centered log-affine and reciprocal polynomial products; exact even-moment integration; explicit uniform product-tail remainder; independent positive logarithm series.', 'no_project_imports': True, 'degree': DEGREE, 'panels_per_integral': PIECES, 'log_terms': LOG_TERMS, 'action_count': len(rows), 'component_checks': component_checks, 'mass_checks': mass_checks, 'base_two_sided_checks': len(rows), 'stats': {k: str(v) if isinstance(v, F) else v for k, v in STATS.items()}, 'rows': rows, 'scope_limits': ['Only the ordinary W2 base and closed-form switched mass inputs are recomputed.', 'Expanded variable-kernel saving and its geometry are not recomputed or added to the coarse baseline.', 'Feedback weights, table iterations and analytic W2 licensing remain separate inputs.', 'No current selected constant, table, main manuscript or old file is changed.', 'Closed-form mass identities are read and compared; not all multivariable source integrals are independently integrated.'], 'new_gain_adopted': False, 'full_numerical_replay': False, 'bindings_sha256': {n: digest(B / n) for n in bindings}, 'elapsed_seconds_display': time.monotonic() - start}
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'output': out.name, 'actions': len(rows), 'components': component_checks, 'masses': mass_checks, 'seconds': time.monotonic() - start}), flush=True)
if __name__ == '__main__':
    main()
