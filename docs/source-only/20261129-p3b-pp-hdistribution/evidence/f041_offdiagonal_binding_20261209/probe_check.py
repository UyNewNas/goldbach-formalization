#!/usr/bin/env python3
"""Bounded numerical cross-check of the native Gaussian probe normalization.

This is an mpmath diagnostic, not an interval certificate or a Lean proof.
It cannot accept F041, S05, an external input, or a spectral family.
"""

import argparse
import json
import platform
from pathlib import Path

import mpmath as mp


def probe_gamma(r, t):
    s = mp.mpf('0.5') - 1j * r
    return mp.pi * mp.power(2, 1j * r) * mp.gamma(s + 1j * t) * mp.gamma(s - 1j * t) / mp.gamma(1 - 1j * r)


def probe_bessel(r, t):
    # x = 2*pi*y; native radial factor is 2*sqrt(y)*K_it(2*pi*y).
    # The star on the physical seed fixes the exponent -i*r.
    f = lambda x: mp.power(x, -mp.mpf('0.5') - 1j * r) * mp.exp(-x) * mp.besselk(1j * t, x)
    return mp.sqrt(2 * mp.pi) * mp.quad(f, [0, mp.mpf('0.1'), 1, 4, mp.inf])


def probe_square(r, t):
    if r == 0:
        return mp.pi**4 / mp.cosh(mp.pi * t)**2
    return mp.pi**3 * mp.sinh(mp.pi * r) / (r * mp.cosh(mp.pi * (r - t)) * mp.cosh(mp.pi * (r + t)))


def average(K, t, gaussian=True):
    def f(r):
        decay = mp.exp(-(r / K)**2) if gaussian else 1
        return mp.cosh(mp.pi * t) * r**2 * decay * probe_square(r, t)
    points = sorted(set([mp.mpf(0), mp.mpf(1), mp.mpf(4), abs(t), abs(t) + 1]))
    return 2 * mp.quad(f, points + [mp.inf])


def infinite_average(t):
    return mp.pi**2 if t == 0 else mp.pi**3 * t / mp.tanh(mp.pi * t)


def show(x):
    return mp.nstr(x, 30)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dps', type=int, default=40)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not 30 <= args.dps <= 80:
        parser.error('--dps must be between 30 and 80 for this bounded diagnostic')
    mp.mp.dps = args.dps
    direct_rows = []
    # Four literal integrals and one nonzero-height integral independently
    # check the native factor of two, phase sign, and general-t formula.
    pairs = [('0', '0'), ('0.5', '0'), ('1', '0'), ('2', '0'), ('0.5', '1')]
    max_probe_error = mp.mpf(0)
    for rs, ts in pairs:
        r, t = mp.mpf(rs), mp.mpf(ts)
        literal, gamma = probe_bessel(r, t), probe_gamma(r, t)
        error = abs(literal - gamma)
        square_error = abs(abs(literal)**2 - probe_square(r, t))
        max_probe_error = max(max_probe_error, error, square_error)
        direct_rows.append({'r': rs, 't': ts, 'literal_probe_re': show(literal.real),
                            'literal_probe_im': show(literal.imag),
                            'literal_norm_sq': show(abs(literal)**2),
                            'closed_norm_sq': show(probe_square(r, t)),
                            'probe_absolute_error': show(error),
                            'norm_sq_absolute_error': show(square_error)})
    rows = []
    for K in [2, 4, 16, 64]:
        value = average(mp.mpf(K), mp.mpf(0))
        rows.append({'K': K, 't': 0, 'W_K': show(value), 'W_K_over_K': show(value / K),
                     'analytic_upper_bound': show(mp.pi**2)})
    general = []
    max_integral_error = mp.mpf(0)
    for ts in ['0', '0.5', '1', '2']:
        t = mp.mpf(ts)
        literal = average(mp.mpf(1), t, gaussian=False)
        exact = infinite_average(t)
        err = abs(literal - exact)
        max_integral_error = max(max_integral_error, err)
        general.append({'t': ts, 'direct_W_infinity': show(literal),
                        'closed_W_infinity': show(exact), 'absolute_error': show(err)})
    tolerance = mp.mpf('1e-14')
    passed = max_probe_error < tolerance and max_integral_error < tolerance
    result = {'schema_version': 1, 'classification': 'NUMERICAL_SANITY_CHECK_NOT_CERTIFICATE',
              'python': platform.python_version(), 'mpmath': mp.__version__, 'decimal_precision': args.dps,
              'native_radial_factor': 2, 'source_baseline': 'fb3d2dd5814c01de2dafbf3f63514830ce0c8639',
              'formula': 'W_K(t) <= pi^3*t*coth(pi*t), removable value pi^2 at t=0',
              'direct_probe_checks': direct_rows, 'gaussian_averages': rows,
              'infinite_weight_checks': general, 'tolerance': show(tolerance),
              'maximum_direct_probe_or_square_error': show(max_probe_error),
              'maximum_infinite_integral_error': show(max_integral_error),
              'diagnostic_passed': passed, 'rigorous_numerical_certificate': False,
              'lean_verified': False, 'F041_closed': False, 'S05_closed': False}
    encoded = json.dumps(result, ensure_ascii=False, indent=2) + '\n'
    if args.output:
        args.output.write_text(encoded, encoding='utf-8')
    print(encoded, end='')
    raise SystemExit(0 if passed else 1)


if __name__ == '__main__':
    main()
