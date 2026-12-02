"""Replay the S1 third-gain corner candidate using the frozen F089 producer."""

import hashlib
import importlib.util
import itertools
import json
from fractions import Fraction
from pathlib import Path


SOURCE = Path(__file__).resolve().parent.parent / "20261202-f089-original-m1600/f089-source"
PRODUCER = SOURCE / "generator-0781.py"
LEAN_SOURCE = Path(__file__).resolve().parents[3] / "ImbalancedChen"


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def log_lower(ratio):
    """The existing logLower 8 at q = ratio + 1."""
    z = (ratio - 1) / (ratio + 1)
    return 2 * sum(z ** (2 * k + 1) / (2 * k + 1) for k in range(8))


class OriginalNumeratorTable:
    """Replay originalNodeUpdate and originalQueryNumeratorLo/Hi in Q112."""

    mesh = 16384
    maximum = 12
    unit = 1 << 112

    def __init__(self, producer):
        self.producer = producer
        mesh, unit = self.mesh, self.unit
        self.nodes = [(0, 0, unit, unit)] * (2 * mesh + 1)
        for i in range(2 * mesh + 1, self.maximum * mesh + 1):
            j = i - mesh - 1
            den = 60 * j**5
            a = ((30 * j - 10) * j + 5) * j**2 - 3 * j
            b = ((30 * j - 20) * j + 15) * j**2 - 12 * j
            c = ((60 * j - 30) * j + 20) * j**2 - 15 * j
            weight_lo = a * unit // den, b * unit // den
            weight_hi = ceil_div((a + 2) * unit, den), ceil_div((b + 10) * unit, den)
            delayed, successor = self.nodes[j], self.nodes[j + 1]
            prev_lo, prev_hi, prev_upper_lo, prev_upper_hi = self.nodes[-1]
            if i <= 4 * mesh:
                lo = prev_lo + c * unit // den
                hi = prev_hi + ceil_div((c + 12) * unit, den)
            else:
                error = ceil_div(unit, 12 * mesh * j * (j - mesh))
                chord_lo = (delayed[2] * weight_lo[0] + successor[2] * weight_lo[1]) // unit
                chord_hi = ceil_div(delayed[3] * weight_hi[0] + successor[3] * weight_hi[1], unit)
                lo, hi = max(prev_lo, prev_lo + chord_lo - error), prev_hi + chord_hi
            if i <= 3 * mesh:
                upper_lo = upper_hi = unit
            else:
                error = ceil_div(unit, 12 * mesh * j * (j - mesh))
                chord_lo = (delayed[0] * weight_lo[0] + successor[0] * weight_lo[1]) // unit
                chord_hi = ceil_div(delayed[1] * weight_hi[0] + successor[1] * weight_hi[1], unit)
                upper_lo, upper_hi = prev_upper_lo + chord_lo, prev_upper_hi + chord_hi + error
            self.nodes.append((lo, hi, upper_lo, upper_hi))

    def numerator(self, argument):
        assert 2 <= argument <= self.maximum
        den = argument.denominator
        index, remainder = divmod(self.mesh * argument.numerator, den)
        lo, hi, _, _ = self.nodes[index]
        if remainder:
            next_lo, next_hi, _, _ = self.nodes[index + 1]
            lo = (lo * (den - remainder) + next_lo * remainder) // den
            hi = ceil_div(hi * (den - remainder) + next_hi * remainder, den)
            hi += ceil_div(self.unit, 8 * self.mesh * (index - self.mesh))
        scale = self.producer.P // self.unit
        return self.producer.V(lo * scale, hi * scale, True)


def main():
    spec = importlib.util.spec_from_file_location("f089_producer", PRODUCER)
    producer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(producer)
    cutoff = Fraction(19, 125)
    history_mesh = 900
    table = OriginalNumeratorTable(producer)
    argument_max = table.maximum
    boxes, _ = producer.histories(cutoff, history_mesh, 8)
    active_boxes = []
    total = 0
    used = set()
    for box, diagonal in sorted(boxes):
        (xl, xr), (yl, yr) = box
        assert 0 < xl < xr <= cutoff and 0 < yl < yr <= cutoff
        assert xr + 3 * yr < producer.NU
        assert (xl >= yr if not diagonal else (xl, xr) == (yl, yr))
        active_boxes = [entry for entry in active_boxes if xl < entry[0]]
        assert all(right <= yl or yr <= left for _, left, right in active_boxes)
        active_boxes.append((xr, yl, yr))
        first_log = log_lower(xr / xl)
        second_log = log_lower(yr / yl)
        assert first_log > 0 and second_log > 0
        mass = 4 * first_log * second_log
        old = producer.NU - xl - yl
        corners = tuple(itertools.product(*box))
        subtotal = 0
        last_right = Fraction(0)
        for left, right, (intercept, slope) in producer.constant_arrangement(box):
            new = intercept - xr - yr
            assert old > 0 and new > 0 and slope < argument_max
            left = max(left, old / argument_max, new / (argument_max - slope))
            if left >= right:
                continue
            assert last_right <= left < right <= yl
            last_right = right
            assert 2 < (producer.NU - xr - yr) / right
            assert 2 < new / right + slope
            assert any(
                all(intercept + slope * z <= producer.value(plane, x, y, z)
                    for plane in tent for x, y in corners for z in (left, right))
                for tent in producer.GROUPS
            )
            old_left = table.numerator(old / left)
            old_right = table.numerator(old / right)
            new_left = table.numerator(new / left + slope)
            new_right = table.numerator(new / right + slope)
            # This is lowerGainThreeCornerFloor multiplied by the output scale.
            gap = (Fraction(old_left.lo - old_right.hi) / old
                   - Fraction(new_left.hi - new_right.lo) / new)
            numerator = (max(0, gap) * mass).__floor__()
            if numerator:
                key = box, diagonal, left, right
                assert key not in used
                used.add(key)
                subtotal += numerator
        total += subtotal // 2 if diagonal else subtotal

    assert 32 * total > 3 * producer.P
    print(json.dumps({
        "scope": "exact-rational external replay, pending Lean certification of the finite rows",
        "input_sha256": {name: hashlib.sha256((SOURCE / name).read_bytes()).hexdigest()
                         for name in ("generator-0781.py", "generator-0593.py", "generator-0580.py")}
        | {name: hashlib.sha256((LEAN_SOURCE / name).read_bytes()).hexdigest()
           for name in ("ActualThirdOriginalLiteralNodes.lean", "ActualThirdOriginalWeights.lean",
                        "ActualThirdOriginalRationalQuery.lean", "P2ContinuousSieveRational.lean")},
        "history_mesh": history_mesh,
        "sieve_mesh": table.mesh,
        "sieve_bits": 112,
        "argument_max": argument_max,
        "log_terms": 8,
        "outer_boxes": len(boxes),
        "positive_slabs": len(used),
        "numerator": str(total),
        "denominator": str(producer.P),
    }, indent=2))


if __name__ == "__main__":
    main()
