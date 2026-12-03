"""Difference-constraint criterion and exact grid certification of local allocation."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import json
import sys


def grid(denominator, total):
    """Representatives under the five cyclic rotations and reflection."""
    for a, b, c, d in product(range(denominator + 1), repeat=4):
        e = total - a - b - c - d
        if not 0 <= e <= denominator or a > min(b, c, d, e):
            continue
        seq = (a, b, c, d, e)
        reflected = tuple(reversed(seq))
        if seq == min(s[i:] + s[:i] for s in (seq, reflected) for i in range(5)):
            yield seq


def required(p, bias):
    """Smallest feasible beta in the relevant interval beta<1."""
    reciprocal = [1 / (1 - bias + bias * x) for x in p]
    side = [1 / (1 + bias * x) for x in p]
    pair = [reciprocal[i] * reciprocal[(i+1) % 5] for i in range(5)]
    value = sum(reciprocal) / sum(pair)
    for i in range(5):
        numerator = reciprocal[i]
        inner = reciprocal[i] * side[(i-1) % 5]
        for length in range(5):
            j = (i + length) % 5
            if length:
                numerator += reciprocal[j]
                inner += pair[(j-1) % 5]
            denominator = inner + reciprocal[j] * side[(j+1) % 5]
            value = max(value, numerator / denominator)
    return value


def verify(denominator, cap, bias, beta):
    total = (cap * denominator).__floor__() + 5
    assert 0 < bias < 1 and 0 < beta < 1 and total < 5 * denominator
    count = 0
    worst = Fraction(0)
    worst_case = None
    for seq in grid(denominator, total):
        value = required([Fraction(i, denominator) for i in seq], bias)
        if value > worst:
            worst, worst_case = value, seq
        count += 1
    assert count and worst <= beta, (worst, worst_case, float(worst))
    return {'grid': denominator, 'cap': str(cap), 'bias': str(bias), 'beta': str(beta),
            'dihedral_representatives': count, 'exact_maximum_required': str(worst),
            'worst_case': worst_case}


def search(denominator, cap):
    here = Path(__file__).resolve().parent
    sys.path.insert(0, str(here.parents[1] / 'research_20261102/vendor_python'))
    import numpy as np
    total = (cap * denominator).__floor__() + 5
    p = np.array(list(grid(denominator, total))) / denominator
    answer = []
    for bias in np.linspace(.45, .85, 81):
        inv = 1 / (1 - bias + bias * p)
        side = 1 / (1 + bias * p)
        pair = inv * np.roll(inv, -1, axis=1)
        values = np.sum(inv, axis=1) / np.sum(pair, axis=1)
        for i in range(5):
            numerator = inv[:, i].copy()
            inner = inv[:, i] * side[:, (i-1) % 5]
            for length in range(5):
                j = (i + length) % 5
                if length:
                    numerator += inv[:, j]
                    inner += pair[:, (j-1) % 5]
                values = np.maximum(values, numerator / (inner + inv[:, j] * side[:, (j+1) % 5]))
        worst = np.argmax(values)
        answer.append((float(values[worst]), float(bias), p[worst].tolist()))
    return min(answer)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--grid', type=int, default=24)
    parser.add_argument('--cap', type=Fraction, default=Fraction(3))
    parser.add_argument('--bias', type=Fraction)
    parser.add_argument('--beta', type=Fraction)
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('cyclic_allocation_verified.json'))
    args = parser.parse_args()
    if args.bias is None:
        print(search(args.grid, args.cap))
    else:
        record = verify(args.grid, args.cap, args.bias, args.beta)
        args.output.write_text(json.dumps(record, indent=2), encoding='utf-8')
        print(json.dumps(record, indent=2))
