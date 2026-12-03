"""Independently verify a weighted pentagon density certificate in integers."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

from verify_c5_density import ordinary_coefficients, decode, at_cost


def objective_from_definition(graph_code, kind, threshold):
    edges = list(combinations(range(6), 2))
    terms = [()] + [(i,) for i in range(15)] + list(combinations_with_replacement(range(15), 2))
    mask = decode(graph_code, 6)
    if kind == 'regularity':
        return [threshold] + [F(-1,15)] * 15 + [F(int(e==f),15) for e,f in terms[16:]]
    # Construct the score as a rational polynomial over all six root samples.
    poly = defaultdict(Fraction)
    for free in range(6):
        root_edges = [i for i, edge in enumerate(edges) if free not in edge]
        if any(sum((mask >> i) & 1 for i in root_edges if root in edges[i]) != 2
               for root in range(6) if root != free):
            continue
        poly[()] += Fraction(1, 6)
        if kind == 'light':
            for edge in root_edges:
                poly[edge,] -= (1 / threshold + Fraction(1, 10)) / 6
                for other in root_edges:
                    poly[tuple(sorted((edge, other)))] += 1 / (60 * threshold)
        elif kind == 'low':
            for edge in root_edges:
                poly[edge,] -= (1 + 1 / threshold) / 6
                poly[edge, edge] += 1 / (6 * threshold)
        else:
            raise ValueError(kind)
    return [poly[t] for t in terms]


def verify(source):
    assert source['proof_type'] in ('unconditional_pentagon_density','unconditional_binary_defect_upper')
    assert source['bound'] == '1/10'
    at_cost(source, Fraction(1, 10))  # Validates the available row families.
    assert 88286 not in dict(source['weights'])
    kind = source['objective_kind']; threshold = Fraction(source['objective_threshold'])
    assert kind in ('light', 'low', 'regularity') and 0 < threshold <= 1
    denominator = source['objective_denominator']
    power = source['objective_power']
    assert type(denominator) is int and denominator > 0 and type(power) is int and power > 0
    scale = denominator * 10**power
    raw, labels = ordinary_coefficients(source, return_coefficients=True)
    totals = defaultdict(int)
    groups = defaultdict(set)
    multiplicity = defaultdict(int)
    for i, (code, coefficients) in enumerate(zip(source['graphs'], raw)):
        base = i * 136; mass = labels[base]
        multiplicity[mass] += 1
        score = objective_from_definition(code, kind, threshold)
        for j, (a, b) in enumerate(zip(coefficients, score)):
            k = labels[base + j]
            if j:
                groups[mass].add(k)
            integer = scale * b
            assert integer.denominator == 1
            totals[k] += a + int(integer)
    assert len(groups) == 78 and all(v == 2 for v in multiplicity.values())
    floor = min(totals[m] + sum(min(0, totals[k]) for k in terms) for m, terms in groups.items())
    if kind == 'regularity':
        assert source['proof_type'] == 'unconditional_binary_defect_upper'
        assert floor == source['objective_integer_floor']
        upper = threshold - Fraction(floor, 2 * scale)
        assert upper == Fraction(source['binary_defect_upper'])
        return upper
    else:
        assert source['proof_type'] == 'unconditional_pentagon_density' and floor > 0
        density = Fraction(floor, 2 * scale)
        assert density == Fraction(source['pentagon_density_lower'])
        return density


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Verification requires assertions. Do not use Python -O.')
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('certificate', type=Path)
    args = cli.parse_args()
    data = json.loads(args.certificate.read_text(encoding='utf-8'))
    result = verify(data)
    print('Verified moment objective:', data['objective_kind'], data['objective_threshold'],
          result, float(result))
