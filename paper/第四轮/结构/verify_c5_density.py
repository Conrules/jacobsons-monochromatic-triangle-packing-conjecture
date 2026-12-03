"""Exact lower bound on pentagon density from an unconditional moment direction.

The coefficient generator for ordinary rows is the existing independent
standard-library verifier. This script never reads a solver solution.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
COMPUTATION = HERE.parents[1] / '工作' / 'computation'
for directory in (COMPUTATION, COMPUTATION / 'round2', COMPUTATION / 'round3'):
    sys.path.insert(0, str(directory))

from verify_cubic_anchor import cubic_coefficients
from verify_independent import decode, permutations_of_edges, submask
from verify_six_component import verify as ordinary_coefficients


def pentagon_count(mask):
    edges = list(combinations(range(6), 2))
    count = 0
    for vertices in combinations(range(6), 5):
        degrees = [sum((mask >> i) & 1 for i, e in enumerate(edges)
                       if vertex in e and set(e).issubset(vertices)) for vertex in vertices]
        count += all(degree == 2 for degree in degrees)
    return count


def at_cost(source, target):
    """Rebase the budget rows so every row uses one common scalar change."""
    assert source['k'] == 6 and source['version'] == 2
    assert source['color_symmetric'] and source['triangle_products']
    assert not source['halfgrid'] and not source['co_level'] and source['station_low'] is None
    assert 88286 not in dict(source['weights'])  # Turan row is outside this proof package.
    for key in ('anchor_weights', 'cubic_anchor_products_weights', 'conflict_weights'):
        assert not source.get(key)
    assert all(key[0] == 'cubic_local' for key, _, _ in source.get('cubic_cuts', []))
    old = Fraction(source['bound'])
    begin, end = 88287, 88443
    changed = dict(source, bound=str(target))
    changed['weights'] = [[row, value * (old.denominator if begin <= row < end else target.denominator)]
                          for row, value in source['weights']]
    changed['cubic_linear_weights'] = [[i, w * target.denominator]
                                        for i, w in source.get('cubic_linear_weights', [])]
    changed['cubic_cuts'] = [[key, vector, weight * target.denominator]
                             for key, vector, weight in source.get('cubic_cuts', [])]
    return changed


def grouped_bounds(source, *, include_cubic):
    core, labels = ordinary_coefficients(source, return_coefficients=True)
    core_stride = len(core[0])
    masks = [decode(code, 6) for code in source['graphs']]
    assert core_stride == 136 and len(core) == len(masks) == 156
    coeff = [v for row in core for v in row]
    parent = list(labels)
    groups = [(i * core_stride, core_stride, pentagon_count(mask)) for i, mask in enumerate(masks)]

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def join(i, j):
        parent[find(i)] = find(j)

    if include_cubic:
        extra, hosts, terms = cubic_coefficients(source)
        stride = len(terms)
        start = len(coeff)
        coeff.extend(v for row in extra for v in row)
        parent.extend(range(start, len(coeff)))
        term_index = {term: i for i, term in enumerate(terms)}
        index = {masks[host]: i for i, host in enumerate(hosts)}
        perms = permutations_of_edges(6)
        for i, host in enumerate(hosts):
            base = start + i * stride
            groups.append((base, stride, pentagon_count(masks[host])))
            for j in range(core_stride):
                join(base + j, host * core_stride + j)
            for perm in perms:
                image = submask(masks[host], perm)
                for target in (image, image ^ 32767):
                    if target in index:
                        off = start + index[target] * stride
                        for j, term in enumerate(terms):
                            moved = term_index[tuple(sorted(perm[e] for e in term))]
                            join(base + moved, off + j)

    totals = defaultdict(int)
    for i, value in enumerate(coeff):
        totals[find(i)] += value
    counts = {}
    children = defaultdict(set)
    for start, stride, count in groups:
        root = find(start)
        assert counts.setdefault(root, count) == count
        children[root].update(find(j) for j in range(start + 1, start + stride))
    return [(counts[root], totals[root] + sum(min(0, totals[j]) for j in children[root]))
            for root in counts]


def density_bound(rows):
    """Return exact bound or zero if there is no uniform positive residual off C5."""
    floor = min(residual for count, residual in rows if count == 0)
    if floor <= 0:
        return Fraction(0), floor
    slope = max(Fraction(floor - residual, count) for count, residual in rows if count)
    if slope <= 0:
        raise ValueError('strictly positive residual on every host; audit for a universal certificate')
    return Fraction(floor, 6) / slope, floor


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('direction', type=Path)
    cli.add_argument('--cost', default='1/10')
    cli.add_argument('--output', type=Path)
    cli.add_argument('--require', type=Fraction, help='fail unless the exact density bound reaches this value')
    args = cli.parse_args()
    if not __debug__:
        raise RuntimeError('Verification requires assertions. Do not use Python -O.')
    source = json.loads(args.direction.read_text(encoding='utf-8'))
    include_cubic = 'cubic_cuts' in source
    if include_cubic:
        assert source['proof_type'] == 'cubic_universal'
    rows = grouped_bounds(at_cost(source, Fraction(args.cost)), include_cubic=include_cubic)
    density, floor = density_bound(rows)
    if args.require is not None:
        assert density >= args.require, (density, args.require)
    if Fraction(args.cost) == Fraction(source['bound']) and 'pentagon_density_lower' in source:
        assert density == Fraction(source['pentagon_density_lower'])
    data = dict(cost=str(Fraction(args.cost)), source=str(args.direction),
                groups=len(rows), nonpentagon_floor=str(floor),
                negative_nonpentagon_groups=sum(count == 0 and residue < 0 for count, residue in rows),
                min_residual=str(min(residue for _, residue in rows)),
                pentagon_density_lower=str(density),
                grouped_values=[[count, str(residue)] for count, residue in sorted(rows)])
    if args.output:
        args.output.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding='utf-8')
    print(json.dumps({key: value for key, value in data.items() if key != 'grouped_values'},
                     ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
