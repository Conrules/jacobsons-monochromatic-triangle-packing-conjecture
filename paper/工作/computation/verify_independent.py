"""Verify a continuous colored triangle-cover certificate in integer arithmetic.

Uses only the Python standard library. Graph6 decoding, permutations, rooted
extension labels, local triangle constraints and all flag coefficients are
enumerated again, without the numerical model or its sparse matrix generator.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
import json
from pathlib import Path


def decode(text, k):
    codes = [ord(c) - 63 for c in text]
    assert codes[0] == k < 63 and all(0 <= c <= 63 for c in codes)
    pairs = list(combinations(range(k), 2))
    result = 0
    position = 0
    for y in range(k):
        for x in range(y):
            bit = (codes[1 + position // 6] >> (5 - position % 6)) & 1
            result |= bit << pairs.index((x, y))
            position += 1
    return result


def submask(mask, positions):
    return sum(((mask >> j) & 1) << i for i, j in enumerate(positions))


def permutations_of_edges(k):
    pairs = list(combinations(range(k), 2))
    return [[pairs.index(tuple(sorted((perm[i], perm[j])))) for i, j in pairs]
            for perm in permutations(range(k))]


def rooted_extension(r, h):
    pairs = [(a, b) for a, b in combinations(range(r + h), 2) if b >= r]
    changes = []
    for aux in permutations(range(r, r + h)):
        perm = tuple(range(r)) + aux
        changes.append([pairs.index(tuple(sorted((perm[i], perm[j])))) for i, j in pairs])
    best = [min(submask(b, t) for t in changes) for b in range(1 << len(pairs))]
    order = {x: i for i, x in enumerate(sorted(set(best)))}
    return pairs, [order[x] for x in best], len(order)


def graph_catalog(codes, k):
    renames = permutations_of_edges(k)
    instances = {}
    for index, code in enumerate(codes):
        graph = decode(code, k)
        for labeled in set(submask(graph, p) for p in renames):
            assert labeled not in instances, 'duplicate color type'
            instances[labeled] = index
    assert len(instances) == 1 << (k * (k - 1) // 2), 'not every coloring represented'
    return instances


def check(source):
    k = source['k']
    pairs = list(combinations(range(k), 2))
    d = len(pairs)
    threshold = Fraction(str(source['bound']))
    all_renames = permutations_of_edges(k)
    top = source['graphs']
    # The four-vertex order is recorded explicitly for legacy certificates.
    four_vertices = ['C?', 'C@', 'CB', 'C`', 'CJ', 'CF', 'Ck', 'CN', 'Cl', 'C|', 'C~']
    tests = source['test_graphs'] if 'test_graphs' in source else four_vertices
    test_type = graph_catalog(tests, k - 2)
    disjoint_pairs = [[j for j, edge in enumerate(pairs) if set(e).isdisjoint(edge)]
                      for e in pairs]
    triangle_ids = [[pairs.index(p) for p in combinations(t, 2)]
                    for t in combinations(range(k), 3)]
    multipliers = dict(source['weights'])
    assert len(multipliers) == len(source['weights'])
    assert all(isinstance(y, int) and y >= 0 for y in multipliers.values())
    active_rows, graph_masks, optima = 0, [], []
    for code in top:
        m = decode(code, k)
        graph_masks.append(m)
        triangle_constraints = [t for t in triangle_ids if submask(m, t) in (0, 7)]
        coeffs = [0] * (d + 1)
        for t in triangle_constraints:
            y = multipliers.get(active_rows, 0)
            active_rows += 1
            coeffs[0] += y
            for j in t:
                coeffs[j+1] -= y
        for j in range(d):
            y = multipliers.get(active_rows, 0)
            active_rows += 1
            coeffs[j+1] += y
            coeffs[0] -= y
        optima.append(coeffs)

    for m, coeffs in zip(graph_masks, optima):
        for j, ds in enumerate(disjoint_pairs):
            h = test_type[submask(m, ds)]
            y0 = multipliers.get(active_rows + 2 * h, 0)
            y1 = multipliers.get(active_rows + 2 * h + 1, 0)
            if source.get('exact_cost'):
                assert threshold <= Fraction(1,6)
                y0 -= multipliers.get(active_rows + 2 * h + 2*len(tests), 0)
                y1 -= multipliers.get(active_rows + 2 * h + 1 + 2*len(tests), 0)
            coeffs[0] -= threshold.numerator * (y0 + y1)
            coeffs[j + 1] += threshold.denominator * (y1 if (m >> j) & 1 else y0)
    active_rows += 2 * len(tests)
    if source.get('exact_cost'):
        active_rows += 2 * len(tests)

    # Collect exact quadratic forms for each root type and each output column
    # (-1 for host mass, a root-pair index for the conditional edge weight).
    forms = {}
    for i, ((r, code), e, kind, v) in enumerate(source['cuts']):
        y = multipliers.get(active_rows + i, 0)
        assert 0 <= r <= k - 2 and (k-r) % 2 == 0 and all(type(a) is int for a in v)
        if kind == 'triangle':
            root_pairs=list(combinations(range(r),2))
            t=list(combinations(range(r),3))[e]
            sides=[root_pairs.index(edge) for edge in combinations(t,2)]
            assert len({(code>>j)&1 for j in sides})==1
            settings=[(-1,1)]+[(j,-1) for j in sides]
        else:
            settings = [(-1, -1)] if kind == 'plain' else [(e, -1)] if kind == 'z' else [(-1, -1), (e, 1)]
            assert (kind == 'plain' and e == -1) or (kind in ('z','1-z') and 0 <= e < r*(r-1)//2)
        for dest, sign in settings:
            key = (r, code, dest)
            if key not in forms:
                forms[key] = [[0]*len(v) for _ in v]
            for a, va in enumerate(v):
                for b, vb in enumerate(v):
                    forms[key][a][b] += y * sign * va * vb
    active_rows += len(source['cuts'])
    assert all(0 <= i < active_rows for i in multipliers)

    programs = []
    for r in sorted(set(key[0] for key in forms)):
        h = (k-r)//2
        fpairs, canonical, number_flags = rooted_extension(r, h)
        before = [pairs.index(p) for p in fpairs]
        after = [pairs.index((a if a < r else a+h, b+h)) for a, b in fpairs]
        roots = [pairs.index(p) for p in combinations(range(r), 2)]
        by_type = defaultdict(list)
        for (rr, code, column), q in forms.items():
            if rr == r:
                assert len(q) == number_flags and all(len(row) == number_flags for row in q)
                by_type[code].append((-1 if column == -1 else roots[column], q))
        programs.append((canonical, before, after, roots, by_type))

    @lru_cache(maxsize=None)
    def contributions(labeled):
        entries = defaultdict(int)
        for canonical, before, after, roots, by_type in programs:
            fs = by_type.get(submask(labeled, roots))
            if not fs:
                continue
            a = canonical[submask(labeled, before)]
            b = canonical[submask(labeled, after)]
            for col, q in fs:
                entries[col] += q[a][b]
        return tuple((j, v) for j, v in entries.items() if v)

    covered = set()
    for m, coeffs in zip(graph_masks, optima):
        orbit = set()
        for p in all_renames:
            labeled = submask(m, p)
            orbit.add(labeled)
            for col, value in contributions(labeled):
                coeffs[0 if col == -1 else 1 + p[col]] += value
        assert orbit.isdisjoint(covered), 'duplicated top graph'
        covered.update(orbit)
    assert len(covered) == 1 << d, 'top-level graph catalog is incomplete'
    residuals = [co[0] + sum(min(0, a) for a in co[1:]) for co in optima]
    assert min(residuals) > 0, 'certificate fails'
    assert min(residuals) == source['min_residual']
    assert max(residuals) == source['max_residual']
    print('Exact certificate verified.', 'order', k, 'graph classes', len(top),
          'labeled colorings', len(covered), 'per-edge threshold', threshold,
          'worst integer residual', min(residuals), 'maximum', max(residuals),
          'rank-one witnesses', len(source['cuts']), 'positive row multipliers',len(multipliers))


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('certificate', type=Path)
    check(json.loads(p.parse_args().certificate.read_text(encoding='utf-8')))
