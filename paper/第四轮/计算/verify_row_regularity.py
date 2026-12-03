"""Exact rooted inequalities for the padded cover of a global minimizer."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import ceil, floor, lcm

from verify_independent import decode


C0 = Fraction(19999651, 200000000)
TARGET = Fraction(1, 10)
DELTA = 2*(TARGET-C0)
PADDING = Fraction(15, 4)*DELTA
EDGES = tuple(combinations(range(6), 2))
EDGE = {e: j for j, e in enumerate(EDGES)}
TERMS = ((),) + tuple((e,) for e in range(15)) + tuple((i, j) for i in range(15) for j in range(i, 15))
INDEX = {term: j for j, term in enumerate(TERMS)}


def sufficient_theta(theta, variance_upper):
    """A cap and the tight-triangle packing floor imply theta > this value."""
    assert Fraction(1, 3) <= theta <= Fraction(1, 2)
    d = variance_upper + DELTA
    q = theta/(1-theta)
    return d < C0/2 and d < 2*q*(1-q)*C0


def degree_parameters(theta):
    assert Fraction(1, 3) <= theta <= Fraction(1, 2)
    assert 10**5 % theta.denominator == 0
    lower = C0/(1-theta)
    upper = PADDING + (1-PADDING)*TARGET/theta
    k = 1-2*theta
    eps = max(DELTA, (1+k)*PADDING)
    eta = eps*(2*k*upper+eps)
    return Fraction(floor(10**7*lower), 10**7), Fraction(ceil(10**7*upper), 10**7), k, Fraction(ceil(10**12*eta), 10**12)


@lru_cache(maxsize=2048)
def root_flags(mask, size):
    """Canonical rooted color code, plus a canonical code for each edge mark."""
    pairs = tuple(combinations(range(size), 2))
    index = {e: j for j, e in enumerate(pairs)}
    targets = []
    for tail in permutations(range(1, size)):
        p = (0, *tail)
        turn = [index[tuple(sorted((p[u], p[v])))] for u, v in pairs]
        code = sum(((mask >> j) & 1) << i for i, j in enumerate(turn))
        targets.append((code, tuple(turn.index(j) for j in range(len(pairs)))))
    least = min(code for code, _ in targets)
    marks = [min(turn[j] for code, turn in targets if code == least) for j in range(len(pairs))]
    return least, marks


def add(target, first, second=(((), 1),)):
    for a, u in first:
        for b, v in second:
            target[INDEX[tuple(sorted(a+b))]] += u*v


def named_rows(graphs, theta):
    """Reconstruct each degree row as an integer polynomial by six-point type."""
    lower, upper, k, eta = degree_parameters(theta)
    rows = defaultdict(lambda: defaultdict(lambda: [0]*136))
    all_vertices = set(range(6))
    for host, code in enumerate(graphs):
        mask = decode(code, 6)

        def edge(a, b):
            return EDGE[tuple(sorted((a, b)))]

        def flag(root, omit):
            local = [root, *sorted(all_vertices-{root, *omit})]
            mapped = [edge(u, v) for u, v in combinations(local, 2)]
            pattern = sum(((mask >> e) & 1) << j for j, e in enumerate(mapped))
            key, marks = root_flags(pattern, len(local))
            return key, marks, mapped

        for x in range(6):
            others = sorted(all_vertices-{x})
            for y in others:
                e = edge(x, y)
                key, marks, mapped = flag(x, (y,))
                factors = (('low', (((), lower.numerator), ((e,), -lower.denominator))),
                           ('high', (((), -upper.numerator), ((e,), upper.denominator))))
                for side, polynomial in factors:
                    prefix = f'row_regular:{side}:{key}'
                    add(rows[prefix][host], polynomial)
                    for m, f in zip(marks, mapped):
                        add(rows[f'{prefix}:{m}:z'][host], polynomial, (((f,), 1),))
                        add(rows[f'{prefix}:{m}:one_minus_z'][host], polynomial, (((), 1), ((f,), -1)))
            for y, z in combinations(others, 2):
                e, f = edge(x, y), edge(x, z)
                key, _, _ = flag(x, (y, z))
                sign = 1 if (((mask >> e) ^ (mask >> f)) & 1) == 0 else -1
                spread = (lower*upper, -(lower+upper)/2, Fraction(1))
                signed = (Fraction(1, 25)-eta, -Fraction(1, 5), 1-sign*k*k)
                for family, co in (('spread', spread), ('signed', signed)):
                    den = lcm(*(value.denominator for value in co))
                    c, v, w = (int(value*den) for value in co)
                    row = rows[f'row_regular:{family}:{key}'][host]
                    add(row, (((), c), ((e,), v), ((f,), v), (tuple(sorted((e, f))), w)))
    return {key: dict(polynomials) for key, polynomials in rows.items()}


def gram_maps(graphs, theta):
    """Degree-width and signed covariance weighted unmarked flag Gram maps."""
    lower, upper, k, eta = degree_parameters(theta)
    spread = (-lower*upper, (lower+upper)/2, Fraction(-1))
    spread_scale = lcm(*(c.denominator for c in spread))
    signed_scale = lcm((eta-Fraction(1, 25)).denominator, 5, (k*k).denominator)
    spread = tuple(int(c*spread_scale) for c in spread)
    polynomials = {
        sign: (int((eta-Fraction(1, 25))*signed_scale), signed_scale//5,
               int((sign*k*k-1)*signed_scale)) for sign in (-1, 1)
    }
    permutations6 = tuple(permutations(range(6)))
    out = {}

    def row(tag, dim, i, j):
        if tag not in out:
            out[tag] = [defaultdict(int) for _ in range(dim*dim)]
        return out[tag][dim*i+j]

    for host, code in enumerate(graphs):
        mask = decode(code, 6)
        offset = host*136
        for phi in permutations6:
            def edge(a, b):
                return EDGE[tuple(sorted((phi[a], phi[b])))]

            def color(a, b):
                return (mask >> edge(a, b)) & 1

            roots3 = tuple(combinations(range(3), 2))
            code3 = sum(color(a, b) << i for i, (a, b) in enumerate(roots3))
            flag3 = [sum(color(a, v) << a for a in range(3)) for v in (3, 4)]
            deg = edge(0, 5)
            for family, const, coeff in [('low', -lower.numerator, lower.denominator),
                                          ('high', upper.numerator, -upper.denominator)]:
                target = row(('row_regular_gram', 3, code3, family, 'plain'), 8, *flag3)
                target[offset] += const
                target[offset+INDEX[deg,]] += coeff
                for i, (a, b) in enumerate(roots3):
                    marked = edge(a, b)
                    square = INDEX[tuple(sorted((marked, deg)))]
                    target = row(('row_regular_gram', 3, code3, family, i, 'z'), 8, *flag3)
                    target[offset+INDEX[marked,]] += const
                    target[offset+square] += coeff
                    target = row(('row_regular_gram', 3, code3, family, i, 'one_minus_z'), 8, *flag3)
                    target[offset] += const
                    target[offset+INDEX[deg,]] += coeff
                    target[offset+INDEX[marked,]] -= const
                    target[offset+square] -= coeff
            code2 = color(0, 1)
            flag2 = [color(0, v)+2*color(1, v) for v in (2, 3)]
            e, f = edge(0, 4), edge(0, 5)
            sign = 1 if color(0, 4) == color(0, 5) else -1
            for family, (c, v, w) in [('spread', spread), ('signed', polynomials[sign])]:
                target = row(('row_regular_gram', 2, code2, family, 'plain'), 4, *flag2)
                target[offset] += c
                target[offset+INDEX[e,]] += v
                target[offset+INDEX[f,]] += v
                target[offset+INDEX[tuple(sorted((e, f)))]] += w
    return out
