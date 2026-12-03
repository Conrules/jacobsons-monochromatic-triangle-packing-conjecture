"""Integer reconstruction of conditional six-point geometry and V rows."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import json

from verify_projected import grouped_residual
from verify_independent import decode, graph_catalog, submask
from verify_six_component import FOUR

EDGES = list(combinations(range(6), 2))
EDGE = {e: j for j, e in enumerate(EDGES)}
TERMS = [()] + [(j,) for j in range(15)] + list(combinations_with_replacement(range(15), 2))
INDEX = {term: j for j, term in enumerate(TERMS)}
CUBIC_TERMS = TERMS + list(combinations_with_replacement(range(15), 3))
CUBIC_INDEX = {term: j for j, term in enumerate(CUBIC_TERMS)}
GEOMETRY = {1: (187500, 130875, 7), 2: (375000, 266500, 29),
            3: (1200000, 634200, 101)}


def cubic_maps(graphs, hosts, version=1):
    """Generate H times root products and the H-weighted root Gram.

    Here H=187500*1_bad+130875*1_clone*R-7.  We only ever multiply
    its conditional mean by a nonnegative function of the five roots.
    """
    root_edges = list(combinations(range(5), 2))
    bad_coefficient, weight_coefficient, threshold = GEOMETRY[version]
    cycle = {tuple(sorted((i, (i+1) % 5))) for i in range(5)}
    factors = [[(1, (e,))] for e in range(10)]
    factors += [[(1, ()), (-1, (e,))] for e in range(10)]
    products = [[(a*b, i+j) for (a, i), (b, j) in product(factors[e], factors[f])]
                for e, f in combinations_with_replacement(range(20), 2)]
    linear = [defaultdict(int) for _ in range(210)]
    gram = [defaultdict(int) for _ in range(121)]
    embeddings = 0
    for ci, host in enumerate(hosts):
        mask = decode(graphs[host], 6)
        colors = [(mask >> e) & 1 for e in range(15)]
        offset = ci*len(CUBIC_TERMS)
        for phi in permutations(range(6)):
            def edge(u, v):
                return EDGE[tuple(sorted((phi[u], phi[v])))]

            if any(colors[edge(u, v)] != ((u, v) in cycle) for u, v in root_edges):
                continue
            embeddings += 1
            mapped = [edge(u, v) for u, v in root_edges]
            matches = [u for u in range(5) if all(colors[edge(5, v)] == colors[edge(u, v)]
                                                 for v in range(5) if v != u)]
            assert len(matches) <= 1
            H = [(-threshold, ())]
            if matches:
                H += [(weight_coefficient, (edge(5, v),)) for v in range(5) if v != matches[0]]
            else:
                H = [(bad_coefficient-threshold, ())]
            basis = [()] + [(e,) for e in mapped]
            for i, a in enumerate(basis):
                for j, b in enumerate(basis):
                    for v, h in H:
                        col = offset + CUBIC_INDEX[tuple(sorted(a+b+h))]
                        gram[11*i+j][col] += v
            for row, factors_for_row in enumerate(products):
                for a, r in factors_for_row:
                    root = tuple(mapped[e] for e in r)
                    for b, h in H:
                        col = offset + CUBIC_INDEX[tuple(sorted(root+h))]
                        linear[row][col] -= a*b
    assert embeddings == 100
    return linear, gram


def coefficients(graphs, density=False, version=1):
    """Return named nonpositive rows, stored as sparse host polynomials.

    Geometry uses the strict counterexample necessary condition
    187500*b + 130875*R >= 7 on every actual C5 root.
    The nonintegrality necessary condition is V >= 1/75200.
    """
    rows = defaultdict(lambda: defaultdict(lambda: [0]*136))
    catalog = graph_catalog(FOUR, 4)
    bad_coefficient, weight_coefficient, threshold = GEOMETRY[version]
    d = max(bad_coefficient, 2*weight_coefficient)
    for host, graph in enumerate(graphs):
        mask = decode(graph, 6)
        colors = [(mask >> i) & 1 for i in range(15)]
        pentagons = 0

        def edge(a, b):
            return EDGE[min(a, b), max(a, b)]

        for free in range(6):
            roots = [u for u in range(6) if u != free]
            if any(sum(colors[edge(u, v)] for v in roots if v != u) != 2 for u in roots):
                continue
            pentagons += 1
            internal = [edge(u, v) for u, v in combinations(roots, 2)]
            red = [e for e in internal if colors[e]]
            blue = [e for e in internal if not colors[e]]
            matches = [u for u in roots if all(colors[edge(free, v)] == colors[edge(u, v)]
                                                for v in roots if v != u)]
            assert len(matches) <= 1
            H = [((), threshold)]
            if matches:
                H.extend(((edge(free, v),), -weight_coefficient) for v in roots if v != matches[0])
            else:
                H[0] = ((), threshold-bad_coefficient)
            tests = [[((), 1)], [((e,), 1) for e in red], [((e,), 1) for e in blue],
                     [((), 5)] + [((e,), -1) for e in red],
                     [((), 5)] + [((e,), -1) for e in blue],
                     [((), 10)] + [((e,), -1) for e in internal]]
            for i, test in enumerate(tests):
                result = rows[f'geometry:{i}'][host]
                for a, s in H:
                    for b, t in test:
                        result[INDEX[tuple(sorted(a+b))]] += s*t
            # e0 >= 7/261750 is implied by the stronger weighted G row.
            # The previous normalized and conflict bridges remain valid
            # after replacing their threshold by this rational value.
            n = threshold
            W = [((), 2*(d+n))]
            W.extend(((e,), -(d+n)) for e in internal)
            W.extend(((edge(free, v),), -2*d) for v in roots)
            for i, test in enumerate(tests):
                result = rows[f'normalized:{i}'][host]
                for a, s in W:
                    for b, t in test:
                        result[INDEX[tuple(sorted(a+b))]] += s*t
            result = rows['conflict'][host]
            for term, value in W:
                result[INDEX[term]] += 5*value
            for e, f in combinations(internal, 2):
                if colors[e] != colors[f] and set(EDGES[e]) & set(EDGES[f]):
                    result[INDEX[tuple(sorted((e, f)))]] += 2*(d+n)
        for e, (u, v) in enumerate(EDGES):
            remaining = [j for j, (a, b) in enumerate(EDGES) if a not in (u, v) and b not in (u, v)]
            flag = catalog[submask(mask, remaining)]
            for name in ('variance', f'variance:{flag}'):
                result = rows[name][host]
                result[0] += 1
                result[INDEX[e,]] -= 75200
                result[INDEX[e, e]] += 75200
        if density:
            rows['density'][host][0] = 6*32347 - 1000000*pentagons
    return {name: dict(value) for name, value in rows.items()}


@lru_cache(maxsize=32)
def check_stationary_parent(theta, name):
    from verify_row_regularity import C0, sufficient_theta
    from verify_cubic_anchor import verify as verify_universal
    path = Path(__file__).resolve().parent
    assert Path(name).name == name
    parent = json.loads((path/name).read_text(encoding='utf-8'))
    assert parent['proof_type'] in ('round4_variance_upper', 'round4_universal_variance_upper')
    if parent.get('row_stationarity_theta'):
        assert Fraction(parent['row_stationarity_theta']) < theta
    verify(parent)
    universal = json.loads((path/'certificate_blend_repaired.json').read_text(encoding='utf-8'))
    assert Fraction(universal['bound']) == C0
    verify_universal(universal)
    upper = Fraction(parent['variance_upper'])
    assert sufficient_theta(theta, upper)
    return upper


def verify(cert, return_bounds=False):
    proof_type = cert['proof_type']
    variance = proof_type in ('round4_variance_upper', 'round4_universal_variance_upper')
    assert variance or proof_type == 'round4_counterexample_geometry'
    if proof_type == 'round4_universal_variance_upper':
        assert not cert['conditional_weights'] and not cert.get('conditional_cubic_weights')
        assert not cert.get('conditional_gram_weights') and not cert.get('row_stationarity_theta')
        assert not cert.get('row_regular_gram_weights')
    assert 0 < Fraction(cert['bound']) <= Fraction(1, 10)
    version = cert.get('geometry_version', 1)
    assert version in GEOMETRY and cert['geometry_constants'] == list(GEOMETRY[version])
    assert cert['variance_denominator'] == 75200
    density = any(name == 'density' for name, _ in cert['conditional_weights'])
    if density:
        # Check the independent density theorem before using its row.
        import sys
        folder = Path(__file__).resolve().parents[1] / '结构'
        sys.path.insert(0, str(folder))
        from verify_c5_density import at_cost, grouped_bounds, density_bound
        source = json.loads((folder/'c5_density_first.json').read_text(encoding='utf-8'))
        assert density_bound(grouped_bounds(at_cost(source, Fraction(1,10)),
                                            include_cubic='cubic_cuts' in source))[0] >= Fraction(32347, 1000000)
    rows = coefficients(cert['graphs'], density, version)
    if cert.get('row_stationarity_theta'):
        from verify_row_regularity import named_rows
        assert cert['bound'] == '1/10'
        theta = Fraction(cert['row_stationarity_theta'])
        check_stationary_parent(theta, cert['row_stationarity_parent'])
        rows.update(named_rows(cert['graphs'], theta))
    raw = []
    used = set()
    for name, weight in cert['conditional_weights']:
        assert name in rows and name not in used and type(weight) is int and weight > 0
        used.add(name)
        raw.extend((host, polynomial, weight) for host, polynomial in rows[name].items())
    if cert.get('row_regular_gram_weights'):
        from verify_row_regularity import gram_maps
        assert cert.get('row_stationarity_theta')
        maps = gram_maps(cert['graphs'], theta)
        combined = defaultdict(lambda: [0]*136)
        for key, vector, weight in cert['row_regular_gram_weights']:
            key = tuple(key)
            assert key in maps and type(weight) is int and weight > 0
            size = len(vector)
            assert len(maps[key]) == size*size and all(type(value) is int for value in vector)
            for i, a in enumerate(vector):
                for j, b in enumerate(vector):
                    if not a*b:
                        continue
                    for column, coefficient in maps[key][size*i+j].items():
                        host, term = divmod(column, 136)
                        combined[host][term] -= weight*a*b*coefficient
        raw.extend((host, polynomial, 1) for host, polynomial in combined.items())
    if variance:
        assert cert['bound'] == '1/10'
        upper = Fraction(cert['variance_upper'])
        multiplier = cert['variance_upper_multiplier']
        assert 0 < upper < 1 and type(multiplier) is int and multiplier > 0
        poly = [0]*136
        poly[0] = 15*upper.numerator
        for edge in range(15):
            poly[INDEX[edge,]] = -upper.denominator
            poly[INDEX[edge, edge]] = upper.denominator
        raw.extend((host, poly, multiplier) for host in range(156))
    cubic_raw = []
    if cert.get('conditional_cubic_weights') or cert.get('conditional_gram_weights'):
        hosts = cert['host_indices']
        linear, gram = cubic_maps(cert['graphs'], hosts, version)
        size = len(CUBIC_TERMS)
        for row, w in cert.get('conditional_cubic_weights', []):
            assert type(row) is int and 0 <= row < len(linear) and type(w) is int and w > 0
            cubic_raw.extend((ci, [linear[row][ci*size+j] for j in range(size)], w)
                             for ci in range(len(hosts)))
        for v, w in cert.get('conditional_gram_weights', []):
            assert len(v) == 11 and all(type(k) is int for k in v)
            assert type(w) is int and w > 0
            total = defaultdict(int)
            for i, a in enumerate(v):
                for j, b in enumerate(v):
                    if a*b:
                        for column, c in gram[11*i+j].items():
                            total[column] -= a*b*c
            cubic_raw.extend((ci, [total[ci*size+j] for j in range(size)], w)
                             for ci in range(len(hosts)))
    bounds = grouped_residual(dict(cert, proof_type='cubic_universal'), raw, cubic_raw)
    if return_bounds:
        return bounds
    assert bounds[0] > 0 and bounds == (cert['min_residual'], cert['max_residual'])
    if variance:
        print(proof_type.upper(), 'EXACTLY VERIFIED', upper, bounds, flush=True)
    else:
        print('FULL CONDITIONAL GEOMETRIC CERTIFICATE EXACTLY VERIFIED', bounds, flush=True)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('certificate', type=Path)
    args = p.parse_args()
    verify(json.loads(args.certificate.read_text(encoding='utf-8')))
