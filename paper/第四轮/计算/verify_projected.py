"""Independent standard-library verifier for cubic-to-quadratic host cuts."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
COMPUTATION = HERE.parents[1] / '工作' / 'computation'
for folder in (COMPUTATION, COMPUTATION/'round2', COMPUTATION/'round3'):
    sys.path.insert(0, str(folder))

from verify_cubic_anchor import cubic_coefficients
from verify_independent import decode, permutations_of_edges, submask
from verify_six_component import verify as core_verify


def projected_row(cut, graphs):
    """Reconstruct the signed polynomial by direct Cartesian expansion."""
    host = cut['host']
    assert type(host) is int and 0 <= host < len(graphs)
    assert cut['color_code'] == graphs[host]
    color = decode(graphs[host], 6)
    edges = list(combinations(range(6), 2))
    ids = dict(zip(edges, range(15)))
    terms = [()] + [(i,) for i in range(15)] + list(combinations_with_replacement(range(15), 2))
    factors = [[(1, (i,))] for i in range(15)] + [[(1, ()), (-1, (i,))] for i in range(15)]
    for u, v, w in combinations(range(6), 3):
        a, b, c = ids[u, v], ids[u, w], ids[v, w]
        if (color >> a) & 1 == (color >> b) & 1 == (color >> c) & 1:
            factors.append([(-1, ()), (1, (a,)), (1, (b,)), (1, (c,))])
    if cut.get('kind') == 'split':
        e = cut['edge']
        n, d = cut['threshold']
        assert all(type(x) is int for x in (e, n, d))
        assert 0 <= e < 15 and 0 < n < d
        two_arms = []
        for name, sign in [('left', 1), ('right', -1)]:
            sums = defaultdict(int)
            fs = [[(1, ())]] + factors + [[(sign*n, ()), (-sign*d, (e,))]]
            for i, j, weight in cut[name]:
                assert all(type(x) is int for x in (i, j, weight))
                assert 0 <= i <= j < len(fs) and weight > 0
                for (a, x), (b, y) in product(fs[i], fs[j]):
                    sums[tuple(sorted(x+y))] -= weight*a*b
            two_arms.append(sums)
        row = [min(two_arms[0][term], two_arms[1][term]) for term in terms]
    else:
        sums = defaultdict(int)
        for i, j, k, weight in cut['witness']:
            assert all(type(x) is int for x in (i, j, k, weight))
            assert 0 <= i <= j <= k < len(factors) and weight > 0
            for (a, x), (b, y), (c, z) in product(factors[i], factors[j], factors[k]):
                sums[tuple(sorted(x+y+z))] -= weight*a*b*c
        sums[()] += sum(min(0, val) for term, val in sums.items() if len(term) == 3)
        row = [sums[term] for term in terms]
    assert row == cut['coefficients']
    return row


def grouped_residual(cert, extra_coefficients=(), extra_cubic_coefficients=()):
    assert cert['proof_type'] == 'cubic_universal'
    assert cert['k'] == 6 and len(cert['graphs']) == 156
    assert cert['color_symmetric'] and cert.get('station_low') is None
    assert not cert.get('halfgrid') and not cert.get('co_level')
    assert not cert.get('anchor_weights') and not cert.get('conflict_weights')
    assert not cert.get('cubic_anchor_products_weights')
    assert all(key[0] == 'cubic_local' for key, _, _ in cert.get('cubic_cuts', []))
    core, labels = core_verify(cert, return_coefficients=True)
    cubic, hosts, terms = cubic_coefficients(cert)
    for host, polynomial, weight in extra_coefficients:
        assert type(host) is int and 0 <= host < len(core)
        assert len(polynomial) == 136 and type(weight) is int and weight > 0
        for j, value in enumerate(polynomial):
            assert type(value) is int
            core[host][j] += weight*value
    for host, polynomial, weight in extra_cubic_coefficients:
        assert type(host) is int and 0 <= host < len(cubic)
        assert len(polynomial) == len(terms) and type(weight) is int and weight > 0
        for j, value in enumerate(polynomial):
            assert type(value) is int
            cubic[host][j] += weight*value
    for entry in cert.get('projected_cubic_weights', []):
        weight = entry['multiplier']
        assert type(weight) is int and weight > 0
        row = projected_row(entry, cert['graphs'])
        for j, value in enumerate(row):
            core[entry['host']][j] += weight*value
    n6 = 156*136
    stride = len(terms)
    flat = [value for row in core for value in row] + [value for row in cubic for value in row]
    parent = list(range(len(flat)))
    parent[:n6] = labels

    def find(j):
        while parent[j] != j:
            parent[j] = parent[parent[j]]
            j = parent[j]
        return j

    def join(i, j):
        i, j = find(i), find(j)
        if i != j:
            parent[j] = i

    for ci, gi in enumerate(hosts):
        for j in range(136):
            join(gi*136+j, n6+ci*stride+j)
    masks = [decode(cert['graphs'][gi], 6) for gi in hosts]
    lookup = {v: i for i, v in enumerate(masks)}
    term_id = {term: i for i, term in enumerate(terms)}
    for i, mask in enumerate(masks):
        for pi in permutations_of_edges(6):
            moved = submask(mask, pi)
            for other in (moved, moved ^ 32767):
                if other not in lookup:
                    continue
                for j, term in enumerate(terms):
                    p = term_id[tuple(sorted(pi[e] for e in term))]
                    join(n6+i*stride+p, n6+lookup[other]*stride+j)
    combined = defaultdict(int)
    groups = defaultdict(set)
    for j, weight in enumerate(flat):
        combined[find(j)] += weight
    for i in range(156):
        groups[find(i*136)].update(find(i*136+j) for j in range(1, 136))
    for ci, gi in enumerate(hosts):
        groups[find(gi*136)].update(find(n6+ci*stride+j) for j in range(1, stride))
    bounds = [combined[p] + sum(min(0, combined[j]) for j in js) for p, js in groups.items()]
    return min(bounds), max(bounds)


def verify(cert):
    bounds = grouped_residual(cert)
    assert bounds[0] > 0
    assert bounds == (cert['min_residual'], cert['max_residual'])
    print('PROJECTED CUBIC CERTIFICATE EXACTLY VERIFIED', cert['bound'], bounds,
          'projected cuts', len(cert.get('projected_cubic_weights', [])), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--projection-only', action='store_true')
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text(encoding='utf-8'))
    if args.projection_only:
        graphs = ['']*156
        for cut in data['cuts']:
            gi, code = cut['host'], cut['color_code']
            assert graphs[gi] in ('', code)
            graphs[gi] = code
            projected_row(cut, graphs)
        print('EXACT PROJECTED ROWS', len(data['cuts']), flush=True)
    else:
        verify(data)
