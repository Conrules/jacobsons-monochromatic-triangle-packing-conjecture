"""Exact enumeration and constants for the low-cover-weight graph bridge."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt


ROOTS = range(5)


def red(i, j):
    return int((i - j) % 5 in (1, 4))


def valid_attachment(word):
    return all(
        not (word[i] == word[j] == red(i, j))
        for i, j in combinations(ROOTS, 2)
    )


def verify_patterns():
    counts = Counter()
    worst = {}
    for word in product((-1, 0, 1), repeat=5):
        if not valid_attachment(word):
            continue
        k = sum(color >= 0 for color in word)
        counts[k] += 1
        forbidden = [
            {word[l] for l in ROOTS if l != j and word[l] == red(j, l)}
            for j in ROOTS
        ]
        if k == 4:
            missing = word.index(-1)
            assert all(word[j] == red(missing, j) for j in ROOTS if j != missing)
        scores = []
        for i in ROOTS:
            positive = sum(
                1 - red(i, j) not in forbidden[j] for j in ROOTS if j != i
            )
            negative = int(len(forbidden[i]) == 2)
            scores.append(positive - negative)
        minimum = min(scores)
        assert k <= 4 and minimum <= 4 - k
        worst[k] = max(minimum, worst.get(k, -5))
    assert counts == {0: 1, 1: 10, 2: 30, 3: 30, 4: 5}
    assert worst == {0: 4, 1: 3, 2: 2, 3: 1, 4: -1}
    for i, j in combinations(ROOTS, 2):
        assert sum(
            red(i, l) == red(j, l) == 1 - red(i, j)
            for l in ROOTS if l not in (i, j)
        ) == 1
    print('PARTIAL_ATTACHMENTS_EXACT', dict(sorted(counts.items())), worst)


def verify_constants():
    epsilon = Fraction(1, 205000)
    deviation = Fraction(1, 500)
    deficit = epsilon / (Fraction(1, 5) - deviation)
    largest = Fraction(1, 5) + deviation
    smallest = Fraction(1, 5) - deviation - deficit
    wrong = epsilon / 2 + (2 * largest + Fraction(1, 5) - smallest) * deficit
    wrong += Fraction(2, 5) * deficit**2
    assert epsilon < Fraction(1, 20)
    assert deviation**2 > Fraction(4, 5) * epsilon
    assert smallest > 0
    assert deviation + deficit < Fraction(317, 100000)
    assert wrong < Fraction(1, 80000)
    assert Fraction(3, 616000) + Fraction(1, 10**9) < epsilon
    print('EDIT_BOUND_EXACT', wrong, 'margin', Fraction(1, 80000) - wrong)
    print('NEAR_INTEGER_THRESHOLD_EXACT', Fraction(1, 616000))


def verify_degree_charge_constants():
    epsilon = Fraction(1, 90000)
    deviation = Fraction(3, 1000)
    lower_greedy_mass = Fraction(1, 5) - deviation
    deficit = epsilon / lower_greedy_mass
    largest = Fraction(1, 5) + deviation
    smallest = lower_greedy_mass - deficit
    threshold = Fraction(17, 4000)
    charge = Fraction(31, 50)

    missing_good_cross = epsilon / 2 + deficit / 5
    labelled_error = Fraction(1, 5) + 6 * threshold - smallest
    small_degree = 3 * largest + 4 * threshold + deficit
    root_degree = 1 - largest - deficit
    degree_gap = root_degree - small_degree
    unlabelled_error = Fraction(1, 5) + small_degree - Fraction(3, 5)
    unlabelled_error -= Fraction(2, 5) * deficit
    wrong = (Fraction(1, 2) + charge) * epsilon + Fraction(2, 5) * deficit**2

    assert deviation**2 > Fraction(4, 5) * epsilon
    assert smallest > 2 * threshold
    assert threshold**2 > missing_good_cross
    assert degree_gap > 0
    assert labelled_error < charge * lower_greedy_mass
    assert unlabelled_error < charge * (lower_greedy_mass + degree_gap)
    assert deviation + deficit < Fraction(317, 100000)
    assert wrong < Fraction(1, 80000)
    assert Fraction(3, 271000) + Fraction(1, 10**8) < epsilon
    print('DEGREE_CHARGE_EXACT', wrong, 'margin', Fraction(1, 80000) - wrong)
    print('REFINED_NEAR_INTEGER_THRESHOLD_EXACT', Fraction(1, 271000))


def verify_variance_bands():
    epsilon = Fraction(1, 37600)
    endpoints = [Fraction(x, 10**7) for x in (0, 9, 43, 115, 188)] + [epsilon]
    bands = [
        ('0.00085', '0.00634', '0.620', '0.001', '0.000034'),
        ('0.00186', '0.00627', '0.633', '0.002', '0.0000302'),
        ('0.00304', '0.00602', '0.648', '0.00317', '0.000026'),
        ('0.00388', '0.00538', '0.651', '0.004', '0.000023'),
        ('0.00462', '0.00465', '0.651', '0.005', '0.0000198'),
    ]
    for band, (lower, upper) in zip(bands, zip(endpoints, endpoints[1:])):
        deviation, threshold, charge, local_u, local_delta = map(Fraction, band)
        lower_greedy_mass = Fraction(1, 5) - deviation
        remaining = epsilon - lower
        deficit = remaining / lower_greedy_mass
        largest = Fraction(1, 5) + deviation
        smallest = lower_greedy_mass - deficit
        degree_gap = 1 - largest - deficit - (3 * largest + 4 * threshold + deficit)
        labelled_error = Fraction(1, 5) + 6 * threshold - smallest
        unlabelled_error = Fraction(1, 5) + 3 * largest + 4 * threshold
        unlabelled_error -= Fraction(3, 5) * (1 - deficit)
        wrong = (Fraction(1, 2) + charge) * remaining + deviation * deficit
        wrong += Fraction(2, 5) * deficit**2

        assert 0 <= lower < upper <= epsilon
        assert deviation**2 > Fraction(4, 5) * upper
        assert smallest > 2 * threshold
        assert threshold**2 > epsilon / 2 + deficit / 5
        assert degree_gap > 0
        assert labelled_error < charge * lower_greedy_mass
        assert unlabelled_error < charge * (lower_greedy_mass + degree_gap)
        assert deviation + deficit < local_u
        assert wrong < local_delta
        print('VARIANCE_BAND_EXACT', lower, upper, 'edit_margin', local_delta - wrong)

    assert Fraction(3, 113000) + Fraction(1, 10**8) < epsilon
    print('VARIANCE_BAND_NEAR_INTEGER_THRESHOLD_EXACT', Fraction(1, 113000))


def rational_sqrt_above(value):
    scale = 10**9
    return Fraction(isqrt(value.numerator * scale**2 // value.denominator) + 1, scale)


def verify_improved_local_envelope():
    epsilon = Fraction(1, 17900)
    intervals = 10000
    pairs = [(Fraction(u), Fraction(delta)) for u, delta in [
        ('0.001', '0.000074'), ('0.002', '0.000068'),
        ('0.00317', '0.000062'), ('0.004', '0.000057'),
        ('0.005', '0.000052'), ('0.0061', '0.0000464'),
        ('0.007', '0.000040'), ('0.008', '0.0000305'),
    ]]
    use = Counter()
    min_margin = Fraction(1)
    for i in range(intervals):
        lo, hi = epsilon * i / intervals, epsilon * (i + 1) / intervals
        v = rational_sqrt_above(Fraction(4, 5) * hi)
        d = Fraction(1, 5) - v
        B = (epsilon - lo) / d
        a = Fraction(1, 5) + v
        s = d - B
        h = rational_sqrt_above(epsilon / 2 + B / 5)
        ell = 1 - a - B - (3 * a + 4 * h + B)
        c = max((Fraction(1, 5) + 6 * h - s) / d,
                (Fraction(1, 5) + 3 * a + 4 * h - Fraction(3, 5) * (1 - B)) / (d + ell))
        wrong = (Fraction(1, 2) + c) * (epsilon - lo) + v * B + Fraction(2, 5) * B**2
        assert v**2 > Fraction(4, 5) * hi
        assert d > 0 and s > 2 * h and ell > 0
        assert h**2 > epsilon / 2 + B / 5
        eligible = [(u, delta) for u, delta in pairs if v + B < u and wrong < delta]
        assert eligible, (i, lo, hi, v+B, wrong)
        selected = eligible[0]
        use[selected] += 1
        min_margin = min(min_margin, selected[1] - wrong)

    assert Fraction(2, 35900) + Fraction(1, 10**8) < epsilon
    print('IMPROVED_ENVELOPE_EXACT', 'intervals', intervals, 'epsilon', epsilon,
          'minimum_edit_margin', min_margin)
    print('IMPROVED_ENVELOPE_USED', [(str(u), str(delta), n) for (u, delta), n in sorted(use.items())])
    print('IMPROVED_RANDOM_THRESHOLD_NONINTEGRALITY', Fraction(1, 35900))


if __name__ == '__main__':
    verify_patterns()
    verify_constants()
    verify_degree_charge_constants()
    verify_variance_bands()
    verify_improved_local_envelope()
