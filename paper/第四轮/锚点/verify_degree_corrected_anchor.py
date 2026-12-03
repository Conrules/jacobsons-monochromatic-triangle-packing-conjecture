"""Rational numerical bootstrap for the degree-corrected C5 anchor."""

from fractions import Fraction as F


def floor_grid(value, denominator=10**12):
    return F((value * denominator).__floor__(), denominator)


def ceil_grid(value, denominator=10**12):
    return -floor_grid(-value, denominator)


def bounds(d, root_weight=F(53, 1000)):
    k = F(1, 10**12)
    lower_cost = F(49999120147, 500000000000)
    cost_gap = F(1, 5) - 2*lower_cost
    w = root_weight + 100*d + k
    c = 1-w-5*d
    c1 = 1-w-30*d
    assert 0 < c1 <= c <= 1 and 3*c-5*d >= c1

    # m is a lower bound on each good class; total_deviation is an upper
    # bound on their L1 distance from (1/5,...,1/5).
    m, total_deviation = F(0), F(2)
    for _ in range(40):
        error = 5*d*total_deviation+k/2
        new_min = F(1, 5)-cost_gap-11*d-(1-4*m)*w-(2+1/c)*error
        m = max(m, floor_grid(new_min),
                floor_grid(F(1, 5)-(total_deviation+error/c)/2))
        assert m <= F(1, 5)
        total_deviation = min(total_deviation, 2-10*m)
        if m == 0:
            continue
        error = 5*d*total_deviation+k/2
        max_laplacian_degree = w+30*d+2*error/m
        row_error_factor = 4/c1+2*(1-m)
        mass_error_factor = 3+(5+5*d)/c+2*row_error_factor/m
        denominator = 1-2*max_laplacian_degree-5*d*mass_error_factor
        if denominator > 0:
            upper = (4*d+5*cost_gap+mass_error_factor*k/2+k/m)/denominator
            total_deviation = min(total_deviation, ceil_grid(upper))

    error = 5*d*total_deviation+k/2
    bad = error/c
    part = (total_deviation+bad)/2
    wrong = 2*error/c1
    return part, wrong, m, total_deviation


LOCAL_NEIGHBOURHOODS = tuple(
    (F(u), F(delta)) for u, delta in (
        ('.001', '.000121'), ('.002', '.000111'), ('.00317', '.0001005'),
        ('.004', '.000093'), ('.005', '.0000835'), ('.0053', '.0000804'),
        ('.0061', '.0000705'), ('.007', '.0000574'), ('.008', '.0000412'),
        ('.009', '.0000235'), ('.010', '.0000045'),
    )
)


def sector_bounds(d, hlo, hhi, witness):
    """The selected root has H in [hlo,hhi] and F-100t <= witness."""
    k = F(1, 10**12)
    gap = F(1, 5)-2*F(49999120147, 500000000000)
    w = witness-10*hlo+k
    alpha = 5*min(d, (hhi+5*d)/2)
    beta = 5*d
    c = 1-w-5*d
    c1 = 1-w-30*d
    assert 0 < c1 <= c <= 1 and 3*c-5*d >= c1
    assert 0 < 1-w-10*d
    m, total, largest = F(0), F(2), F(1)

    for _ in range(40):
        e0 = alpha*total+k/2
        largest = min(largest, ceil_grid((F(1, 5)+d+e0)/(1-w-10*d)),
                      F(1, 5)+total/2, 1-4*m)
        positive = max(F(0), *(min(j*(largest-F(1, 5)), 1-F(j, 5),
                                   (j+10)*d+min(2, j)*largest*w+e0)
                               for j in range(1, 5)))
        total = min(total, ceil_grid(2*positive+e0/c))
        e0 = alpha*total+k/2
        new_min = F(1, 5)-gap-11*d-largest*w-(2+1/c)*e0
        m = max(m, floor_grid(new_min),
                floor_grid(F(1, 5)-(total+e0/c)/2))
        assert m <= F(1, 5)
        total = min(total, 2-10*m)
        if not m:
            continue
        e0 = alpha*total+k/2
        max_degree = w+30*d+2*e0/m
        c0 = (5+5*d)/c+(6/c1+4*(1-m))/m
        c_other = 3+2/(m*c1)
        denominator = 1-2*max_degree-alpha*c0-beta*c_other
        if denominator > 0:
            bound = (4*d+5*gap+(c0+c_other)*k/2+k/m)/denominator
            total = min(total, ceil_grid(bound))

    e0 = alpha*total+k/2
    e1 = beta*total+k/2
    bad = e0/c
    row_error = (e1+3*e0)/c1+2*(1-m)*e0+k/2
    part = (total+bad)/2
    wrong = (e1+3*e0)/(2*c1)
    if m:
        max_degree = w+30*d+2*e0/m
        denominator = 1-2*max_degree-5*d
        if denominator > 0:
            supremum = (5*largest*d+gap+e0/c+k/2+row_error/m)/denominator
            part = min(part, supremum+bad)
    return part, wrong


def sector_check(d, witness, count=100):
    best = F(0)
    for i in range(count):
        lo, hi = ((F(10*j, count)-5)*d for j in (i, i+1))
        if witness-10*lo+F(1, 10**12) < 0:
            continue
        part, wrong = sector_bounds(d, lo, hi, witness)
        ratio = min(max(part/u, wrong/delta) for u, delta in LOCAL_NEIGHBOURHOODS)
        best = max(best, ratio)
    return best


if __name__ == '__main__':
    d = F(728, 10**6)
    part, wrong, m, total_deviation = bounds(d)
    assert part < F(4, 1000) and wrong < F(57, 10**6)
    print('minimum original good class', m)
    print('L1 deviation upper bound', total_deviation)
    print('final class deviation', ceil_grid(part), float(part))
    print('final unordered wrong density', ceil_grid(wrong), float(wrong))
    threshold = 1/(2+10*d)
    print('excluded theta >=', threshold, float(threshold))

    d = F(867, 10**6)
    ratio = sector_check(d, F(53, 1000)+50*d)
    assert ratio < 1
    print('largest local ratio from 100 sectors', ceil_grid(ratio), float(ratio))
    threshold = 1/(2+10*d)
    print('improved excluded theta >=', threshold, float(threshold))
