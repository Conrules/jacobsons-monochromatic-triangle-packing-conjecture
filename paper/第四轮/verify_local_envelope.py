"""Exact rational verification of the fourth-round local packing constants."""
from fractions import Fraction
import json
from pathlib import Path


def verify(u, delta, gamma, limit, beta=Fraction(5, 6), cap=Fraction(3)):
    one_fifth = Fraction(1, 5)
    s = one_fifth - u - limit
    a = one_fifth + u + limit
    s3 = one_fifth - Fraction(2, 3) * (u + limit)
    margins = {
        'H_below_gamma': gamma - limit,
        'crude_limit_below_gamma': gamma**2 - 2 * delta,
        'refined_exceptional_bound': gamma * limit - limit**2 / 2 - delta,
        'minimum_good_part': s,
        'easy_three_part_bound': s3,
        'reserve_denominator': s - 2 * beta * (gamma + limit),
        'easy_packing': s * (3 * s3 - (3-cap)*a) / 2 - delta - limit**2 - Fraction(1, 20),
    }
    for name, b in [('zero', Fraction(0)), ('H', limit)]:
        denominator = s - 2 * beta * (gamma + limit - b)
        margins[f'reserve_{name}'] = 1 - beta * (a - b) / denominator - b / s
        eta = Fraction(3, 10) * (gamma - limit) / a - (delta + (limit - b)**2) / s**2
        margins[f'payment_{name}'] = 2 * eta - b / s
    assert all(value > 0 for value in margins.values()), margins
    return {key: str(value) for key, value in margins.items()}


if __name__ == '__main__':
    choices = [
        ('0.001', '0.000034', '0.01126', '0.00360'),
        ('0.002', '0.0000302', '0.01061', '0.00339'),
        ('0.00317', '0.000026', '0.00984', '0.00315'),
        ('0.004', '0.000023', '0.00930', '0.00294'),
        ('0.00425', '0.0000224', '0.00914', '0.00293'),
        ('0.005', '0.0000198', '0.00864', '0.00274'),
    ]
    out = []
    for params in choices:
        out.append({'parameters': params, 'positive_margins': verify(*map(Fraction, params))})
    u, delta, bound = map(Fraction, ('0.00425', '0.0000224', '0.2094'))
    assert bound * (bound - Fraction(1, 5))**2 > Fraction(4, 5) * delta
    assert u**2 > Fraction(4, 5) * delta
    assert Fraction(4, 25) > 2 * u
    assert u > Fraction(5, 3) * delta
    assert Fraction(3, 5) * 312500 == 187500
    assert 2 * bound * 312500 == 130875
    assert delta * 312500 == 7
    assert delta / (4 * bound) == Fraction(7, 261750)
    improved = [
        ('0.001', '0.000074', '0.0167', '0.0053'),
        ('0.002', '0.000068', '0.016', '0.00505'),
        ('0.00317', '0.000062', '0.01529', '0.00482'),
        ('0.004', '0.000057', '0.01472', '0.00460'),
        ('0.005', '0.000052', '0.01404', '0.00440'),
        ('0.0053', '0.0000505', '0.01386', '0.00433'),
        ('0.0061', '0.0000464', '0.01378', '0.00394'),
        ('0.007', '0.000040', '0.0145', '0.00312'),
        ('0.008', '0.0000305', '0.0154', '0.00213'),
    ]
    for params in improved:
        out.append({'parameters': params, 'beta': '773/1000', 'cap': '11/4',
                    'positive_margins': verify(*map(Fraction, params), Fraction(773, 1000), Fraction(11, 4))})
    u, delta, bound = map(Fraction, ('0.0061', '0.0000464', '0.2132'))
    assert bound * (bound - Fraction(1, 5))**2 > Fraction(4, 5) * delta
    assert u**2 > Fraction(4, 5) * delta
    assert Fraction(4, 25) > 2 * u
    assert u > Fraction(5, 3) * delta
    assert Fraction(3, 5) * 625000 == 375000
    assert 2 * bound * 625000 == 266500
    assert delta * 625000 == 29
    assert delta / (4 * bound) == Fraction(29, 533000)
    u, delta, bound = map(Fraction, ('0.0053', '0.0000505', '0.2114'))
    assert bound * (bound - Fraction(1, 5))**2 > Fraction(8, 15) * delta
    assert u > Fraction(5, 3) * delta
    assert (u - Fraction(5, 3) * delta)**2 > Fraction(8, 15) * delta
    assert Fraction(3, 5) * 2000000 == 1200000
    assert Fraction(3, 2) * bound * 2000000 == 634200
    assert delta * 2000000 == 101
    assert delta / (3 * bound) == Fraction(101, 1268400)
    path = Path(__file__).with_name('local_envelope_verified.json')
    path.write_text(json.dumps(out, indent=2), encoding='utf-8')
    print(f'{len(out)} local parameter sets verified exactly with Fraction')
