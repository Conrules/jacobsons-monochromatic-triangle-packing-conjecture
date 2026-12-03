"""Exact interval arithmetic for the effective blue support comparison."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import isqrt


C0 = F(19999651, 200000000)
THI = F(1, 10)


def sqrt_upper(value):
    assert value >= 0
    scale = 10**12
    a = value.numerator * scale**2
    b = value.denominator
    root = isqrt(a // b)
    return F(root + (root*root*b != a), scale)


def compare(theta, padded_defect, cells, joint=False):
    q = theta / (1-theta)
    assert F(9,10) <= q < 1
    d = 1-q
    assert q*d <= F(1,9)
    excess = padded_defect + F(1,5) - 2*C0 - 2*q*d*C0
    if excess < 0:
        return -excess
    beta = F(1,3) - q*d
    gamma = 2*d*(3*q-2)
    beta_joint = min(beta-gamma/2, F(4,9)-2*q*d-gamma)
    assert 0 < beta_joint < F(1,3)
    best = None
    for j in range(cells):
        blue_upper = excess * F(j+1,cells)
        red_upper = excess * F(cells-j,cells)
        if joint:
            # blue_upper now bounds gamma*(s-2t). The remaining budget pays
            # for both the red and blue surplus of high edges.
            edge_surplus = red_upper/beta_joint
        else:
            # 3(X-X_B) + X_B/beta is increasing in X_B.
            edge_surplus = 3*(excess-blue_upper) + blue_upper/beta
        assert edge_surplus < F(1,20)
        high_red = THI + 3*red_upper
        for k in range(cells):
            t = edge_surplus * F(k+1,cells)
            a_min = F(1,5) - sqrt_upper(F(4,5)*t)
            bad = edge_surplus * F(cells-k,cells) / a_min
            assert a_min > bad
            mu = (1-bad)/5
            spread = (sqrt_upper(t) + sqrt_upper(F(4,5))*bad)**2
            denominator = mu*mu + spread/5
            radicand = spread * high_red * (denominator-high_red/5)
            assert 5*mu*mu > high_red
            root = (mu*high_red + sqrt_upper(radicand))/denominator
            lower = F(2,5)*(1-bad)**2 - high_red - root**2/4
            upper = 2*THI + blue_upper/gamma
            gap = lower-upper
            best = gap if best is None else min(best,gap)
    assert best > 0, float(best)
    return best


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Verification requires assertions.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--theta', type=F, default=F(2478,5000))
    parser.add_argument('--padded-defect', type=F, default=F(4027,1000000))
    parser.add_argument('--cells', type=int, default=100)
    parser.add_argument('--joint', action='store_true')
    args = parser.parse_args()
    assert args.cells > 0
    gap = compare(args.theta,args.padded_defect,args.cells,args.joint)
    print('Exact effective-support comparison passed', args.theta, 'padded V', args.padded_defect,
          'gap greater than', F((gap*10**8).__floor__(),10**8))
