"""Rational checks for the integrated sign estimate and selector prefixes."""
from fractions import Fraction as Q


def exp_bounds(x):
    """Taylor lower bound and geometric-remainder upper bound for exp(x)."""
    x = Q(x)
    assert 0 <= x <= 40
    term = total = Q(1)
    for k in range(1, 101):
        term *= x / k
        total += term
    ratio = x / 101
    return total, total + term * ratio / (1 - ratio)


def density_bounds(x2):
    # 3.14 < pi < 22/7 gives .398 < 1/sqrt(2 pi) < .400.
    assert Q('.398')**2 * 2 * Q(22, 7) < 1 < Q('.400')**2 * 2 * Q('3.14')
    low, high = exp_bounds(x2 / 2)
    return Q('.398') / high, Q('.400') / low


def tail_bounds(x):
    """Mills inequalities for Phi(-x)."""
    x = Q(x)
    assert x > 0
    low, high = density_bounds(x*x)
    return x * low / (1 + x*x), high / x


def check():
    e = Q('1e-39')
    R_min, R_max = tail_bounds(4)
    S_min = Q('5e-5')
    assert R_min > Q('2.5e-5') and R_max < Q('.001')
    assert 2*R_min - 5*e > S_min
    beta_min = Q('.499')
    # G(R) > 1/2, g(Y) <= 1, .499 < beta <= .5.
    assert (Q('.5') - Q('.001') / beta_min) / Q('.5') > Q('.9')
    assert 3 - 1 / beta_min > Q('.9')
    assert 2 / beta_min < 5
    assert 3 * 2 * e / S_min == Q('1.2e-34')
    assert 7 * e / S_min + Q('1.2e-34') == Q('2.6e-34')
    assert tail_bounds('7.79')[1] < 2 * tail_bounds('7.83')[0]
    error = Q('1e-33')
    assert 2 * Q('2.6e-34') + Q('1.2e-34') < error
    print("support size, rank endpoints and shift comparisons verified")

    K = Q('.02')
    assert 8 + 1 / Q('7.79') < 10
    d = Q('1e-15')
    slack = Q('3e-33')
    assert 2 * error + K * density_bounds(Q('7.79')**2)[1] < d
    assert 2 * error + K * 10 * error < slack
    r = Q('.1')
    assert r*r * 2 * d * slack < Q('3e-25')**2
    print("integrated sign bound verified")

    s2 = 1 - r*r
    mu = Q('4.2') / s2
    delta2 = r*r / s2
    assert Q('3.8') + r*4 == Q('4.2')
    assert Q('3.82') + 4 + r*Q('4.4') == Q('8.26')
    assert 4 - mu + 8*delta2 < 0
    assert (4 - mu + 8*delta2)**2 > Q('1.6')**2 * delta2
    assert Q('6e-24') + 2*e/S_min + Q('1.2e-34') < Q('7e-24')
    # Exponential majorant covers the lower tail X <= -4.
    assert density_bounds(Q(64))[0] / 8 * 2**64 > 1
    exponent = 8*(mu - Q('4.0001')) - 32*delta2
    loss = density_bounds(Q(64))[1] / 8 / exp_bounds(exponent)[0] * tail_bounds('1.6')[1]
    assert Q('7e-24') + loss < Q('1e-17')
    assert R_max < Q('3.5e-5')
    assert tail_bounds('4.1')[0] - tail_bounds('4.4')[1] > Q('1.4e-5')
    x2 = Q('8.26')**2 / s2
    assert x2 > Q('8.30')**2
    assert density_bounds(x2)[0] * Q('8.30') / (1+x2) > Q('5e-17')
    prefix = Q('3e-22')
    assert Q('1.4e-5') * Q('5e-17') - Q('3.5e-5') * Q('1e-17') - error > prefix
    assert prefix * Q('.1') * K == Q('6e-25')
    print("slice transfer, normal tails and rectangle gap verified")


def check_direct():
    u = Q('1e-79')
    eta = 10**20 * u
    zeta = 10**7 * eta
    assert eta == Q('1e-59') and zeta == Q('1e-52')
    # Masses divided by sigma.
    mass_min = Q('1e-5')
    assert Q('2.5e-5')/2 - 10*zeta > mass_min
    ratio = zeta/mass_min
    assert ratio == Q('1e-47')
    # Binary entropy at v <= 2^-10^8 is below H(2^-100).
    # H(2^-100) <= (100+2) 2^-100 by -ln(1-x) <= x/(1-x).
    assert (Q('.5') - Q('1e-12')) * (1 - Q(102, 2**100)) > Q('.5') - Q('1e-10')
    # phi(.0001) > .39 by phi(0) > .398 and exp(-x) >= 1-x.
    assert Q('.398') * (1 - Q('.0001')**2/2) > Q('.39')
    assert Q('.39') * Q('.0001') - Q('1e-10') > Q('3e-5')
    assert 20*10**6 / Q('3e-5') < 7*10**11
    assert (7*10**11*zeta + 4*eta) / mass_min < Q('1e-35')
    # Curvature on [.44,.5], with ln 2 > 2/3.
    assert 1 / (Q(2, 3) * Q('.44') * Q('.56')) < 8
    assert 8 * Q('1e-12') < Q('1e-11')
    square = 2 * 10**7 * ratio
    assert square < Q('2e-20')**2
    assert Q('6e-24') + Q('1e-11')*Q('2e-20') + 4*square + 4*ratio < Q('6.1e-24')
    # Bounds needed in the integrated comparison.
    low = Q('3e-35')
    high = low + 6*ratio
    assert low + 2*high < Q('1e-33')
    assert Q('6.1e-24') + low < Q('7e-24')
    print("site-dependent Gaussian shifts, clipping and rank shortfalls verified")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    check()
    check_direct()
