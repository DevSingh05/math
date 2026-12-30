"""Section 11. Expand the sign polynomial and bracket its zero over Q."""

from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def sign_polynomial(a):
    z = a**2 + (1 - a)**2
    y = (4*a**2 - 3*a**4)*(2 - a**2) + (4 - a**2)*z
    return 9*a**2*(2 - a**2)**3 - y**2


def verify():
    # Both sides are polynomials of degree at most 12 after clearing
    # denominators. Equality at thirteen distinct integers is sufficient.
    coeff = (250848, 344736, -15990696, -122064408, -445510125,
             -1004110020, -1522535454, -1607549976, -1190316303,
             -608362164, -205018128, -41098104, -3720087)
    assert all(x > 0 for x in coeff[:2]) and all(x < 0 for x in coeff[2:])
    for u in range(13):
        a = F(2 + 3*u, 3 + 3*u)
        assert (3 + 3*u)**12 * sign_polynomial(a) == sum(
            c*u**i for i, c in enumerate(coeff)
        )

    lo, hi = F(695210064, 10**9), F(695210065, 10**9)
    assert sign_polynomial(lo) > 0 > sign_polynomial(hi)
    assert F(25834148, 10**8) < (1 - hi**2)/2 < (1 - lo**2)/2 < F(25834149, 10**8)
    assert F(263556, 10**6) < (1 - F(2, 3)**2)/2
    print("Polynomial identity and unique sign change checked")
    print("0.25834148 < r_s < 0.25834149")


if __name__ == "__main__":
    verify()
