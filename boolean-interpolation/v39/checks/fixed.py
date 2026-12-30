"""Exact arithmetic checks for the fixed-width interpolation bounds.

Run with python3 fixed.py on Python 3.10 or newer. Only the standard
library is needed.
The finite examples use the four-element scalar extension of binary codes.
"""

from fractions import Fraction as F
from math import isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def atan_inverse(q, terms=36):
    """Enclose arctan(1/q) by consecutive alternating partial sums."""
    partial = sum(F((-1)**i, (2*i+1) * q**(2*i+1)) for i in range(terms))
    other = partial + F((-1)**terms, (2*terms+1) * q**(2*terms+1))
    return min(partial, other), max(partial, other)


def normal_tail():
    """Enclose Phi(-4) via Machin's formula and the Gaussian integral."""
    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    pi_lo, pi_hi = 16*a - 4*d, 16*b - 4*c
    scale = 10**42
    root_lo = F(isqrt(int(2*pi_lo*scale**2)), scale)
    root_hi = F(1 + isqrt(int(2*pi_hi*scale**2)), scale)
    require(0 < root_lo**2 <= 2*pi_lo < 2*pi_hi < root_hi**2,
            "square root enclosure failed")

    # Integral from 0 to 4 of exp(-x^2/2).
    # The i-th term is 4(-8)^i / (i! (2i+1)).
    # Beyond i=8 the alternating magnitudes decrease to zero.
    term, total = F(4), F(0)
    for i in range(96):
        total += term
        term *= F(-8*(2*i+1), (i+1)*(2*i+3))
    require(term > 0 and total > 0, "wrong signs for alternating tail")
    return F(1, 2) - (total+term)/root_lo, F(1, 2) - total/root_hi


def ln(x):
    """Rational enclosure from the atanh series and a geometric tail."""
    x = F(x)
    require(x > 0, "logarithm outside its domain")
    if x < 1:
        a, b = ln(1/x)
        return -b, -a
    z = (x-1)/(x+1)
    terms = 40
    total = 2*sum(z**(2*i+1)/(2*i+1) for i in range(terms))
    error = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return total, total+error


def check_constants():
    r_lo, r_hi = normal_tail()
    require(F("0.0000316712418331199") < r_lo < r_hi < F("0.0000316712418331200"),
            "Gaussian tail comparison failed")
    log_lo, log_hi = ln(2)
    alpha = F(1, 64)
    lam = F("0.005576")
    a_lo, a_hi = ln(1+lam)
    b_lo, b_hi = ln((1+lam)/(1-3*lam))
    c_lo, c_hi = ln(1+3*lam)
    # The auxiliary rate is log_4(1+3 lambda).
    # Multiply the sufficient inequality by ln 2 before bounding.
    num_lo = a_lo - alpha*c_hi - 2*(1-alpha)*r_hi*log_hi
    num_hi = a_hi - alpha*c_lo - 2*(1-alpha)*r_lo*log_lo
    low = F("0.23442166558")
    high = F("0.23442166559")
    require(0 < b_lo <= b_hi and F("0.23442") < low,
            "invalid comparison parameters")
    require(low*b_hi < num_lo <= num_hi < high*b_lo,
            "sufficient threshold outside claimed interval")


    # A second auxiliary rate, ln(1+lambda)/(2 ln(4/3)), comes from
    # applying the bounded-increment estimate twice.
    lam2 = F("0.005462")
    u_lo, u_hi = ln(1+lam2)
    v_lo, v_hi = ln((1+lam2)/(1-3*lam2))
    w_lo, w_hi = ln(F(4, 3))
    rate_lo, rate_hi = u_lo/(2*w_hi), u_hi/(2*w_lo)
    require(0 < r_hi < rate_lo <= rate_hi < 1, "invalid auxiliary rate")
    num2_lo = u_lo - 2*(alpha*rate_hi + (1-alpha)*r_hi)*log_hi
    num2_hi = u_hi - 2*(alpha*rate_lo + (1-alpha)*r_lo)*log_lo
    lower = F("0.23664610997")
    upper = F("0.23664610998")
    require(0 < v_lo <= v_hi and F("0.236646") < lower,
            "invalid second comparison parameters")
    require(lower*v_hi < num2_lo <= num2_hi < upper*v_lo,
            "second sufficient threshold outside claimed interval")

    # The expression below is ln(2) times [h_4(p) - 2(1-R)].
    def entropy_gap(p):
        x_lo, x_hi = ln(4*p)
        y_lo, y_hi = ln(4*(1-p)/3)
        return (2*r_lo*log_lo - p*x_hi - (1-p)*y_hi,
                2*r_hi*log_hi - p*x_lo - (1-p)*y_lo)

    p_lo, p_hi = F("0.24594969160582"), F("0.24594969160583")
    require(0 < p_lo < p_hi < F(1, 4), "wrong entropy branch")
    require(entropy_gap(p_lo)[1] < 0 < entropy_gap(p_hi)[0],
            "entropy root outside claimed interval")
    factor = 1-2*alpha
    require(F("0.238263") < factor*p_lo < factor*p_hi < F("0.238264"),
            "scaled ceiling outside claimed interval")
    print("For the one-step comparison at s = log_4(1+3 lambda) and lambda = 0.005576 the threshold lies in "
          "(0.23442166558, 0.23442166559).")
    print("For Theorem 7 at lambda = 0.005462 the threshold lies in "
          "(0.23664610997, 0.23664610998).")
    print("0.24594969160582 < p_- < 0.24594969160583")
    print("0.238263 < (31/32) p_- < 0.238264")


def span(words, direction):
    return words | frozenset(x ^ direction for x in words)


def binary_codes(n):
    """Generate every binary subspace at a small length."""
    small = frozenset([0])
    codes = {small}
    todo = [small]
    while todo:
        code = todo.pop()
        yield code
        for v in range(1, 1 << n):
            if v not in code:
                larger = span(code, v)
                if larger not in codes:
                    codes.add(larger)
                    todo.append(larger)


def check_code(n, code):
    """Check rank and Fourier identities and the bound at auxiliary rate 1/2."""
    masks = range(1 << n)
    dual = [a for a in masks if all((a & x).bit_count() % 2 == 0 for x in code)]
    require(len(dual)*len(code) == 1 << n, "dual cardinality failed")
    nullity = []
    for mask in masks:
        count = len({x & mask for x in code})
        rank = count.bit_length()-1
        nullity.append(mask.bit_count()-rank)


    # At t=1, the average of the sign (-1)^(x dot y on S) equals
    # the kernel fraction of the restricted bilinear form on C.
    dual_set = set(dual)
    products = [x & y for x in code for y in code]
    h, hard = [], []
    for s in masks:
        size = s.bit_count()
        kernel = sum((x & s) in dual_set for x in code)
        form_rank = len(code).bit_length() - kernel.bit_length()
        signed_count = sum((-1)**((xy & s).bit_count()) for xy in products)
        require(signed_count * 2**form_rank == len(code)**2,
                "bilinear sign average failed")
        h.append(size-form_rank)
        require(0 <= h[s] <= 2*nullity[s], "rank comparison failed")
        hard.append(sum(not (xy & s) for xy in products))

        # Z_S(1/3) = (4/3)^|S| Pr(x_i y_i = 0 for i in S).
        # Compare with thinning the t=1 polynomial on S.
        mixture, exponent = 0, 0
        a = s
        while True:
            mixture += 2**(size-a.bit_count()+h[a])
            exponent += h[a]
            if a == 0:
                break
            a = (a-1) & s
        require(4**size * hard[s] == mixture * len(code)**2,
                "thinned sign identity failed")
        require(mixture**(1 << size) <= 3**(size*(1 << size))*2**exponent,
                "bounded-increment estimate at one third failed")
        for i in range(n):
            if s & (1 << i):
                smaller = s ^ (1 << i)
                require(0 <= h[s]-h[smaller] <= 2,
                        "bilinear rank increment failed")
                require(3*hard[smaller] <= 4*hard[s] <= 4*hard[smaller],
                        "hard constraint increment failed")

    # In a binary basis of F_4 the support of a pair is its bitwise union.
    dual_weights = [(a | b).bit_count() for a in dual for b in dual]
    primal_weights = [(x | y).bit_count() for x in code for y in code]
    for denominator in (7, 3):
        # Clear the common denominator of the identities at lambda=1/denominator.
        unsigned = sum(denominator**(n-w) for w in dual_weights)
        rank_sum = sum(4**nullity[s] * (denominator-1)**(n-s.bit_count())
                       for s in masks)
        require(unsigned == rank_sum, "erasure rank identity failed")
        signed = sum((-1)**w * denominator**(n-w) for w in dual_weights)
        mass = sum((denominator-3)**(n-w) * (denominator+1)**w
                   for w in primal_weights)
        require(signed*len(code)**2 == mass, "signed Fourier identity failed")
        if denominator == 3:
            # At lambda=1/3, log_4(1+3 lambda)=1/2.
            # Exponentiating by 2^n makes the bound an integer comparison.
            require(unsigned**(1 << n) <= 3**(n*(1 << n)) * 4**sum(nullity),
                    "four-symbol noise bound failed")


def check_examples():
    count = 0
    for n in range(1, 6):
        for code in binary_codes(n):
            check_code(n, code)
            count += 1
    require(count == 464, "incomplete small-code enumeration")
    # All affine linear functions on the three-bit grid.
    affine = frozenset([0])
    for row in (0xff, 0xaa, 0xcc, 0xf0):
        affine = span(affine, row)
    check_code(8, affine)
    print("Rank, Fourier, increment and noise checks passed for 464 binary subspaces "
          "of lengths 1 through 5 and the affine code on the eight-point grid.")


if __name__ == "__main__":
    check_constants()
    check_examples()
