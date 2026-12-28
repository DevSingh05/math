"""Integer and rational checks for the weighted support proof. Run with assertions."""
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, isqrt


def numeric_constants():
    assert pow(3, 200) < pow(2, 317)
    assert F(12, 1024) + F(1023, 1024)*F(317, 200) < F(1596, 1000)
    assert F(1596, 1000)*F(16, 13) < F(1965, 1000)
    assert 2 - F(1965, 1000) - F(2, 64) == F(3, 800)
    # pi < 22/7. Majorize the exponential series after 12 terms.
    upper_e = sum(F(1, factorial(i)) for i in range(13)) + F(14, 13*factorial(13))
    assert upper_e < 4
    assert F(2, 1)/F(22, 7) > (F(418, 10**8)*64*upper_e**8)**2
    print("Entropy, union bound and leading width constants passed.")


def geometric_checks(max_n):
    cases = 0
    for t in range(1, max_n):
        cumulative = 0
        ratio = []
        for i in range(max_n+1):
            cumulative += comb(t, i)
            ratio.append(F(comb(t, i), cumulative))
            x = F(i, t+1)
            assert ratio[i] >= 1-x-2*x*x
        for m in range(1, max_n-t+1):
            for k in range(m//2+1):
                masses = [comb(m, k-i) for i in range(k+1)]
                total = sum(masses)
                mu = F(k, m-2*k+1)
                assert sum(i*a for i, a in enumerate(masses)) <= mu*total
                assert sum(i*i*a for i, a in enumerate(masses)) <= (mu+2*mu*mu)*total
                exact = sum(a*ratio[i] for i, a in enumerate(masses))/total
                lower = 1-mu/(t+1)-2*(mu+2*mu*mu)/(t+1)**2
                assert exact >= lower
                cases += 1
    print("Exact quadratic and moment checks passed for", cases, "triples (t,m,k).")


def certificate(w, exceptional):
    # d=floor(D/2-2 sqrt(w)), t=floor(2 sqrt(w)), with exact rounding.
    n = w - len(exceptional)
    D = n + sum(exceptional)
    t = isqrt(4*w)
    d = (D - (1 + isqrt(16*w-1))) // 2
    m = n-t
    counts = Counter({0: 1})
    for a in exceptional:
        counts.update({j+a: c for j, c in counts.items()})
    b = [sum(comb(t, l) for l in range(i+1)) for i in range(t+1)]
    B = s = 0
    factors = []
    weighted = F(0)
    for j, multiplicity in counts.items():
        k = d-j
        assert 0 <= k <= m
        N = comb(n, k)
        term = S = 1
        for l in range(1, k+1):
            term = term*(m+1-l)//l
            S += term
        B += multiplicity*N
        s += multiplicity*S
        factors.append(sum(F(comb(m, k-i)*comb(t, i), b[i]*N)
                           for i in range(min(t, k)+1)))
        weighted += multiplicity*N*factors[-1]
    # Lemma 2 gives entropy / B <= (1596/1000)/gamma.
    gamma = B*min(factors)/s
    # Also charge the entropy missing from 2 bits per coefficient pair.
    deficit = (2*weighted - s*F(1596, 1000))/max(factors)
    exponent = min(F(1596, 1000)/gamma, 2-deficit/B)
    # At finite w enlarge the domain if needed to meet the absolute width.
    threshold = 1 << (2*w)
    least = isqrt(threshold//(250000**2*w))
    if (least*250000)**2*w < threshold:
        least += 1
    width = max(B//64, least)
    passed = (width > 0 and 2*width + exponent*B < 2*B)
    meets_size = (250000*width)**2*w >= threshold
    print(f"w={w:5} weights={str(exceptional):15} d={d:5} t={t:4} "
          f"factor={float(gamma):.7f} exponent={float(exponent):.7f} "
          f"width/B={float(F(width,B)):.7f} certified={passed and meets_size}")
    if w == 32 and not exceptional:
        assert (d, t, B, width) == (4, 11, 35960, 3038)
        assert gamma > F(979, 1000) and exponent < F(1631, 1000)
    return passed, meets_size


if __name__ == "__main__":
    numeric_constants()
    geometric_checks(64)
    print("Finite sufficient conditions, compared as fractions. Decimals are rounded.")
    for window in [(32, ()), (40, ()), (64, ()), (128, ()), (256, ()), (1024, ()),
                   (256, (2,)), (1024, (2,)), (4096, (2,)), (4096, (2, 2)),
                   (4096, (3,)), (4096, (2, 3))]:
        passed, meets_size = certificate(*window)
        assert passed and meets_size

