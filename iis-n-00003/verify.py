"""Check the strip criterion and the sharp half-window example by exact arithmetic."""
from math import comb, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def check():
    for k in range(10, 43):
        for n in range(2*k, k*k):
            binomial = comb(n, k)
            for p in range(k//2+1, k):
                j = n//p+1
                strip = n < j*p <= n+2*p-k
                assert strip == (n%p >= k-p)
                if prime(p) and binomial%p:
                    assert strip
    for k in range(10, 260):
        for h in range(1, k//4+1):
            n = 2*k+2*h
            for p in range(k//2+1, (k+2*h)//2+1):
                if prime(p):
                    assert (n%p < k-p) == (2*p <= k+h)
    for k in range(40, 180):
        for h in (2, 4, 7):
            points = [p for p in range(k//2+1, (k+2*h)//2+1) if prime(p)]
            for q in points:
                n = k+2*q
                bad = {p for p in points if comb(n,k)%p}
                shell = {p for p in points if k+2*q < 4*p and p <= q}
                # Extra bands are excluded when the admissible j interval has length < 1.
                if 2*(n+2*h)*(k+2*h)-2*n*k < k*(k+2*h):
                    assert bad == shell
    print("Strip, half-window and prime-shell checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
