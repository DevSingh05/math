"""Cross-check the signed-divisor transform using exact rational arithmetic."""
from fractions import Fraction
from math import comb


def direct(n):
    # n! [x^n](exp(x)-1)^j, by binomial expansion into exponentials.
    powers = [sum((-1)**(j-h)*comb(j,h)*h**n for h in range(j+1))
              for j in range(n+1)]
    return sum(Fraction((-1)**(m+1)*powers[k*m], k*m)
               for k in range(1,n+1) for m in range(1,n//k+1))


def run(limit=36):
    initial = [0,1,1,5,19,89,691,7265,74299,722489]
    weights = [0,1]
    for n in range(1,limit+1):
        signed = [sum((-1)**(d+1) for d in range(1,j+1) if j%d == 0)
                  for j in range(n+1)]
        value = sum(x*y for x,y in zip(signed,weights))
        assert direct(n) == value
        if n < len(initial):
            assert value == initial[n]
        previous = weights+[0]
        weights = [0]+[j*previous[j]+(j-1)*previous[j-1] for j in range(1,n+2)]
    print(f"Exact original-series and divisor-transform coefficients agree for n=1 through {limit}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
