"""Exact regression checks for finite traces, using Python integers and fractions."""
from fractions import Fraction as Q
from math import factorial, prod
from itertools import product


def hardy():
    # Test the endpoint term as well as the iterated constant.
    checks = 0
    for p in range(1, 12):
        constant = prod(Q(2, 2*j-1)**2 for j in range(1, p+1))
        for exponent in range(p, p+30):
            integral = Q(1, 2*(exponent-p)+1)
            derivative = prod(range(exponent-p+1, exponent+1))
            assert integral <= constant * derivative**2 * integral
            assert (2*p-1)*integral == -1 + 2*exponent*integral
            checks += 1
    return checks


def solve(width, target):
    # Alternating couplings of size exactly the source width.
    x = list(target)
    for i in reversed(range(len(x))):
        x[i] -= sum((-1)**(i+j)*width[j]*x[j] for j in range(i+1, len(x)))
    return x


def finite():
    checks = 0
    for n in (1, 2, 4, 9, 20):
        for times in ([Q(1,2**i) for i in range(n+1)],
                      [Q(1,i+1) for i in range(n+1)],
                      [Q(1,2**(i//2))*(1-Q(1,2**((i+2)**2))*(i%2)) for i in range(n+1)]):
            gaps = [a-b for a,b in zip(times,times[1:])]
            widths = [min(gaps[:i+1])/8 for i in range(n)]
            assert min(widths) > 0 and sum(widths) <= Q(1,8)
            assert all(i*w <= sum(widths) for i,w in enumerate(widths))
            for r in range(5):
                y = [Q((i+r)%5-2,7) for i in range(n)]
                x = solve(widths,y)
                for j in range(n):
                    assert x[j:] == solve(widths[j:],y[j:])
                    assert y[j] == x[j]+sum((-1)**(i+j)*widths[i]*x[i] for i in range(j+1,n))
                    checks += 1
                for q in range(4):
                    weights = [s**(-2*q) for s in widths]
                    sx = sum(w*u*u for w,u in zip(weights,x))
                    sy = sum(w*u*u for w,u in zip(weights,y))
                    assert sx/4 <= sy <= 9*sx/4
                    tails = [sum(z*z for z in x[j:]) for j in range(n)]
                    assert sx == weights[0]*tails[0] + sum(
                        (weights[j]-weights[j-1])*tails[j] for j in range(1,n))
                    checks += 1
    return checks


def derivative(poly, x, k):
    return sum(Q(factorial(i),factorial(i-k))*p*x**(i-k)
               for i,p in enumerate(poly) if i>=k)


def newton(poly, nodes):
    tab = [derivative(poly,x,0) for x in nodes]
    ans = [tab[0]]
    for k in range(1,len(nodes)):
        tab = [(tab[i+1]-tab[i])/(nodes[i+k]-nodes[i]) if nodes[i+k]!=nodes[i]
               else derivative(poly,nodes[i],k)/factorial(k)
               for i in range(len(nodes)-k)]
        ans.append(tab[0])
    return ans


def clusters():
    checks = 0
    for count, repeats, q in product((2,3,4), (1,2,3), (0,8,50,200)):
        gap = Q(1,2**q) if q else Q(0)
        nodes = [1-i*gap for i in range(count) for _ in range(repeats)]
        poly = [Q((-1)**i*(2*i+1),i+1) for i in range(len(nodes))]
        coeff = newton(poly,nodes)
        for j in range(len(nodes)+1):
            u = Q(j+1,5)
            val = sum(c*prod(u-z for z in nodes[:k]) for k,c in enumerate(coeff))
            assert val == derivative(poly,u,0)
            checks += 1
        # Verify the Hermite limit and the simplex Lipschitz constant.
        for k,c in enumerate(coeff):
            d = sum(abs(p)*Q(factorial(i),factorial(i-k-1))
                    for i,p in enumerate(poly) if i>k)
            assert abs(c-derivative(poly,1,k)/factorial(k)) <= (count-1)*gap*d/factorial(k)
            checks += 1
    return checks


def scales():
    checks = 0
    for m in range(7):
        a = m+40
        for i in range(1,6):
            s,t = Q(1,4**i),Q(1,4**(i-1))
            for j,k in product(range(5),range(m+1)):
                # s and t are square roots of source and receiver widths.
                leak = s**(2*(a-3))*s**(2*(3-k))*t**(2*(3-a+k)-j)
                assert leak == s**2*t**(4-j)*(s/t)**(2*(a-1-k)) <= s**2
                assert 4*(a-k-12) - (2*(a-3-k)+j) >= 2*(a-m-23)
                checks += 1
    return checks


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled')
    print(hardy(), 'one-dimensional power tests')
    print(finite(), 'finite response and weighted tail tests')
    print(clusters(), 'confluent interpolation and stability tests')
    print(scales(), 'scale and exponent tests')
