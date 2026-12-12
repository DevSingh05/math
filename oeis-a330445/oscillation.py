"""Compare the proposed secondary term to exact integer Stirling sums.
The normalized comparisons are numerical diagnostics, not proof inputs.
"""
from math import cos, exp, factorial, log, pi, sqrt
from decimal import Decimal, localcontext


def divisor_counts(limit):
    counts = [0]*(limit+1)
    for d in range(1,limit+1):
        for n in range(d,limit+1,d):
            counts[n] += 1
    return counts


def predicted(n, tau):
    R = log(2)
    x = n/(2*R)
    lam = (1-R)/(2*R)
    series = 0.0
    for j in range(1,25):
        odd = j // (j & -j)
        series += tau[odd]*j**(-0.25)*exp(-pi*pi*lam*j)*cos(4*pi*sqrt(j*x/2)+pi/4)
    return -(2**0.75/R)*series


def compare(points):
    tau = divisor_counts(max(points))
    b = [tau[j] - (2*tau[j//2] if j%2 == 0 else 0) for j in range(len(tau))]
    row = [0,1]
    print("n    scaled relative error   secondary term   difference")
    for n in range(1,max(points)+1):
        if n in points:
            value = sum(v*b[j] for j,v in enumerate(row))
            with localcontext() as ctx:
                ctx.prec = 45
                R = Decimal(2).ln()
                error = Decimal(value)*R**(n-1)/factorial(n-1) - 1
                scaled = float(error*(n/(2*R)).sqrt().sqrt())
            model = predicted(n,tau)
            print(f"{n:4d} {scaled:19.10f} {model:16.10f} {scaled-model:12.6f}")
        if n < max(points):
            old = row + [0]
            row = [0]+[j*old[j]+(j-1)*old[j-1] for j in range(1,n+2)]


if __name__ == "__main__":
    compare({64, 100, 150, 200, 300, 400, 500, 720, 730, 750, 770, 790, 1000})
