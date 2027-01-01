# Validation of the explicit formula: B(k, Delta) versus the sum of sinc^2(Delta*gamma) over zeros computed by PARI,
# with the tail beyond height T estimated from the zero density (1/2pi) log(N t^2/(4 pi^2)).
import sys, math
sys.path.insert(0, './src')
from cypari import pari
pari.allocatemem(2*10**9)
from crosscheck import bound
def zsum(k, Delta, T):
    E = pari.ellinit([0, 0, 0, 0, k]); N = int(pari.ellglobalred(E)[0])
    r = int(pari.ellanalyticrank(E)[0])
    zs = [float(z) for z in pari.lfunzeros(E, T)]
    f = lambda g: (math.sin(math.pi * Delta * g) / (math.pi * Delta * g)) ** 2
    s = r + sum(2 * f(g) for g in zs if g > 1e-9)
    # tail: sum_{gamma > T} 2 sinc^2 ~ int_T^inf (1/pi) log(N t^2 / 4 pi^2) * (1/2) / (pi Delta t)^2 dt  (mean value of sin^2 = 1/2)
    tail = (1 / (math.pi ** 3 * Delta ** 2)) * ((math.log(N / (4 * math.pi ** 2)) + 2 * math.log(T) + 2) / T) / 2
    return s, tail, r, len(zs)
for k, T in ((2, 60), (2, 400), (-11, 60), (-11, 400), (16, 400), (113, 200), (2089, 100)):
    for D in (0.5, 1.0):
        B, N = bound(k, D); s, tail, r, nz = zsum(k, D, T)
        print("k=%6d T=%4d Delta=%.1f  B=%.8f  zeros(<T)=%.8f  B-zeros=%.6f  predicted tail=%.6f  (r_an=%d, %d zeros)" % (k, T, D, B, s, B - s, tail, r, nz), flush=True)
