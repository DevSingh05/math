# Computation 2 (exact L-values and 2-descent in PARI): the degree-2 layer for
# E: y^2 = x^3 + 3x^2 - 18x - 27  (Sel_2(E/Q)=0, Q(E[2]) cyclic cubic of conductor 7, Sigma={oo,2,3,7}).
# For every prime l = 1 mod 168 below the bound (these are exactly the primes for which Q(sqrt l) splits
# at Sigma and E[2] is rational mod l), compare
#     v_2(theta_l),  theta_l = sqrt(l) L(E^(l),1)/Omega_Q(E)   (exact, modular symbols)
# with the 2-Selmer rank of the quadratic twist E^(l) (PARI ellrank: R+s).
# Prediction (criterion of the minimal-ramification paper for q=2 + BSD over Q(sqrt l)):
#     theta_l = 0 or v_2(theta_l) >= 2, with equality  <=>  Sel_2(E^(l)/Q) = 0.
from mslib import *
import sys
ncomp = setup([0,3,0,-18,-27]); assert ncomp == 2
def v2(n):
    n = abs(int(n)); k = 0
    while n % 2 == 0: n //= 2; k += 1
    return k
bound = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
rows = []; tally = {}
for l in range(169, bound, 168):
    if not int(gp('isprime(%d)' % l)): continue
    f, cs = classsums([l],[2],[1],2)
    th = (cs[0] - cs[1]) / ncomp                 # theta = (c_0 - c_1)/2, a rational number
    assert th.denominator() == 1
    th = int(th)
    rk = gp('ellrank(ellinit(elltwist(E,%d)))' % l)
    selrank = int(rk[1]) + int(rk[2])
    nu = None if th == 0 else v2(th)
    rows.append((l, th, nu, selrank))
    tally[(nu, selrank)] = tally.get((nu, selrank), 0) + 1
    if th != 0:
        assert nu >= 2 and nu % 2 == 0, (l, th)
        assert (nu == 2) == (selrank == 0), (l, th, selrank)
    else:
        assert selrank >= 1
for r in rows: print("l=%6d  theta=%8d  v_2=%-4s  2-Selmer rank of twist=%d" % r)
print("tally (v_2(theta), Selmer rank of twist) -> count:", sorted(tally.items(), key=lambda t: str(t)))
print("primes tested:", len(rows), " ALL ASSERTIONS PASSED")
