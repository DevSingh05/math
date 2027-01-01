# Computation 3 (exact arithmetic): cubic twists, p = 3.
# For each test curve and each prime l = 1 mod 3 of good reduction below a bound, the exact value
#   theta_chi = g(chibar) L(E,chi,1)/Omega_Q(E)  in Q(zeta_3)   (chi cubic of conductor l)
# is computed from modular symbols, nu = v_3(Norm theta) = v_{1-zeta_3}(theta), and compared with
#   delta = dim_{F_3} E(F_l)[3],  r = rank E(Q),  c = dim Sha(E/Q)[3]  (analytic, = algebraic by strong BSD over Q).
# Assertions tested (consequences of BSD over the cubic field; Propositions 7 and 8 of the paper):
#   (a) theta = 0 or nu >= r + c;   (b) nu = r (mod 2);   (c) if r = c = 0: nu >= delta, and nu = 0 iff delta = 0.
from mslib import *
import sys, itertools
pari.default("realprecision", 38)
def v3(n):
    n = abs(int(n)); k = 0
    while n % 3 == 0: n //= 3; k += 1
    return k
def nu_of(nm):
    if nm == 0: return None
    return v3(nm.numerator()) - v3(nm.denominator())
def cubic_residue(a, l): return pow(a % l, (l-1)//3, l) == 1
def run(name, ainv, r, c, pbound, pairs=0, expect=()):
    ncomp = setup(ainv)
    N = int(gp('ellglobalred(E)[1]')); tam = int(gp('ellglobalred(E)[3]')); tors = int(gp('elltors(E)[1]'))
    assert len(gp('ellisomat(E,3)[1]')) == 1          # E[3] irreducible
    # the 3-division polynomial has Galois group S_4, hence the mod 3 representation is surjective
    assert int(gp('polgalois(elldivpol(E,3))[1]')) == 24
    assert tam % 3 != 0 and tors % 3 != 0
    if r == 0:
        ratio = gp('bestappr(lfun(E,1)/(E.omega[1]*%d), 10^6)' % ncomp)
        sha = ratio * tors**2 / tam
        assert gp('mseval(M,x,[oo,0])') == ratio * ncomp
        assert v3(sha.numerator()) == c and sha.denominator() == 1
        print("==== %s %s: N=%d, Tam=%d, tors=%d, L(E,1)/Omega=%s, analytic Sha=%s, r=%d, c=%d" % (name, ainv, N, tam, tors, ratio, sha, r, c))
    else:
        assert int(gp('ellanalyticrank(E)[1]')) == r
        # rank one: L'(E,1) / (Omega * regulator * Tam / tors^2) = analytic order of Sha, here 1
        assert r == 1 and c == 0
        # with P = (0,0): L'(E,1) = Omega * h(P) * Tam / tors^2, so the order of Sha is the square of the
        # index of P in E(Q); P is not in 3E(Q) (checked modulo a prime), so that order is prime to 3
        assert tors == 1 and int(gp('ellisoncurve(E,[0,0])')) == 1
        ratio = gp('lfun(E,1,1) / (ellbsd(E) * ellheight(E, [0,0]))')
        assert abs(float(ratio) - 1) < 1e-20, ratio
        witness = None
        for l in range(5, 200):
            if int(gp('isprime(%d)' % l)) and N % l != 0:
                grp = gp('ellgroup(E,%d)' % l)
                if len(grp) == 1 and int(grp[0]) % 3 == 0:
                    if int(gp('ellmul(ellinit(E,%d), [Mod(0,%d),Mod(0,%d)], %d) != [0]' % (l, l, l, int(grp[0])//3))):
                        witness = l; break
        assert witness is not None
        print("==== %s %s: N=%d, Tam=%d, tors=%d, r=%d, c=%d; L'(E,1)/(Omega*h(P)*Tam/tors^2) = %s for P=(0,0); P is not in 3E(F_%d)" % (name, ainv, N, tam, tors, r, c, ratio, witness))
    bad = [int(p) for p in gp('factor(%d)[,1]~' % N)]
    primes = [l for l in range(7, pbound) if l % 3 == 1 and int(gp('isprime(%d)' % l)) and N % l != 0]
    stats = {}; data = {}
    for l in primes:
        grp = gp('ellgroup(E,%d)' % l)
        delta = sum(1 for dd in grp if int(dd) % 3 == 0)
        f, cs = classsums([l],[3],[1],3)
        th = theta_poly(cs,3,ncomp)
        nm = pari.norm(th); nu = nu_of(nm)
        split = all(cubic_residue(s, l) for s in set(bad + [3]))
        data[l] = (delta, nu, split, th)
        stats.setdefault((delta, nu), []).append(l)
        if nu is not None:
            assert nu >= r + c, (l, nu)
            assert (nu - r) % 2 == 0, (l, nu)
            if r == 0 and c == 0:
                assert nu >= delta and ((nu == 0) == (delta == 0)), (l, delta, nu)
    print("   primes l=1 mod 3, l<%d: %d" % (pbound, len(primes)))
    for k in sorted(stats, key=lambda t:(t[0], 99 if t[1] is None else t[1])):
        print("   delta=%d nu=%-4s: %4d primes  %s" % (k[0], 'zero' if k[1] is None else k[1], len(stats[k]), stats[k][:10]))
    full = [l for l in primes if data[l][0] == 2]
    print("   primes with E[3] rational mod l (delta=2); theta is written in terms of zz = zeta_3:")
    for l in full:
        print("      l=%6d  theta=%-28s nu=%-5s %s" % (l, pari.lift(data[l][3]), 'zero' if data[l][1] is None else data[l][1], 'bad primes and 3 split' if data[l][2] else ''))
    for l in expect:
        assert data[l][0] == 2 and data[l][1] == 2 and data[l][2], (l, data[l])
    if expect: print("   one-ramified-prime examples verified (delta=2, nu=2, bad primes and 3 split):", list(expect))
    if pairs:
        ps = {}
        for l1, l2 in itertools.combinations(full[:pairs], 2):
            for u in (1,2):
                f, cs = classsums([l1,l2],[3,3],[1,u],3)
                nu = nu_of(pari.norm(theta_poly(cs,3,ncomp)))
                if nu is not None:
                    assert nu >= 4 and nu % 2 == 0
                ps.setdefault(nu, []).append((l1,l2,u))
        for k in sorted(ps, key=lambda t: 99 if t is None else t):
            print("   conductor l1*l2, both delta=2: nu=%s : %d characters %s" % (k, len(ps[k]), ps[k][:6]))
    sys.stdout.flush()
run("11a1", [0,-1,1,-10,-20], 0, 0, 12000, pairs=4, expect=(523, 4483, 8011))
run("17a1", [1,-1,1,-1,-14], 0, 0, 4000, expect=(2287,))
run("37a1", [0,0,1,-1,0], 1, 0, 4000)
run("681b1", [1,1,0,-1154,-15345], 0, 2, 2500)
print("ALL ASSERTIONS PASSED")
