# Computation 1 (exact): the two explicit quartic fields of the preprint "Minimal ramification for prescribed
# Tate-Shafarevich groups" (curve y^2 = x^3 + 3x^2 - 18x - 27, conductors 19993 and 110249 = 41*2689).
# Exact normalized central values theta_psi = g(psibar) L(E,psi,1)/Omega_Q(E) from modular symbols,
# compared with the valuations predicted from the Tate-Shafarevich groups stated in that paper.
from mslib import *
pari.default("realprecision", 38)
ncomp = setup([0,3,0,-18,-27])
assert ncomp == 2
N = int(gp('ellglobalred(E)[1]')); tam = int(gp('ellglobalred(E)[3]')); tors = int(gp('elltors(E)[1]'))
print("E: y^2=x^3+3x^2-18x-27; minimal model", gp('E[1..5]'), "conductor", N, "Tamagawa product", tam, "torsion", tors)
assert (N, tam, tors) == (1764, 1, 1)
# normalization check: x([oo,0]) = L(E,1)/Omega^+ and L(E,1)/Omega_Q(E) = 1
x0 = gp('mseval(M,x,[oo,0])'); num = gp('lfun(E,1)/E.omega[1]')
print("modular symbol {oo->0} =", x0, "; numerical L(E,1)/Omega^+ =", num)
assert x0 == 2 and abs(float(num) - 2) < 1e-25
def v2(n):
    n = abs(int(n)); k = 0
    while n % 2 == 0: n //= 2; k += 1
    return k
def theta(primes, orders, us, d):
    f, c = classsums(primes, orders, us, d)
    th = theta_poly(c, d, ncomp)
    return f, th, pari.norm(th)
# numerical calibration of the exact formula at small conductor (quartic character mod 17, cubic mod 13)
for (f,d) in [(17,4),(13,3)]:
    g = int(gp('lift(znprimroot(%d))' % f))
    _, th, nm = theta([f],[d],[1],d)
    gp('G = znstar(%d,1);' % f)
    vals = gp('''my(v=[]); for(m=1,%d, if(gcd(m,%d)==1 && charorder(G,znconreylog(G,m))==%d,
         my(z = exp(2*Pi*I/%d)); my(chig = chareval(G,m,%d,[z,%d]));
         my(gs = sum(a=1,%d, conj(chareval(G,m,a,[z,%d])) * exp(2*Pi*I*a/%d)));
         v = concat(v, [[chig, gs*lfun(lfuntwist(lfuncreate(E), Mod(m,%d)),1)/(2*E.omega[1])]]))); v''' % (f-1,f,d,d,g,d,f-1,d,f,f))
    for chig, num in vals:
        exact = gp('subst(lift(%s), zz, %s)' % (str(th), str(chig)))
        assert abs(complex(exact) - complex(num)) < 1e-20, (exact, num)
    print("calibration f=%d order %d: exact theta = %s agrees with numerical g(chibar)L(E,chi,1)/Omega_Q to 1e-20" % (f,d,th))
results = {}
for label, args in [("19993 quadratic", ([19993],[2],[1],2)), ("19993 quartic", ([19993],[4],[1],4)),
                    ("2689 quadratic (bottom layer of 110249 field)", ([2689],[2],[1],2)),
                    ("110249 quartic chi_41(quadratic)*chi_2689(quartic)", ([41,2689],[2,4],[1,1],4))]:
    f, th, nm = theta(*args)
    results[label] = (th, nm)
    print("%-55s theta = %-22s norm = %-8s = %s   v_2(norm) = %d" % (label, th, nm, pari.factor(nm), v2(nm)))
# predictions: Sha(E/L_4)[2^oo] = (Z/4)^2, Sha(E/L_2)[2^oo]=(Z/2)^2 at 19993  ->  valuations (2,2)
#              Sha(E/L_4)[2^oo] = (Z/4)^2+(Z/2)^2, Sha(E/L_2)[2^oo]=(Z/2)^2 at 110249 -> valuations (2,4)
assert v2(results["19993 quadratic"][1]) == 2 and v2(results["19993 quartic"][1]) == 2
assert v2(results["2689 quadratic (bottom layer of 110249 field)"][1]) == 2
assert v2(results["110249 quartic chi_41(quadratic)*chi_2689(quartic)"][1]) == 4
# splitting of Sigma = {2,3,7} in the two quartic fields
for s in (2,3,7):
    assert pow(s, (19993-1)//4, 19993) == 1
    # character chi_41^(2)*chi_2689^(4) is trivial at s  <=>  legendre(s,41) * quartic symbol(s,2689) = 1
    q4 = pow(s, (2689-1)//4, 2689); l2 = pow(s, 20, 41)
    assert (q4, l2) in [(1,1), (2688,40)], (s,q4,l2)
print("splitting of 2,3,7 in both quartic fields: OK")
# independent numerical check of the quadratic layers through the quadratic twists
for l in (19993, 2689):
    val = gp('my(Et = ellinit(elltwist(E,%d))); sqrt(%d)*lfun(Et,1)/(2*E.omega[1])' % (l,l))
    print("sqrt(l) L(E^(l),1)/Omega_Q(E) for l=%d : %s" % (l, val))
    assert abs(float(val) - 4) < 1e-20
print("ALL ASSERTIONS PASSED")
