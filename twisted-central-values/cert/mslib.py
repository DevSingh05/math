# Exact normalized twisted central values theta_chi = g(chibar) L(E,chi,1) / Omega_Q(E)
# for EVEN Dirichlet characters, via modular symbols (PARI msfromell, sign +1).
# chi is given on (Z/f)^* , f squarefree product of primes l_i, by chi(a) = zeta_d^{ sum_i u_i * (d/d_i) * log_{g_i}(a mod l_i) }
# Output: integer vector c[0..d-1] with  theta_chi = (1/ncomp) * sum_k c_k * zeta_d^{-k},
# where ncomp = Omega_Q(E)/Omega^+ (2 if E(R) has two components, else 1),
# and c_k = sum over a with chi-exponent k of Lam(a/f)/Omega^+  (rational numbers from the + modular symbol).
import cypari2
pari = cypari2.Pari()
pari.allocatemem(3*10**9)
def gp(s):
    return pari(" ".join(l.strip() for l in s.strip().splitlines()))
def setup(ainv):
    gp('E = ellinit(%s); E = ellminimalmodel(E);' % str(ainv))
    gp('MX = msfromell(E,1); M = MX[1]; x = MX[2];')
    gp('''classsums(f, ls, gs, ws, d) = { my(c = vector(d), n = #ls, e);
      for(a=1, f-1, if(gcd(a,f)==1,
         e = 0; for(i=1,n, e += ws[i]*znlog(Mod(a,ls[i]), Mod(gs[i],ls[i])));
         c[(e % d)+1] += mseval(M,x,[oo,a/f]))); c }''')
    ncomp = 2 if int(gp('E.disc > 0')) else 1
    return ncomp
def classsums(primes, orders, us, d):
    f = 1
    for l in primes: f *= l
    gs = [int(gp('lift(znprimroot(%d))' % l)) for l in primes]
    ws = [u*(d//di) for u,di in zip(us,orders)]
    for l,di in zip(primes,orders): assert (l-1) % di == 0
    c = gp('classsums(%d,%s,%s,%s,%d)' % (f,str(primes),str(gs),str(ws),d))
    return f, [pari(ci) for ci in c]
def theta_poly(c, d, ncomp):
    # theta as element of Q[x]/Phi_d(x) with zz = zeta_d : sum c_k zz^{-k} / ncomp
    return gp('Mod(sum(k=0,%d-1, %s[k+1]*zz^((%d-k) %% %d)), polcyclo(%d,zz))/%d' % (d, str(c), d, d, d, ncomp))
