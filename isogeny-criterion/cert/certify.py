#!/usr/bin/env python3
"""
Rigorous verification (ball arithmetic, python-flint/Arb) of every numerical claim used in the
explicit isogeny criterion.  Notation as in main.tex (Sections 3 and 5):

  lam > 0, L = 2 lam, x = e^{L},  G(lam) = sinh(lam) - lam,
  kappa = 8(gamma + log 2pi) - 4,
  E(lam) = 4[-2 log(1-e^{-lam}) - e^{-lam}] + 2 T(lam)/G(lam),
  T(lam) = lam^2/2 + 2 lam + 2 - (1+lam)e^{-lam} - e^{-2 lam} - 4 Deb(lam),
  Deb(lam) = int_0^lam y/(e^y-1) dy = pi^2/6 + lam log(1-e^{-lam}) - Li_2(e^{-lam}),
  g_-(u) = m cosh(u/2) - 2 sinh(m/2),  m = min(u, L-u)   (0 <= u <= L),
  beta_j(p) = 1 + (2 + p^{-j/2})^2,
  tau_p(lam)   = (log p / (2G)) * sum_{j>=1, p^j < x} beta_j(p) p^{-j/2} g_-(j log p),
  sigma_p(lam) = (log p / G)    * sum_{j>=1, p^j < x}           p^{-j/2} g_-(j log p).

Checks:
  [C1] Lemma 3.2: closed form of the archimedean term against rigorous numerical integration of (2.8) (acb.integral);
  [C2] Lemma 5.2: sigma_p(lam) <= (4/3) log p for all primes p and all lam in [1.00, 3.00], and the analytic bound at lam = 3;
  [C3] Theorem 1.4 (inequality (6.1) against (6.2)): for every lam in [2.26, log(48 log 10)],
           kappa - 2 lam - e^{-lam} - E(lam)  >  max { sum_{p in S} tau_p(lam) : S set of primes, sum_{p in S} log p <= e^lam / 3 };
  [C4] the constants used in the proof of Theorem 1.5 (Section 7).
Exit status 0 iff everything is certified.
"""
import sys, math, time
from flint import arb, acb, ctx
ctx.prec = 128

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0:2] = b'\0\0'
    for i in range(2, int(n**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

KAPPA = 8*(arb.const_euler() + (2*arb.pi()).log()) - 4

def G(lam): return lam.sinh() - lam
def Deb(lam):
    t = (-lam).exp()
    return arb.pi()**2/6 + lam*(1-t).log() - t.polylog(2)
def Tfun(lam):
    return lam*lam/2 + 2*lam + 2 - (1+lam)*(-lam).exp() - (-2*lam).exp() - 4*Deb(lam)
def Efun(lam):
    t = (-lam).exp()
    return 4*(-2*(1-t).log() - t) + 2*Tfun(lam)/G(lam)
def gminus(u, L):
    m = u.min(L-u)
    if not (m > 0):            # m <= 0 possible: the term is then absent (g_- = 0); handled by caller
        m = m.max(arb(0))
    return m*(u/2).cosh() - 2*(m/2).sinh()
def gplus(u, lam):
    return 2*((lam-u/2).sinh() - (u/2).sinh() - (lam-u)*(u/2).cosh())

ok_all = True
def report(name, ok, info=""):
    global ok_all
    ok_all &= bool(ok)
    print(("CERTIFIED  " if ok else "FAILED     ") + name + ("   " + info if info else ""), flush=True)

# ---------------------------------------------------------------- [C1]
def check_C1():
    # J(g_+)/G = -kappa + E(lam), where
    # J(g_+) = 2[-2 log(2 pi) g_+(0) + W_{1/2} + W_{3/2}],  W_a = int_0^inf [g_+(0) e^{-y}/y - g_+(y) e^{-a y}/(1-e^{-y})] dy
    # Rewrite (Gauss) W_a = g_+(0) psi(a) + int_0^inf (g_+(0) - g_+(y)) e^{-a y}/(1-e^{-y}) dy; g_+ = 0 beyond lam.
    good = True
    for lamf in ["1.5", "2.75", "4", "6"]:
        lam = arb(lamf); Gv = G(lam); g0 = 2*Gv
        tot = arb(0)
        for a in [arb(1)/2, arb(3)/2]:
            def f(y, _, a=a):
                yr = y
                num = (g0 - 2*((lam-yr/2).sinh() - (yr/2).sinh() - (lam-yr)*(yr/2).cosh()))
                return num * (-a*yr).exp() / (1-(-yr).exp())
            # near 0 the integrand is 0/0; integrate on [eps, lam] and bound [0,eps] by eps * sup
            eps = arb(10)**(-12)
            I1 = acb.integral(f, eps, lam, rel_tol=arb(2)**(-80)).real
            # on [0,eps]: 0 <= g0 - g_+(y) <= C y with C = sup|g_+'| <= 2*(cosh(lam)+1+lam*sinh(lam)) ; e^{-ay}/(1-e^{-y}) <= 2/y
            C = 2*(lam.cosh() + 1 + lam*lam.sinh())
            I0 = arb(0).union(2*C*eps)
            # tail y > lam: g0 * int_lam^inf e^{-ay}/(1-e^{-y}) dy  = g0 * sum_{k>=0} e^{-(a+k)lam}/(a+k)
            tail = arb(0)
            for k in range(0, 400): tail += (-(a+k)*lam).exp()/(a+k)
            rem = (-(a+400)*lam).exp()/((a+400)*(1-(-lam).exp()))
            tail = tail + arb(0).union(rem)
            tot += g0*a.digamma() + I1 + I0 + g0*tail
        J = 2*(-2*(2*arb.pi()).log()*g0 + tot)
        lhs = J/Gv; rhs = -KAPPA + Efun(lam)
        d = lhs - rhs
        good &= bool(abs(d) < arb(10)**(-8))
        print("   lam=%s  J/G = %s   closed form = %s" % (lamf, lhs.str(15), rhs.str(15)))
    report("[C1] closed form of the archimedean term (numerical integration agrees to 1e-8)", good)

# ---------------------------------------------------------------- shared prime data
PMAX = 12500
PR = primes_upto(PMAX)
LOGP = {p: arb(p).log() for p in PR}

def tau_sigma_upper(p, lam_lo, lam_hi):
    """upper bounds for tau_p and sigma_p valid for all lam in [lam_lo, lam_hi]
       (g_- is nondecreasing in L, G is increasing in lam)."""
    L = 2*lam_hi; lp = LOGP[p]; Glo = G(lam_lo)
    st = arb(0); ss = arb(0); j = 1
    while True:
        u = j*lp
        if (u > L): break          # certainly p^j > x for every lam in the cell
        q = (-u/2).exp()           # p^{-j/2}
        gm = gminus(u, L)
        st += (1 + (2+q)**2) * q * gm
        ss += q * gm
        j += 1
    return lp*st/(2*Glo), lp*ss/Glo

# ---------------------------------------------------------------- [C2]
def check_C2():
    good = True; worst = 0.0
    step = arb(1)/1000
    k0 = 1000
    for k in range(k0, 3000):
        lo = arb(k)/1000; hi = lo + step
        xmax = math.exp(2*(k+1)/1000.0) + 1
        for p in PR:
            if p > xmax: break
            _, s = tau_sigma_upper(p, lo, hi)
            r = s/LOGP[p]
            if not (r < arb(4)/3): good = False
            worst = max(worst, float(r.upper()))
    report("[C2a] sigma_p(lam) <= (4/3) log p for all primes p, all lam in [1.000, 3.000]", good, "max of sigma_p/log p (upper bound) = %.4f" % worst)
    lam = arb(3)
    v = (lam*lam/arb(2).log() + lam)/(2*G(lam))
    report("[C2b] (lam^2/log 2 + lam)/(2G(lam)) < 4/3 at lam = 3 (decreasing for lam >= 3 by the text)", v < arb(4)/3, "value %s" % v.str(8))

# ---------------------------------------------------------------- [C3]
def check_C3(lam_start=2.260, Zmax_log10=48, step_milli=1):
    lam_end = math.log(Zmax_log10*math.log(10))
    k0 = int(round(lam_start*1000)); k1 = int(math.ceil(lam_end*1000))
    good = True; minmargin = 1e9; t0 = time.time(); rows = []
    for k in range(k0, k1, step_milli):
        lo = arb(k)/1000; hi = arb(k+step_milli)/1000
        ball = (lo+hi)/2 + arb(0, float(step_milli)/2000*1.0000001)
        Eup = Efun(ball).upper()
        lhs = KAPPA - 2*hi - (-lo).exp() - Eup
        Ybudget = hi.exp()/3
        xmax = math.exp(2*(k+step_milli)/1000.0) + 1
        taus = []
        for p in PR:
            if p > xmax: break
            t, _ = tau_sigma_upper(p, lo, hi)
            taus.append((p, t))
        # Lagrange multiplier from the floating-point fractional knapsack
        items = sorted(((float(t.mid())/math.log(p), p) for p, t in taus), reverse=True)
        rem = float(Ybudget.mid()); mu = 0.0
        for r, p in items:
            if math.log(p) <= rem: rem -= math.log(p)
            else: mu = r; break
        mu_a = arb(mu)
        rhs = mu_a*Ybudget
        for p, t in taus:
            d = t - mu_a*LOGP[p]
            if d < 0: continue
            rhs += d.max(arb(0))
        margin = lhs - rhs
        if not (margin > 0): good = False
        mf = float(margin.lower()); minmargin = min(minmargin, mf)
        if (k - k0) % 250 == 0: rows.append((k/1000.0, float(lhs.lower()), float(rhs.upper()), mf))
    for r in rows: print("   lam=%.3f  x=e^{2lam}=%9.1f  lower(LHS)=%.4f  upper(RHS)=%.4f  margin>=%.4f" % (r[0], math.exp(2*r[0]), r[1], r[2], r[3]))
    report("[C3] Theorem 1.4: inequality (6.1) vs (6.2) on lam in [%.3f, %.4f] (log D from %.3f to %d log 10), cell width %.3f" % (lam_start, k1/1000.0, math.exp(lam_start), Zmax_log10, step_milli/1000.0),
           good, "minimal certified margin %.4f, time %.0fs" % (minmargin, time.time()-t0))

# ---------------------------------------------------------------- [C4]
def check_C4():
    Y0 = 16*arb(10).log()                     # log(10^48)/3
    ell0 = Y0.log()
    lam0 = (3*Y0 + 4*ell0).log()
    report("[C4a] ell0 = log(16 log 10) > 3.6066 and lam0 = log(48 log 10 + 4 ell0) > 4.8", (ell0 > arb("3.6066")) and (lam0 > arb("4.8")), "ell0=%s lam0=%s" % (ell0.str(8), lam0.str(8)))
    report("[C4b] 4 ell/(3Y) <= 0.1306 at Y = 16 log 10", 4*ell0/(3*Y0) < arb("0.1306"))
    report("[C4c] log 3 + 0.1306 < 1.2293", arb(3).log() + arb("0.1306") < arb("1.2293"))
    lam = arb("4.8"); t = (-lam).exp()
    e1 = 4*(2*t/(1-t) - t)
    Dlow = arb.pi()**2/6 - (lam+1)*t/(1-t)
    e2 = (lam*lam + 4*lam + 4 - 8*Dlow)/G(lam)
    report("[C4d] E(lam) <= 0.85 for lam >= 4.8 (explicit majorant evaluated at 4.8)", e1 + e2 < arb("0.85"), "majorant = %s" % (e1+e2).str(8))
    # final tail inequality at ell = ell0 with the constants of the text:
    ell = arb("3.6066")
    lhs = 2*ell + KAPPA - 2*arb("1.2293") - arb("0.01") - arb("0.85")
    a = arb("1.2293"); c = arb("1.1714")
    rhs = arb(5)/6*(2*ell + (2*a + c) + a + (a*a + (2*a+c)*c)/(ell - c))
    report("[C4e] tail: 2 ell + kappa - 2(1.2293) - 0.86  >  (5/6)[(ell+1.2293)^2/(ell-1.1714) + ell + 1.2293] at ell = 3.6066", lhs > rhs, "lhs=%s rhs=%s" % (lhs.str(8), rhs.str(8)))
    # derivative in ell of lhs - rhs is 2 - (5/6)(2 - K/(ell-c)^2) >= 1/3 > 0, so the inequality persists for larger ell
    report("[C4f] kappa = 8(gamma+log 2pi)-4 in [15.3207, 15.3208]", (KAPPA > arb("15.3207")) and (KAPPA < arb("15.3208")), KAPPA.str(20))

if __name__ == "__main__":
    which = sys.argv[1:] or ["C1", "C2", "C3", "C4"]
    if "C4" in which: check_C4()
    if "C1" in which: check_C1()
    if "C2" in which: check_C2()
    if "C3" in which: check_C3()
    print("ALL CERTIFIED" if ok_all else "SOMETHING FAILED")
    sys.exit(0 if ok_all else 1)
