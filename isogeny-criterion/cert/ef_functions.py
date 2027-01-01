import math
from mpmath import mp, mpf, sinh, cosh, log, exp, polylog, pi, euler, quad
mp.dps = 30
kinf = 8*(euler+log(2*pi))-4
def D(lam):  # int_0^lam y/(e^y-1) dy
    t = exp(-lam)
    return pi**2/6 + lam*log(1-t) - polylog(2,t)
def Efun(lam):
    G = sinh(lam)-lam
    third = lam**2/2+2*lam+2-(1+lam)*exp(-lam)-exp(-2*lam)-4*D(lam)
    return 4*(-2*log(1-exp(-lam))-exp(-lam)) + 2*third/G
def Phi(lam):
    return 2*(sinh(lam)-lam)+kinf-Efun(lam)
def gminus(u,L):
    m = min(u,L-u)
    if m<=0: return mpf(0)
    return m*cosh(u/2)-2*sinh(m/2)
def gplus(u,lam):
    if u>=lam: return mpf(0)
    return 2*(sinh(lam-u/2)-sinh(u/2)-(lam-u)*cosh(u/2))
def primes(n):
    s = bytearray([1])*(n+1); s[0:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
def tau(p,lam,beta=None):
    L = 2*lam; G = sinh(lam)-lam; lp = math.log(p); tot = mpf(0); j=1
    while j*lp < L:
        b = 1+(2+p**(-j/2))**2 if beta is None else beta
        tot += b*p**(-j/2.0)*gminus(mpf(j*lp),L)
        j+=1
    return lp*tot/(2*G)
def sigma(p,lam):
    return tau(p,lam,beta=2.0)
if __name__=="__main__":
    print("kinf",kinf)
    lam = mpf(3)
    G = sinh(lam)-lam
    c0 = -(mp.digamma(mpf(1)/2)+mp.digamma(mpf(3)/2)-2*log(2*pi))
    f = lambda y: (2*G-gplus(y,lam))*exp(-y/2)*mp.coth(y/2)
    Jdirect = -4*c0*G + 2*(quad(f,[0,lam/2,lam])+ quad(lambda y: 2*G*exp(-y/2)*mp.coth(y/2),[lam,mp.inf]))
    print("J/G direct", Jdirect/G, " formula", -kinf+Efun(lam))
    for lam in [1,1.5,2,2.5,3,3.5,4,5,6]:
        lam=mpf(lam)
        print(float(lam), "x=%.1f"%float(exp(2*lam)), "2G=%.4f"%float(2*(sinh(lam)-lam)), "E=%.5f"%float(Efun(lam)), "Phi=%.4f"%float(Phi(lam)), "sig2/log2=%.4f"%float(sigma(2,lam)/math.log(2)), "tau2=%.4f tau3=%.4f tau5=%.4f tau101=%.4f"%tuple(float(tau(p,lam)) for p in (2,3,5,101)))
