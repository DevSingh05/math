# Numerical test of inequality (5.3) of main.tex (Remark 5.4):
#   S(lam) := sum_{p^j < x} log p p^{-j/2} [2 c12 g_a + (c11+c22) g_b](j log p)
#          <=  G*(log Q - kappa_inf + E(lam) - 2G)        (x = e^{2 lam})
# which must hold (under RH for the three Rankin-Selberg L-functions) for ANY two non-isogenous
# semistable curves, whether or not their a_p agree.  Uses exact local data for multiplicative primes.
import math, sys
from ef_functions import *
def ap_list(ainv, bound):
    a1,a2,a3,a4,a6 = ainv
    b2 = a1*a1+4*a2; b4 = 2*a4+a1*a3; b6 = a3*a3+4*a6
    out = {}
    for p in primes(bound):
        if p==2:
            cnt=1
            for x in range(2):
                for y in range(2):
                    if (y*y+a1*x*y+a3*y - (x**3+a2*x*x+a4*x+a6))%2==0: cnt+=1
            out[p]=p+1-cnt; continue
        qr = bytearray(p)
        for y in range(1,(p+1)//2): qr[y*y%p]=1
        s=0
        for x in range(p):
            v = (4*x*x*x + b2*x*x + 2*b4*x + b6)%p
            if v: s += 1 if qr[v] else -1
        out[p] = -s
    return out
CURVES = {'11a':([0,-1,1,-10,-20],11),'14a':([1,0,1,4,-6],14),'15a':([1,1,1,-10,-10],15),
          '26a':([1,0,1,-5,-8],26),'26b':([1,-1,1,-3,3],26),'37a':([0,0,1,-1,0],37),'37b':([0,1,1,-23,-50],37)}
BOUND = 25000
AP = {k:ap_list(v[0],BOUND) for k,v in CURVES.items()}
def test(n1,n2,lams):
    N1=CURVES[n1][1]; N2=CURVES[n2][1]
    logQ = 0.0
    for p in primes(100):
        if (N1*N2)%p==0:
            # both squarefree: a12 = 2 whenever p | N1 N2 ; a11 = 2 if p|N1 ; a22 = 2 if p|N2
            logQ += (2 + (1 if N1%p==0 else 0) + (1 if N2%p==0 else 0))*math.log(p)
    res=[]
    for lam in lams:
        lam=mpf(lam); L=2*lam; x=float(exp(L)); G=sinh(lam)-lam
        S=mpf(0)
        for p in primes(int(x)):
            lp=math.log(p); j=1
            b1 = N1%p==0; b2 = N2%p==0
            a=AP[n1][p]; ap_=AP[n2][p]
            th1 = None if b1 else math.acos(max(-1,min(1,a/(2*math.sqrt(p)))))
            th2 = None if b2 else math.acos(max(-1,min(1,ap_/(2*math.sqrt(p)))))
            while j*lp < L:
                u=mpf(j*lp)
                t1 = None if b1 else 2*math.cos(j*th1)
                t2 = None if b2 else 2*math.cos(j*th2)
                pj = p**(-j)
                if not b1 and not b2: c12=t1*t2; c11=t1*t1; c22=t2*t2
                elif b1 and not b2: c12=(a**j)*pj**0.5*t2; c11=1+pj; c22=t2*t2
                elif b2 and not b1: c12=(ap_**j)*pj**0.5*t1; c22=1+pj; c11=t1*t1
                else: c12=((a*ap_)**j)*(1+pj); c11=1+pj; c22=1+pj
                gp=gplus(u,lam); gm=gminus(u,L)
                ga=(gp+gm)/2; gb=(gp-gm)/2
                S += lp*p**(-j/2.0)*(2*c12*ga+(c11+c22)*gb)
                j+=1
        RHS = G*(logQ - kinf + Efun(lam) - 2*G)
        res.append((float(lam),x,float(S),float(RHS),float((RHS-S)/G)))
    return res
for pair in [('11a','14a'),('11a','15a'),('14a','15a'),('26a','26b'),('37a','37b'),('11a','37a'),('14a','26b')]:
    print(pair)
    for r in test(pair[0],pair[1],[1.0,1.5,2.0,2.5,3.0,3.5,4.0,4.5,5.0]):
        print("   lam=%.1f x=%8.1f  S=%12.4f  RHS=%12.4f  (RHS-S)/G=%9.4f %s"%(r+("OK" if r[3]>=r[2] else "VIOLATION",)))
