import sys, itertools
from fractions import Fraction
from math import factorial, comb
def direct(N):
    # literal definition: all (2N)! fillings; table[r][c] = p[2c+r]
    tot=0
    for p in itertools.permutations(range(1,2*N+1)):
        d=0
        for c in range(N-1):
            a,b,x,y=p[2*c],p[2*c+1],p[2*c+2],p[2*c+3]
            d+=(a>x)+(a>y)+(b>x)+(b>y)
        tot+= -1 if d&1 else 1
    return tot
def pairs(N):
    # ordered sequence of unordered column pairs; multiply by 2^N
    tot=0
    def rec(rem, prev, sign, k):
        nonlocal tot
        if not rem:
            tot+=sign; return
        rl=sorted(rem)
        for i in range(len(rl)):
            for j in range(i+1,len(rl)):
                x,y=rl[i],rl[j]
                s=sign
                if prev:
                    a,b=prev
                    if ((a>x)+(a>y)+(b>x)+(b>y))&1: s=-s
                rec(rem-{x,y},(x,y),s,k+1)
    rec(frozenset(range(1,2*N+1)),None,1,0)
    return tot*2**N
def rec_claim(M):
    D=[1]
    for N in range(1,M+1):
        D.append(2**N+sum(comb(2*N,2*j)*(j-1)*2**j*D[N-j] for j in range(2,N+1)))
    return D
def egf(M):
    # 1/(1 - (x/sqrt2) tanh(sqrt2 x)) via independent series: tanh from sinh/cosh division, in t=x^2
    # (x/√2)tanh(√2x) = x sinh(√2x)/√2 / cosh(√2x); numerator coeff of x^{2k+2}: 2^k/(2k+1)!; cosh: 2^k/(2k)!
    num=[Fraction(0)]+[Fraction(2**k,factorial(2*k+1)) for k in range(M)]
    den=[Fraction(2**k,factorial(2*k)) for k in range(M+1)]
    def div(a,b):
        q=[]
        a=a[:]
        for n in range(M+1):
            c=a[n]/b[0]; q.append(c)
            for m in range(M+1-n): a[n+m]-=c*b[m]
        return q
    T=div(num,den)
    one=[Fraction(1)]+[Fraction(0)]*M
    G=div(one,[one[i]-T[i] for i in range(M+1)])
    return [G[n]*factorial(2*n) for n in range(M+1)]
R=rec_claim(9); print("recurrence",R); print("egf",[str(x) for x in egf(9)])
for N in range(1,6): print("direct",N,direct(N),R[N]); sys.stdout.flush()
for N in range(1,7): print("pairs",N,pairs(N),R[N]); sys.stdout.flush()
