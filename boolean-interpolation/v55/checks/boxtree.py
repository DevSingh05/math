"""Exact checks on a finite martingale of rates and all three-bit subsets.

One available binary list per stage. At each internal node use the mean of
two children for the previous rank before minimizing over all parent sets.
These are checks of recursion inequalities, separate from the analytic tails.
"""
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions.")

U = 1 << 20
D = 16
trials = Counter()
def sub(a):
    s = a
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & a

def up(mask, steps=1):
    ans = 0
    for i in range(mask.bit_length()):
        if mask >> i & 1:
            ans |= ((1 << (1 << steps)) - 1) << (i << steps)
    return ans

def event(n, requires):
    return sum(1 << x for x in range(1 << n) if x & requires == requires)

def challenge(p, rates):
    levels = len(p)
    full = [(1 << (1 << j)) - 1 for j in range(levels+1)]
    mass = [[0,U]]
    leaves = [U]
    for prob in p:
        leaves = [z*q//D for z in leaves for q in (D-prob, prob)]
        r = [0]
        for z in leaves:
            r += [a+z for a in r]
        mass.append(r)
    assert all(m[-1]==U and m[1]>0 for m in mass)
    rate = [None, list(rates)]
    ranks = [None, [[min(v,m) for m in mass[1]] for v in rates]]
    opt = [None, None]
    for j in range(2,levels+1):
        rate.append([])
        ranks.append([])
        opt.append([])
        for k in range(len(rate[-2])//2):
            B = [a+b for a,b in zip(*ranks[-2][2*k:2*k+2])]
            assert all(b%2==0 for b in B)
            B = [b//2 for b in B]
            rt = []
            os = []
            for S in range(full[j]+1):
                values = [b+mass[j][S&~up(T)] for T,b in enumerate(B)]
                rt.append(min(values))
                os.append([T for T,b in enumerate(values) if b==rt[-1]])
            assert rt[-1]==B[-1]
            opt[-1].append(os)
            ranks[-1].append(rt)
            rate[-1].append(rt[-1])
    def chain(n):
        if n==0:
            yield [1],D
            return
        for A,c in chain(n-1):
            allowed = up(A[-1])
            for B in sub(allowed):
                counts = [(B>>(2*x))&3 for x in range(1 << (n-1)) if A[-1]>>x & 1]
                b = min((0,D-p[n-1],p[n-1],D)[x] for x in counts)
                if b:
                    yield A+[B],min(b,c)
    for n in range(1,levels+1):
        m=mass[n]
        for idx,R in enumerate(ranks[n]):
            v=rate[n][idx]
            Q=U-v
            for S in range(full[n]+1):
                for T in sub(S):
                    assert 0<=R[S]-R[T]<=m[S^T]
                    trials['unit']+=1
            for A,c in chain(n):
                good = Q*D**n < U*c**n
                for S in range(full[n]+1):
                    diff = R[S]-R[S&~A[-1]]
                    assert U*c**n*diff >= (U*c**n-Q*D**n)*m[S&A[-1]]
                    trials['deletion']+=1
                    if good and n>1 and not S&A[-1]:
                        for T in opt[n][idx][S]:
                            assert not T&A[-2]
                            trials['all_minimizers']+=1
                if good:
                    for t in range(1,n+1):
                        eta = 0
                        for i in range(t,n+1):
                            cnt=1<<(n-i)
                            eta+=sum(4//cnt for z in rate[i][idx*cnt:idx*cnt+cnt] if (U-z)*D**i>=U*c**i)
                        for pre in sub(up(A[t-1])):
                            C=up(pre,n-t)
                            for S in sub(full[n]^A[-1]):
                                assert 4*(R[S]-R[S&~C])>=4*m[S&C]-eta*m[C]
                                trials['sum_of_bad_events']+=1
                                if 0<eta<4: trials['sum_of_bad_events_positive_eta']+=1
                                deficit=m[S&C]-(R[S]-R[S&~C])
                                assert U*c**n*deficit<=Q*D**n*m[C]
                                trials['single_deficit']+=1
                                if deficit>0: trials['positive_deficit']+=1
            for req in range(1<<n):
                B=event(n,req)
                # Use the exact product mass in the rank estimate.
                for T in sub(B):
                    assert m[B]*R[T]>=m[T]*R[B]
                    trials['product_ratio']+=1
                    assert m[B]*(R[B]-R[T])<=v*m[B^T]
                    trials['product_sharper']+=1
                for t in range(n):
                    C=up(event(t,req>>(n-t)),n-t)
                    beta=max([0]+[D-p[i-1] for i in range(t+1,n+1) if (req>>(n-i))&1])
                    theta=0
                    for i in range(t+1,n+1):
                        cnt=1<<(n-i)
                        for z in range(idx*cnt,idx*cnt+cnt):
                            if i==1:
                                delta=U-rate[i][z]
                            else:
                                G=event(i-1,req>>(n-i+1))
                                mg=mass[i-1][G]
                                delta=(U//4)*sum(2*r<=mg for r in rate[i-1][2*z:2*z+2])
                            if delta*D <= U*beta:
                                theta+=4//cnt
                    for X in sub(C^B):
                        S=X|B
                        assert 4*(R[C]-R[S])<=theta*m[C^S]
                        trials['filling_sharper']+=1
                        if 0<theta<4 and C!=S: trials['filling_positive_theta']+=1

for p,r in product([(8,8,8),(1,15,12),(15,2,13),(15,15,15),(14,13,15),(2,3,4),(5,7,2)],
                   [(U,U,U,U),(U,U,U,U-64),(U,U,U,U//2),(U,U,3*U//4,3*U//4),
                    (0,0,0,0),(0,0,0,U//8),(0,U//2,0,U),(0,0,U,U),(U//8,3*U//8,5*U//8,7*U//8)]):
    challenge(p,r)
    trials['profiles']+=1
print(trials)
