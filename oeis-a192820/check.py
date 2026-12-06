# A192820 (Noe's conjecture pi(a(n)) <= 7n): finite verification part.
# Method A: mu(x) = min_{y>=x} h(y), h(y)=pi(y)-pi(floor(y/2)); ramCount(x)=mu(x)-mu(x//2).
import numpy as np, math
Y=10**7; X=400000
s=np.ones(Y+1,dtype=bool); s[:2]=False
for i in range(2,int(Y**.5)+1):
    if s[i]: s[i*i::i]=False
pi=np.cumsum(s).astype(np.int64)
idx=np.arange(Y+1)
h=pi-pi[idx//2]
mu=np.minimum.accumulate(h[::-1])[::-1]      # suffix min over y in [x, Y]
# beyond Y: h(y) >= g(y) >= g(Y) (Dusart bounds, g increasing) -- must exceed every h value used
g=lambda y: y/(math.log(y)-1)-(y/2)/(math.log(y/2)-1.1)
print('g(Y)=',g(Y),' max h on [0,X]=',h[:X+1].max(), ' min h on [X,Y]=',h[X:].min())
assert g(Y)>h[:X+1].max()
ram=mu[:X+1]-mu[idx[:X+1]//2]
need=pi[:X+1]//7
bad=np.nonzero(ram<need)[0]
print('Method A: x<=%d with ramCount(x) < floor(pi(x)/7):'%X, bad[:20], len(bad))
slack=ram*7-pi[:X+1]
print('min of 7*ramCount(x)-pi(x) for x>=149:',slack[149:].min(),'at',149+slack[149:].argmin())
for lo in (10**3,10**4,10**5,170000,300000):
    print(' x>=%d: min ramCount/pi = %.4f'%(lo,(ram[lo:]/pi[lo:X+1]).min()))
# Method B (independent, straight from definitions, pure python lists)
import bisect
primes=[int(p) for p in np.nonzero(s)[0]]
def pic(x): return bisect.bisect_right(primes,x)
YB=3*10**6
hB=[pic(y)-pic(y//2) for y in range(YB+1)]
# R_k = least m with h(y)>=k for all y>=m  => R_k = 1 + max{y: h(y)<k}; valid while that max is far below YB
last_below={}
for y in range(YB+1):
    last_below[hB[y]]=y          # last y with h(y)==v
K=20000
R=[]; mx=-1
vals=sorted(last_below)
# max{y: h(y)<k} = max over v<k of last_below[v]
j=0; cur=-1
for k in range(1,K+1):
    while j<len(vals) and vals[j]<k:
        cur=max(cur,last_below[vals[j]]); j+=1
    R.append(cur+1)
assert R[:10]==[2,11,17,29,41,47,59,67,71,97], R[:10]
assert R[-1]<YB//4 and g(YB)>K
def rc(x): return bisect.bisect_right(R,x)-bisect.bisect_right(R,x//2)
XB=R[-1]-1   # ramCount exact for x < R_K (all Ramanujan primes <= x known)
rcs=[rc(x) for x in range(XB+1)]
# a(n) = 1 + max{x : rc(x) < n}
lastb={}
for x,v in enumerate(rcs): lastb[v]=x
a=[]; cur=-1; vs=sorted(lastb); j=0
for n in range(1,3000):
    while j<len(vs) and vs[j]<n:
        cur=max(cur,lastb[vs[j]]); j+=1
    a.append(cur+1)
print('R_K=',R[-1],'a(1..12)=',a[:12])
assert a[:12]==[11,41,59,97,149,151,227,229,233,239,263,307]
worst=max((pic(a[n-1])/n,n) for n in range(1,len(a)+1) if a[n-1]<XB//2)
print('Method B: max pi(a(n))/n over n<=%d : %s'%(len(a),worst))
print('Method B agreement with A on x<=%d:'%min(XB,X), all(rcs[x]==ram[x] for x in range(min(XB,X)+1)))
# Dusart sanity check on [.., Y]
xs=np.arange(60184,Y+1); lx=np.log(xs)
print('Dusart upper holds on [60184,1e7]:', bool(np.all(pi[60184:]<=xs/(lx-1.1))))
xs=np.arange(5393,Y+1); lx=np.log(xs)
print('Dusart lower holds on [5393,1e7]:', bool(np.all(pi[5393:]>=xs/(lx-1))))
