"""Verification of the three remaining quadratic cases for eight-letter images.

Compile Screen.cpp with a C++17 compiler supporting unsigned 128-bit
integers. Supply the resulting executable as the only argument. Example
    c++ -std=c++17 -O3 Screen.cpp -o screen
    python3 CheckIrrational.py ./screen
Use Python 3.10 or later with assertions enabled.
"""
from itertools import product, permutations
from math import gcd,comb,prod
from collections import Counter
def matrices(bound,targets):
    rows=[r for r in product(range(bound+1),repeat=3) if 1<=sum(r)<=bound]
    buckets={i:[[],[],[]] for i in range(bound+1)}
    for r in rows:
        for j in range(3):
            if sum(r)!=r[j]: buckets[r[j]][j].append(r)
    for T,D in targets:
        for a,e in product(range(bound), repeat=2):
            i=T-a-e
            if not 0<=i<bound:continue
            for u in buckets[a][0]:
                _,b,c=u
                for v in buckets[e][1]:
                    d,_,f=v
                    h=a*e+a*i+e*i-D-b*d
                    for w in buckets[i][2]:
                        g,j,_=w
                        if c*g+f*j!=h: continue
                        if a*(e*i-f*j)+b*(f*g-d*i)+c*(d*j-e*g): continue
                        if not (b or j) or not (d or g) or not (f or c): continue
                        M=(u,v,w)
                        if any(tuple(tuple(M[x][y] for y in p) for x in p)<M for p in permutations(range(3))):continue
                        yield (T,D),M
def orders(M):
    return prod(comb(a+b+c,a)*comb(b+c,b) for a,b,c in M)
from functools import lru_cache
import sys
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def times(M,x):
    return tuple(dot(row,x) for row in M)

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def primitive(a):
    g=gcd(*a)
    if next(t for t in a if t)<0:
        g=-g
    return tuple(t//g for t in a)

def basis(rows):
    return next((x,y) for x,y in permutations(rows,2) if any(cross(x,y)))

@lru_cache(None)
def prefixes(w,a,b):
    x=y=0
    e=[[] for _ in range(3)]
    for j in w:
        e[j].append((x,y))
        x+=a[j]
        y+=b[j]
    return e

def lines(W,a,b):
    e=[prefixes(w,a,b) for w in W]
    F=Counter()
    for i,j,l in permutations(range(3)):
        sign=1 if (j-i)%3==1 else -1
        for p,q,r in product(e[0][i],e[1][j],e[2][l]):
            F[p[0]+q[0]+r[0],p[1]+q[1]+r[1]]+=sign
    E=[p for p in F if F[p]]
    if not E:
        return
    x,y=E[0]
    slopes={primitive((v-y,x-u)) for u,v in E[1:]}
    for i,j in slopes:
        G=Counter()
        for u,v in E:
            G[i*u+j*v]+=F[u,v]
        if not any(G.values()):
            yield primitive(tuple(i*s+j*t for s,t in zip(a,b)))

@lru_cache(None)
def choose(a,k):
    return comb(a,k) if a>=0 else (-1)**k*comb(k-a-1,k)

def ord2(g):
    assert g
    return (abs(g)&-abs(g)).bit_length()-1

def root(M,T,D,bits=270):
    # The even root of X^2-(T/2)X+D/4 by binary Hensel lifting.
    delta=0
    for j in range(1,bits):
        if (delta*delta-(T//2)*delta+D//4) % (2**(j+1)):
            delta+=2**j
    assert not (delta*delta-(T//2)*delta+D//4) % 2**bits
    x=times(M,(1,1,1))
    p=tuple(a-2*delta*b for a,b in zip(times(M,x),x))
    r=ord2(gcd(*p))
    assert r<20
    z=tuple(a//(2**r) for a in p)
    assert not any((a-(T-2*delta)*b)%2**(bits-r) for a,b in zip(times(M,z),z))
    return z

N=40
B=256
mask=2**B-1
def trim(x):return x&mask
def inv(x):return pow(x,-1,2**B)
@lru_cache(None)
def basis_data(M):
 T,D=6,-8
 k=primitive(cross(*basis(M)))
 gamma=1
 for i in range(1,B+20):
    if (gamma**2-(T//2)*gamma+D//4)%(2**(i+1)):gamma+=2**i
 z=root(M,6,-8,B+20)
 assert all(not trim(x-2*gamma*y) for x,y in zip(times(M,z),z))
 z=tuple(map(trim,z))
 h=tuple((x-y)//2 for x,y in zip(k,z))
 nu=cross(z,h)
 d=next(i for i,x in enumerate(nu) if x%2)
 g=inv(nu[d])
 r=tuple(trim(x*g) for x in nu)
 lam=trim(6-2*gamma)
 assert lam%8==4
 s=tuple(trim(choose(trim(2*gamma),i)) for i in range(N+1))
 S=[[1]]
 for i in range(1,N+1):
    S.append([0]+[trim(sum(s[l]*S[i-l][j-1] for l in range(1,i-j+2))) for j in range(1,i+1)])
 Q=[tuple(trim(choose(x,i+1))for x in z)for i in range(N+1)]
 return k,z,h,d,g,r,inv(lam//4),S,Q
@lru_cache(None)
def words_data(M,w):
 k,z,h,d,g,r,li,S,Q=basis_data(M)
 v=0; C=[0]*(N+1);E=C[:]
 for j in w:
  coeff=1
  for i in range(N+1):
   C[i]=trim(C[i]+coeff*k[j])
   if j==d:E[i]=trim(E[i]+coeff)
   coeff=coeff*(v-i)//(i+1)
  v+=z[j]
 return C,E
def test(M,W):
 k,z,h,d,g,r,li,S,Q=basis_data(M)
 a=(d+1)%3;b=(d+2)%3
 R=[r];G=[r];RK=[0];DEN=[0]
 data=[words_data(M,w)for w in W]
 E=list(zip(*(y for x,y in data)))
 C=list(zip(*(x for x,y in data)))
 for n in range(1,N+1):
  t=trim(sum(dot(G[i],C[n-i]) for i in range(n))-sum(DEN[i]*RK[n-i] for i in range(1,n)))
  v=trim(-sum(dot(R[i],Q[n-i])for i in range(n)))
  if t%4:return n
  q=trim((t//4)*li)
  if (q-v)%2:return n
  p=(q-v)//2
  rk=[0]*3;rk[a]=trim(g*(v*h[b]-p*z[b]));rk[b]=trim(g*(p*z[a]-v*h[a]))
  R.append(rk);RK.append(q)
  G.append([trim(sum(S[n][i]*R[i][j] for i in range(1,n+1)))for j in range(3)])
  DEN.append(trim(sum(dot(G[i],E[n-i])for i in range(n+1))))
 return 0
def generate(T,D,d):
    out=[];cnt=Counter()
    for _,M in matrices(8,[(T,D)]):
        k=primitive(cross(*basis(M)))
        z=root(M,T,D,300)
        cnt['matrices']+=1
        cnt['orders']+=orders(M)
        if any((x-y)%2 for x,y in zip(k,z)):continue
        cnt['parity matrices']+=1
        cnt['parity orders']+=orders(M)
        assert ord2(gcd(*cross(z,k)))==1
        gamma=1
        for i in range(1,270):
            if (gamma**2-(T//2)*gamma+D//4)%(2**(i+1)):gamma+=2**i
        assert all((a-2*gamma*b)%2**250==0 for a,b in zip(times(M,z),z))
        out.append((*sum(M,()),*k,*(x%2**128 for x in z),gamma%2**128))
    print('Initial reduction',dict(cnt),flush=True)
    return f'{T} {d} '+str(len(out))+'\n'+''.join(' '.join(map(str,row))+'\n' for row in out)
def screen(binary,T,D,d):
    import subprocess
    result=subprocess.run([binary],input=generate(T,D,d),text=True,check=True,capture_output=True)
    # A missing, incomplete or mismatched screen must not look like an empty
    # list of candidates. Check the independent stage counts before proceeding.
    nm,no,ni,np,ne,nh={
        (2,-16,22): (29,63810,19715,0,0,0),
        (2,-32,18): (16,259070,90223,0,0,0),
        (6,-8,22): (55,31549252,6446908,890,344,32),
    }[T,D,d]
    expected=f"{nm} matrices, {no} orderings, {ni} in image, {np} passing degree {d}"
    if result.stderr.strip()!=expected:
        raise AssertionError(("unexpected C++ summary",result.stderr.strip(),expected))
    passed=result.stdout.splitlines()
    assert len(passed)==len(set(passed))==np
    print(result.stderr.strip(),flush=True)
    cnt=Counter();hits=[]
    for line in passed:
        assert len(line.split())==3
        assert all(1<=len(w)<=8 and set(w)<=set("012") for w in line.split())
        W=tuple(tuple(map(int,w))for w in line.split())
        M=tuple(tuple(w.count(i)for i in range(3))for w in W)
        if not list(lines(W,*basis(list(zip(*M))))):continue
        g=test(M,W) if T==6 else 0
        cnt[g]+=1
        if not g:hits.append(tuple(line.split()))
    print("After orbit test",sum(cnt.values()),"Taylor failures by order",sorted((i,n)for i,n in cnt.items()if i),"remaining",len(hits),flush=True)
    assert sum(cnt.values())==ne and len(hits)==nh
    return hits
# Exponents stand for u*a + v*b. Comparison uses a/b -> sqrt(17)-3.
O=(0,0)
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def scale(c,x):return c*x[0],c*x[1]
def less(x,y):
    a,b=plus(x,scale(-1,y))
    b-=3*a
    if a==0:return b<0
    if a>0:return b<0 and 17*a*a<b*b
    return b<=0 or 17*a*a>b*b

def step(W,a,b,n,d):
    A,B,C=W
    def polys(w):
        offset=O;r=[Counter() for _ in range(3)]
        for c in w:
            r[int(c)][offset]+=1
            offset=plus(offset,a if c=='0' else b)
        return r
    R,S,T=map(polys,W)
    det=Counter()
    for i,j,k in permutations(range(3)):
        for p,q,r in product(R[i],S[j],T[k]):
            det[plus(plus(p,q),r)]+=(j-i)*(k-i)*(k-j)//2
    least=None
    for w,v in det.items():
        if v and (least is None or less(w,least)):least=w
    assert least is not None
    def val(row):
        t=Counter()
        for group,term in zip(row,(n,d)):
            for e in group:
                for f,c in term.items():
                    t[plus(e,f)]+=c
        return t
    a1=scale(8,b);b1=plus(a,scale(6,b))
    def factor(u,p):
        t=p.copy()
        for w,v in p.items():t[plus(w,u)]-=v
        return t
    def diff(p,q):
        p.subtract(q)
        return Counter({w:v for w,v in p.items() if v})
    nn=diff(factor(b1,val(R)),factor(a1,val(T)))
    dd=factor(b1,diff(val(S),val(T)))
    dd=Counter({w:v for w,v in dd.items() if v})
    assert abs(dd[O])==1
    return a1,b1,nn,dd,least

def germ(W):
    assert W[0] in ('12122121','21211212')
    assert all(tuple(w.count(str(i))for i in range(3))==(1,3,3) for w in W[1:])
    assert set(w[0] for w in W[1:])=={'1','2'}
    a,b,K=(1,0),(0,1),O
    n,d=Counter({O:int(W[0][0]==W[1][0])}),Counter({O:1})
    for j in range(1,4):
        a,b,n,d,h=step(W,a,b,n,d)
        K=plus(K,h)
        E=Counter()
        def good(p):return int((4*p[0]+p[1])%(2**j)==0)
        for e,x in n.items():
            for f,y in d.items():
                t=plus(e,f)
                if not less(K,t):E[t]+=x*y*(good(f)-good(e))
        if any(E.values()):return j
    return 0

def finish(hits):
    counts=Counter()
    for W in hits:
        A,B,C=W
        diff=[(x,y)for x,y in zip(B,C)if x!=y]
        if len(B)==len(C) and sorted(diff)==[('1','2'),('2','1')]:
            counts['swap']+=1
            continue
        Wrev=tuple(w[::-1]for w in W)
        if ('1212','22022012','22022201') in (W,Wrev):
            counts['gap']+=1
            continue
        j=germ(W) or germ(Wrev)
        if not j:raise AssertionError(W)
        counts['germ '+str(j)]+=1
    assert counts=={'swap':6,'gap':2,'germ 1':16,'germ 3':8}
    print('Final exclusions',dict(sorted(counts.items())))
    print('Survivors 0')

if __name__ == '__main__':
    assert __debug__ and len(sys.argv) in (2,3)
    for T,D,d in [(2,-16,22),(2,-32,18),(6,-8,22)]:
        print('Trace',T,'Product',D,'Degree',d,flush=True)
        hits=screen(sys.argv[1],T,D,d)
        if T==6:
            finish(hits)
            if len(sys.argv)==3:
                with open(sys.argv[2],"x") as f:
                    for row in hits:
                        print(*row,file=f)
        else:assert not hits
