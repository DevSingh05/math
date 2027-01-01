# Determine conductor exponents f2, f3 of y^2 = x^3 + k as functions of (v2, u2 mod 2^a), (v3, u3 mod 3^b),
# and the reduction type at 2; brute force with PARI, check constancy.
from cypari import pari
import collections, sys
def val(n,p):
    v=0
    while n%p==0: n//=p; v+=1
    return v,n
t2=collections.defaultdict(set); t3=collections.defaultdict(set); a2=collections.defaultdict(set)
K=int(sys.argv[1])
for k in list(range(1,K))+[-k for k in range(1,K)]:
    v2,u2=val(k,2); v3,u3=val(k,3)
    if v2>=6 or v3>=6 or any(k%(q**6)==0 for q in (5,7,11)): continue
    E=pari.ellinit([0,0,0,0,k]); N=int(pari.ellglobalred(E)[0])
    f2,_=val(N,2); f3,_=val(N,3)
    t2[(v2,u2%4)].add(f2); t3[(v3,u3%9)].add(f3)
    a2[(v2,u2%4)].add(int(pari.ellap(E,2)) if f2==0 else None)
    # check odd part: N/(2^f2 3^f3) == prod p^2
    M=N//(2**f2*3**f3); kk=abs(k)//(2**v2*3**v3)
    r=1
    for p,e in zip(*[list(map(int,c)) for c in pari.factor(kk)]) if kk>1 else []:
        r*=p*p
    assert r==M,(k,N,r,M)
print("f2 by (v2,u2 mod 4):")
for key in sorted(t2): print(key, sorted(t2[key]), a2[key])
print("f3 by (v3,u3 mod 9):")
for key in sorted(t3): print(key, sorted(t3[key]))
