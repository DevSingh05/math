"""Exact check of the explicit degeneration of the generic semisimple family S1 = aU + bV + cW' to a 4-term chain.
Pure Python (fractions); no external packages.  Run: python3 -I s1_degeneration.py
For each tested parameter (a,b,c) with abc != 0 and not a^3=b^3=c^3 it builds the bases of Lemma 5.4,
computes T'_{ijk} = f(u_i, v_j, w_k) exactly and checks:
 (1) the nine entries {0jk: j+k<=2} and {100,101,110} vanish;
 (2) the entries 012, 021, 102, 200 are nonzero;
 (3) for the weights x=(-3,1,6), y=(-3,1,3), z=(-2,1,3) every entry of weight < 1 is among the nine vanishing ones
     and the entries of weight exactly 1 are 012, 021, 102, 200; all other entries have weight >= 2."""
from fractions import Fraction as Fr
from itertools import product
def coef(i,j,k,a,b,c):
    if i==j==k: return a
    if (i+j+k)%3: return 0
    return b if (j-i)%3==1 else c
def f(x,y,z,a,b,c):
    return sum(coef(i,j,k,a,b,c)*x[i]*y[j]*z[k] for i,j,k in product(range(3),repeat=3))
def bases(a,b,c):
    sig=a**3+b**3+c**3
    P=2*a**3-b**3-c**3; Q=a**3-2*b**3+c**3; R=a**3+b**3-2*c**3
    u0=(0,1,-1); u1=(3*a*b*c,-sig,0); u2=(0,1,0)
    v0=(a,b,c); w0=(a,c,b)
    gz=(b*c*P,-a*b*R,-a*c*Q)        # z -> f(u1,v0,z)
    gy=(b*c*P,-a*c*Q,-a*b*R)        # y -> f(u1,y,w0)
    w1=(gz[1],-gz[0],0); v1=(gy[1],-gy[0],0)
    e=[(1,0,0),(0,1,0),(0,0,1)]
    w2=next(t for t in e if sum(g*s for g,s in zip(gz,t))!=0)
    v2=next(t for t in e if sum(g*s for g,s in zip(gy,t))!=0)
    return (u0,u1,u2),(v0,v1,v2),(w0,w1,w2),gz,gy
def det3(m):
    return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
WX,WY,WZ=(-3,1,6),(-3,1,3),(-2,1,3)
ZERO={(0,j,k) for j in range(3) for k in range(3) if j+k<=2}|{(1,0,0),(1,0,1),(1,1,0)}
CHAIN={(0,1,2),(0,2,1),(1,0,2),(2,0,0)}
ok=True
# weight bookkeeping (independent of the parameters)
for i,j,k in product(range(3),repeat=3):
    w=WX[i]+WY[j]+WZ[k]
    if w<1: ok&=((i,j,k) in ZERO)
    elif w==1: ok&=((i,j,k) in CHAIN)
    else: ok&=((i,j,k) not in CHAIN)
print('weight bookkeeping:', 'PASS' if ok else 'FAIL')
tests=[(1,2,5),(2,3,7),(1,1,2),(1,-1,3),(3,5,-2),(Fr(1,2),Fr(2,3),Fr(5,7)),(1,2,-3),(2,1,1),(1,2,3),(7,-4,9),(1,1,-1)]
for a,b,c in tests:
    a,b,c=Fr(a),Fr(b),Fr(c)
    assert a*b*c!=0 and not (a**3==b**3==c**3)
    Ub,Vb,Wb,gz,gy=bases(a,b,c)
    good=all(det3(m)!=0 for m in (Ub,Vb,Wb))
    # the stated formulas for the linear forms
    good&=all(f(Ub[1],Vb[0],t,a,b,c)==g for t,g in zip([(1,0,0),(0,1,0),(0,0,1)],gz))
    good&=all(f(Ub[1],t,Wb[0],a,b,c)==g for t,g in zip([(1,0,0),(0,1,0),(0,0,1)],gy))
    T={(i,j,k):f(Ub[i],Vb[j],Wb[k],a,b,c) for i,j,k in product(range(3),repeat=3)}
    good&=all(T[p]==0 for p in ZERO) and all(T[p]!=0 for p in CHAIN)
    ok&=good
    print((str(a),str(b),str(c)),'PASS' if good else 'FAIL','  chain coefficients:',[str(T[p]) for p in sorted(CHAIN)])
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
