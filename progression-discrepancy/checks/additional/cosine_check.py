from fractions import Fraction as F
from math import comb
from collections import Counter
coeff = {
(1,1):579,(1,9):62,(2,3):1467,(2,8):112,(2,11):1038,(3,3):96,(3,14):148,(4,4):90,
(4,8):425,(4,11):147,(4,13):588,(5,5):962,(5,10):747,(7,7):575,(8,8):18,(8,9):407}
beta=Counter({0:10000})
for (a,b),v in coeff.items():
    beta[a]+=v; beta[b]+=v; beta[0]-=v; beta[a+b]-=v
print(sum(coeff.values()),[beta[j] for j in range(18)],sum(map(abs,beta.values())))
assert sum(beta.values())==10000
n=17
# Chebyshev polynomials in t where cos theta = 2t - 1
T=[[1]+[0]*n,[-1,2]+[0]*(n-1)]
for m in range(2,n+1):
    T.append([(4*T[-1][i-1] if i else 0)-2*T[-1][i]-T[-2][i] for i in range(n+1)])
a=[sum(beta[i]*T[i][j] for i in range(n+1)) for j in range(n+1)]
B=[sum(F(a[j]*comb(k,j),10000*comb(n,j)) for j in range(k+1)) for k in range(n+1)]
def split(z):
    left=[];right=[]
    while z:
        left.append(z[0]); right.append(z[-1])
        z=[(a+b)/2 for a,b in zip(z,z[1:])]
    return left,list(reversed(right))
def verify(z,d):
    if min(z)>F(953,100000) and max(z)<F(1233,1000):
        return min(z),max(z),d,1
    assert d<24
    sl,sr=split(z)
    lo,hi,dd,c=verify(sl,d+1); l,h,e,w=verify(sr,d+1)
    return min(lo,l),max(hi,h),max(dd,e),c+w
lo,hi,d,c=verify(B,0)
print(float(lo),float(hi),d,c)
