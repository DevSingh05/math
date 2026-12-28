"""Use positivity of Bernstein basis over cos(2 pi v) = 2 t - 1."""
from math import comb,factorial
from itertools import zip_longest
from pathlib import Path
from ast import literal_eval
src=Path(__file__).resolve().with_name('TightForward.cpp').read_text()
def terms(name):
    return literal_eval(src.split(name+'[][3]=',1)[1].split(';',1)[0].replace('{','[').replace('}',']'))
def add(v,w):
    return [x+y for x,y in zip_longest(v,w,fillvalue=0)]
def scale(a,v):return [a*x for x in v]
def prod(v,w):
    z=[0]*(len(v)+len(w)-1)
    for i,x in enumerate(v):
        for j,y in enumerate(w):z[i+j]+=x*y
    return z
C=[[1],[-1,2]]
for i in range(2,19):C.append(add(prod([-2,4],C[-1]),scale(-1,C[-2])))
def proof(base,name):
    q=[base]
    for i,j,w in terms(name):
        q=add(q,scale(w,add(add(C[i],C[j]),scale(-1,add([1],C[i+j])))))
    n=len(q)-1
    coeffs=[sum(q[j]*comb(k,j)*(factorial(n)//comb(n,j)) for j in range(k+1)) for k in range(n+1)]
    def cert(b,depth):
        if min(b)>0:return 1
        assert depth<25 and min(b[0],b[-1])>0
        l,r=[],[]
        for k in range(n+1):
            l.append(b[0]<<(n-k));r.append(b[-1]<<(n-k))
            b=[x+y for x,y in zip(b,b[1:])]
        return cert(l,depth+1)+cert(r[::-1],depth+1)
    print(name,'passes on',cert(coeffs,0),'subintervals')
proof(133100-1399,'c1')  # W1+A>0.01399
proof(8900,'c3')        # D3>-0.089
proof(10000-50,'coeff') # H>0.005
