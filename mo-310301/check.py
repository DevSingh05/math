# MathOverflow 310301: exact check that -det A_p is an odd square for p = 1 (mod 4), p < 120,
# and that det M = lambda_rho * det A_p (Step 2 of the README).  Needs sympy.
from sympy import Matrix, primerange, legendre_symbol as L, integer_nthroot
for p in primerange(5,120):
    if p%4!=1: continue
    n=(p-1)//2
    A=Matrix(n,n,lambda i,j: L(j+1,p) if i==0 else (0 if ((i+1)**2+(j+1)**2)%p==0 else L((i+1)**2+(j+1)**2,p)))
    M=Matrix(n,n,lambda i,j: (0 if ((i+1)**2+(j+1)**2)%p==0 else L((i+1)**2+(j+1)**2,p)))
    d=A.det(method='bareiss'); dm=M.det(method='bareiss')
    lam=sum((0 if (1+x*x)%p==0 else L(1+x*x,p))*L(x,p) for x in range(1,n+1))
    r,ok=integer_nthroot(-d,2)
    print(p,'sqrt(-det A)=',r,'square',ok,'odd',r%2==1,'| detM=',dm,'lambda_rho=',lam,'detM==detA*lam',dm==d*lam)
