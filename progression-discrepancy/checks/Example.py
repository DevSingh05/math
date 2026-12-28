"""Construct and check the periodic example from Sharpness."""
from itertools import accumulate, product

def rows(R=6,K=2,L=12,n=181,B=4000):
    lo,hi=[-1],[1]
    a=lo+hi
    up=hi+lo
    P=lo*K+hi*K+a*((L-3*K)//2)+lo*K
    cycle=P+[-i for i in P]
    v=hi*K+a*(B//2)
    v+=(a*((n-1)//2)+hi)*(R-1)
    v+=a*((R+1)*L)+lo*(R-1)+up*((n-R+1-2*K)//2-(R+1)*L)+lo*K+hi*K
    v+=cycle*(R-1)
    v+=a*((2*L-R)//2)+hi*R
    v+=hi*K+lo*(R+2*K)+up*((2*L-R-4*K)//2)+hi*K
    assert len(v)==K+B+R*n+(R+1)*2*L
    return v

def check():
    R,K,n,B,d,W,l=6,2,181,4000,2,1,24
    v=rows()
    a=K*d
    M=B+R*(n+l)
    half=9000
    v+= [-1,1]*((half-K-R-len(v))//2)+[1]*(K+R)
    assert len(v)==half
    first=[s for y in v for s in (y,-y)]
    x=first+[-s for s in first]
    print('Period in ambient sites',len(x))
    for e in range(1,2*d):
        assert len(x)%e==0
        widths=[]
        for r in range(e):
            assert sum(x[r::e])==0
            H=[0,*accumulate(x[r::e])]
            widths.append(max(H)-min(H))
        print('Exact discrepancy at step',e,'=',max(widths))
        if e==2: assert max(widths)==10
    def S(b,e,t): return sum(x[b:b+t*e:e])
    H=[0,*accumulate(v)]
    assert min(H[:K+M+1])==0 and max(H[:K+M+1])==K+R
    assert H[K+M:K+M+K+1]==[K+R+i for i in range(K+1)]
    count=0
    for j in range(1,R+1):
        c=B+j*n
        for t in range(R+2):
            assert S(a,d,c+t*l)==(j if j<R or t==R else 0)
            for e,w in product([1,3],range(-a,W+1)):
                assert S(a+w,e,c+t*l)==S(a+w,e,c)
                count+=1
    for i in range(K+1):
        values=[S(a-i*d,d,m) for m in [M-l,M+2*i,M+l]]
        assert values==[0,R+2*i,0]
        print('Expansion',i,'gives',values)
    print(count,'protected endpoint comparisons, all passed')
    for ds in product([0,1],repeat=R):
        assert S(a,d,B+n*R+sum(ds)*l)==(R if all(ds) else 0)
    print('All 64 edit schedules passed')

if __name__=='__main__': check()
