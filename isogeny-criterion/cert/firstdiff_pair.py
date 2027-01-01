import sys
def primes(n):
    s = bytearray([1])*(n+1); s[0:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
def ap(ainv,p):
    a1,a2,a3,a4,a6=ainv
    if p==2:
        cnt=1
        for x in range(2):
            for y in range(2):
                if (y*y+a1*x*y+a3*y-(x**3+a2*x*x+a4*x+a6))%2==0: cnt+=1
        return 3-cnt
    b2=a1*a1+4*a2; b4=2*a4+a1*a3; b6=a3*a3+4*a6
    qr=bytearray(p)
    for y in range(1,(p+1)//2): qr[y*y%p]=1
    s=0
    for x in range(p):
        v=(4*x*x*x+b2*x*x+2*b4*x+b6)%p
        if v: s+= 1 if qr[v] else -1
    return -s
pairs=[(193600,[0,0,0,3025,0],484128,[0,0,0,-15129,0]),(264992,[0,0,0,-8281,0],341056,[0,0,0,5329,0]),
       (10816,[0,0,0,169,0],326432,[0,0,0,-10201,0]),(11,[0,-1,1,-10,-20],14,[1,0,1,4,-6])]
for N1,c1,N2,c2 in pairs:
    for p in primes(3000):
        if (N1*N2)%p==0: continue
        x,y=ap(c1,p),ap(c2,p)
        if x!=y:
            print(N1,N2,"first differing good prime",p,"a_p =",x,y); break
