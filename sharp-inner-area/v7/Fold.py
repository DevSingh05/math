"""Isolate the change from continuous merger to coexistence."""
from Stationary import I, F, f, sq, count, b, pos, unit
def station(s,xi):
    c=b(4700)
    h=(1-sq(c)).sqrt()
    q=s-f
    z=(sq(s*h*q.inv())-1+sq(xi)).sqrt()
    zk=(sq(s*h*q.inv())-4*sq(c)*(1-sq(xi))).sqrt()
    y=(1-2*sq(c)+sq(c*xi)).sqrt()
    H=(1+c)*xi+zk-z-y
    return H.l>0 or H.r<0 or pos(q*(z-xi)-f)
class Dual:
    def __init__(self,a,der):
        self.a,self.der=a,der
    def __neg__(self): return Dual(-self.a,-self.der)
    def __add__(self,x):
        if isinstance(x,Dual):return Dual(self.a+x.a,self.der+x.der)
        return Dual(self.a+x,self.der)
    __radd__=__add__
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return (-self)+x
    def __mul__(self,x):
        if isinstance(x,Dual):return Dual(self.a*x.a,self.a*x.der+self.der*x.a)
        return Dual(self.a*x,self.der*x)
    __rmul__=__mul__
    def inv(self):
        z=self.a.inv()
        return Dual(z,-sq(z)*self.der)
    def sqrt(self):
        z=self.a.sqrt()
        return Dual(z,self.der*(2*z).inv())
def N(s,c):
    q=s-f
    d=sq(s*c)
    h=(1-sq(c)).sqrt()
    z=(s-d)*q.inv()
    xi=1-d*q.inv()
    x=d*((2*q-d)*(sq(s)-d).inv()).sqrt()
    W=(sq(s)-4*sq(x)).sqrt()
    Y=(sq(q)-sq(x)).sqrt()
    B=q*h.inv()*(4*W.inv()-Y.inv())
    return (z-xi)*sq(h)*(xi-(1-sq(xi))*c*B)-sq(c)*(1+c*z*B)
def sign(s,c):
    e=unit(s,c)
    if pos(e) or pos(-e):return True
    if s.l>=b(8200).l:return pos(-N(s,c))
    if s.r<=b(8100).r:return pos(N(s,c))
    ds=Dual(s,b(10000)),Dual(c,b(0))
    dc=Dual(s,b(0)),Dual(c,b(10000))
    j=N(*ds).der*unit(*dc).der-N(*dc).der*unit(*ds).der
    return pos(j)
def root(s):
    L,H=b(4700).l,b(5000).r
    while H-L>500:
        m=(L+H)//2
        v=unit(s,I(m,m))
        if pos(v):L=m
        elif pos(-v):H=m
        else:break
    assert pos(unit(s,I(L,L)), -unit(s,I(H,H)))
    return N(s,I(L,H))

if __name__=='__main__':
    c=b(4700,5000)
    print('station',count(station,[b(7940,10000),b(4700,5400)],(1,1)),flush=True)
    for s in [b(8200,10000),b(7940,8100),b(8100,8200)]:
        print('sign',count(sign,[s,c],(1,5)),flush=True)
    assert F == 10**18
    for depth, sign in [(185131469542575363,-1),(185131469542611743,1)]:
        v=root(I(F-depth,F-depth))
        assert (sign*v).l>0
        print('depth', depth, 'determinant', v.l, v.r, 'denominator', F)

    # At depth one tenth the unit side is reached continuously.
    s=b(9000)
    left=495562826068449000
    right=495562826068450500
    assert pos(unit(s,I(left,left)), -unit(s,I(right,right)))
    R=f*(1-sq(I(left,right))).sqrt().inv()
    assert R.l > 575657452592040000 and R.r < 575657452592050000
    x=f*s.inv()
    y=1-x
    end=f*(x*(1-sq(y)).sqrt()+y*(1-sq(x)).sqrt()).inv()
    assert end.l > 576557202627840000 and end.r < 576557202627850000
    print("At depth one tenth",R.l,R.r,end.l,end.r,"denominator",F)
