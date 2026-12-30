"""Upper bound for correlated retentions with unrestricted lengths and masses."""
from bisect import bisect_right
from math import isqrt
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions.")
base = Path(__file__).resolve().parent
sys.path.insert(0, str(base))
from listcap import S, lo, hi, up, exp, gauss, J, cost, want, r0

def Q(x):
    a, b = gauss(x)
    return a*S//(2*hi), up(b*S,2*lo)

def moment(q):
    a, b = J(q)
    return S*S//b, up(S*S,a)

# Two ranges in the truncation point q.  The hazard increases and
# the truncated variance decreases.
for q, low, high, variance in [(0,790,798,364), (1900,2280,2290,121)]:
    a, b = moment(q*S//1000)
    assert low*S <= 1000*a <= 1000*b <= high*S
    assert 1000*a*(a-q*S//1000) >= (1000-variance)*S*S
assert moment(2500*S//1000)[1]*100 <= 283*S
assert moment(4*S)[1]*100 <= 425*S
assert 425*100*S <= 54*8*r0*100
assert Q(2500*S//1000)[1]*160 < S
# The endpoint r at s=1/8.
r8 = isqrt(S*S-(S//8)**2)
eps = up(S,2**80)
bound = 260*S//10**6
assert up(2*Q(59*S*S//(16*(r8+1)))[1]*250,196)+160*eps < bound
assert 2*Q(4*S)[1] + eps < 64*S//10**6
assert 2*Q(3000*S//1000)[0] >= 4*bound
assert 5*(S//2-Q(3000*S//1000)[1]) > 2*S
assert 5*exp(366**2*S//20000)[0]*(Q(66*S//100)[0]-Q(366*S//100)[1]) >= 900*S*S
# sup over nonnegative base coordinates of the raw means.
raw = up(160*64*S,90*10**6)
pair = up(raw**2 * exp(-4*r0*732//100 + 732**2*S//1280000)[1],2*S*S)
error = Q(10*S)[1]+160*5*500*eps+pair
assert error <= 34*S//10**20
assert 4*r0 >= 10*S//8
# Common numerical checks for the two price bounds.
assert 2*hi < 3*S
assert 15**3 < 6*1000
assert 9**3*4000 < 3*100**3
assert 4*S//1000 + up(800*S*S,8000*r0) < 15*S//100
assert 4*S//1000 + up(10*S*S,8*19*r0) < 9*S//100
assert 600*r0*8 >= 4760*S
assert 320000*Q(476*S//100)[1] < S
assert exp(48*14*S//1000)[1] < 2*S
assert (up(8*S*S,r0)+800*S//1000)*100 <= 895*r0
assert 100*S*S <= 102*r0*r0
assert 32*1000-32 >= 31950
for v, j in [(364,16800),(121,26000)]:
    assert 31950-510-up(v*895**2,20000) >= j

def levels(bounded):
    prev = 0
    jumps = []
    for x in range(600,4001,10):
        y = (x-4000+(140 if bounded else 0))*S//1000
        prob = Q(-y)[0]
        if bounded:
            prob += exp((48*y//10)+48**2*S//200)[0]*Q(y+48*S//10)[0]//S
        c = max(0,S-up(bound*S,prob))
        assert prev <= c <= S
        jumps.append(c-prev)
        prev = c
    return jumps

both = [levels(False),levels(True)]

def offset(a, h, upper):
    s=a*S//1000
    r=isqrt(S*S-s*s)+(1 if upper else 0)
    value=(s*h//1000 - 4*S)*S
    return 4*S+(up(value,r) if upper else value//r)

classes = [(790,2290,16800,2000), (2280,2830,26000,250)]
class Price:
    def __init__(self, a, b, spec):
        h, k, j, err = spec
        self.lower = offset(a,h,False)
        self.upper = offset(b,k,True)
        self.factor = exp(-j*a*a*S//10**9)[1]
        self.err = err*S//10**6
        assert 0 <= self.lower <= self.upper <= 330*S//1000
        self.table = {}

    def target(self,d):
        return up(self.factor*want(d),S)

    def prepare(self,d):
        shift = d*S//1000-self.lower
        assert shift+600*S//1000 > 0
        if shift not in self.table:
            self.table[shift] = gauss(shift+4*S)[1]
        final = self.table[shift]
        points = [999*(gauss(shift+x*S//1000)[0]-final)//1000
                  for x in range(600,4000,10)] + [0]
        assert all(a > b for a,b in zip(points,points[1:]))
        self.high = sum(val*delta for val,delta in zip(points,both[0]))//S
        self.neg = [-v for v in points]
        self.prefix = [0]
        self.suffix = [0]*(len(points)+1)
        for delta in both[1]:
            self.prefix.append(self.prefix[-1]+delta)
        for i in range(len(points)-1,-1,-1):
            self.suffix[i] = self.suffix[i+1]+points[i]*both[1][i]
        self.t0 = self.upper-d*S//1000
        self.deduction = 2*d*S//1000+self.err

    def price(self,t):
        g = gauss(self.t0+t*S//1000)[0] - self.deduction
        if g <= 0:
            return g
        i = bisect_right(self.neg,-g)
        return (self.prefix[i]*g + self.suffix[i])//S

def certify(a,b):
    p, q = types = [Price(a,b,c) for c in classes]
    for k in types:
        k.prepare(800)
    global_w = max(up(k.target(800)*S,k.high) for k in types)
    total = up(global_w*cost(0),S)
    weights = {}
    for d in range(800,-5,-1):
        for k in types:
            k.prepare(d)
            got = global_w*k.high//S + sum(w*k.price(t)//S for t,w in weights.items())
            k.short = k.target(d-1)-got
        if max(k.short for k in types) <= 0:
            continue
        best = None
        for t in range(40,5001,10):
            x, y = p.price(t), q.price(t)
            if min(x,y) <= 0:
                break
            w = max(up(p.short*S,x),up(q.short*S,y))
            option = (up(w*cost(t),S),t,w)
            if best is None or option < best:
                best = option
        assert best is not None
        c, t, w = best
        assert all(w*k.price(t)//S >= k.short for k in types)
        total += c
        weights[t] = weights.get(t,0)+w
    total += 10**17*error
    print(a,b,"upper bound in millionths of 10^-17",up(total*10**6,S),flush=True)
    assert total < 2915*S//100

if __name__ == "__main__":
    grid = [0,80,100,110,115,120,123,125]
    for a,b in zip(grid,grid[1:]):
        certify(a,b)
