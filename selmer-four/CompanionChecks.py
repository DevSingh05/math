"""Finite tests of the near-companion mechanism. No number-theory assertions."""
if not __debug__: raise SystemExit("Enable assertions for these checks.")
from itertools import product
def mul(a,b):return 0 if not a*b else (a+b-2)%3+1
def sq(x):return mul(x,x)
def form(a,b):return tuple(mul(a,x)^mul(b,sq(x)) for x in range(4))
def trace(f):return (f[1]&1)^(f[2]>>1)
def compose(f,g):return tuple(f[x] for x in g)
def plus(f,g):return tuple(x^y for x,y in zip(f,g))
def invertible(f):return len(set(f))==4
I=form(1,0)
O=form(0,0)
C=form(2,0)
J=form(0,1)
fs={form(a,b):(a,b) for a,b in product(range(4),repeat=2)}
assert len(fs)==16
for f,(a,b) in fs.items():
 assert trace(f)==a^sq(a)
 assert fs[compose(C,compose(f,compose(C,C)))]==(a,mul(b,3))
 assert fs[compose(J,compose(f,J))]==(sq(a),sq(b))
 if not trace(f):
  assert a in (0,1)
  assert invertible(f)==((a==0)!=(b==0))
nonzero_nil=[f for f in fs if f!=O and compose(f,f)==O]
assert len(nonzero_nil)==3
assert {plus(f,g) for f,g in product(nonzero_nil,repeat=2)}=={form(0,b) for b in range(4)}
print("All 16 maps checked, with 3 nonzero rank-one nilpotents.")
def conjugate(g,f):
 return compose(g,compose(f,compose(g,g) if g==C else J))
# Crossed homomorphism values on generators C,J satisfy C^3=J^2=(CJ)^2=I.
for gset in [(C,),(C,J)]:
 cocycles=set()
 for u,v in product(fs, repeat=2):
  if plus(plus(u,conjugate(C,u)),conjugate(C,conjugate(C,u)))!=O:continue
  if len(gset)==1:
   cocycles.add((u,))
   continue
  if v!=conjugate(J,v):continue
  cj=plus(u,conjugate(C,v))
  if cj!=conjugate(C,conjugate(J,cj)):continue
  cocycles.add((u,v))
 assert cocycles=={tuple(plus(z,conjugate(g,z)) for g in gset) for z in fs}
 print(f"{len(cocycles)} crossed homomorphisms, all coboundaries, on {len(gset)} generator(s).")
def dot(x,y):
 z=0
 for a,b in zip(x,y):z^=mul(a,b)
 return z
# Modulo D_E use a basis extending a binary basis of S_E mod D_E.
# Test all choices of two nonzero projections: xi_E, and a vector of D_F.
for n in range(1,5):
 words=list(product(range(4),repeat=n))[1:]
 tests=[tuple(v) for v in product(range(2),repeat=n)]
 nonzero={v:sum((1<<i) for i,e in enumerate(tests) if dot(v,e)) for v in words}
 assert all(nonzero[a]&nonzero[b] for a,b in product(words, repeat=2))
 print(n,len(words)**2,"paired nonvanishing tests on restricted evaluations")
# Two explicit cyclic cubics at 13^2
p=13
f=lambda x:x**3+x**2-2*x-1
g=lambda x:x**3-14*x*x+49*x-7
t=lambda x:x+3*x*x
r=[x for x in range(p*p) if f(x)%(p*p)==0]
s=[t(x)%(p*p) for x in r]
assert len({x%p for x in r})==3 and len({x%p for x in s})==2 and len(set(s))==3
assert all(g(x)%(p*p)==0 for x in s)
assert g(0)%49!=0 and all(g(x)%7==x**3%7 for x in range(7))
assert sum(g(x) % 169 == 0 for x in range(169)) == 14
print("Reductions of 13-adic roots mod 169", r, s)

# Asymmetric family over Q(zeta_3). Integer interpolation tests use
# one more distinct inputs per variable than the separate degree bound.
def family_checks():
    from itertools import permutations, product

    for z in range(7):  # degree at most 6
        D, t = z**3, z+z*z
        assert t**3 - 3*D*t - D*(1+D) == 0
    for D in range(6):  # cleared j-invariant, degree at most 5
        A, B = -3*D, -D*(1+D)
        assert 1728*4*A**3*(1-D)**2 == -6912*D*(4*A**3+27*B*B)

    # The numerator of x(2Q), and the three translation signs
    # for (x^2-ab)/(2y). All identities have total degree at most 4.
    for x,a,b in product(range(5), repeat=3):
        f = x*(x-a)*(x-b)
        df = 3*x*x-2*(a+b)*x+a*b
        assert df**2 + 4*(a+b-2*x)*f == (x*x-a*b)**2
        for r,v,sign in ((0,a*b,1),(a,a*(a-b),-1),(b,b*(b-a),-1)):
            u = x-r
            assert (r*u+v)**2 - a*b*u*u == -sign*v*(x*x-a*b)

    # The progression fixes D modulo 25 and 7. Both choices of zeta_3 at 7.
    D = (1-4**2) % 175
    assert D % 5 == 0 and D % 25 != 0
    for w in (2,4):
        roots = [3*w**i % 7 for i in range(3)]
        assert len(set(roots)) == 3 and all((z**3-D) % 7 == 0 for z in roots)
        assert sorted(pow(1-z,3,7) for z in roots) == [1,6,6]
        assert pow(1-roots[0],3,7) == 6

    # All cyclic orderings and all trace-zero maps on the binary plane.
    # The pairing is one just for distinct nonzero vectors.
    for P in permutations((1,2,3)):
        for delta,b in product(range(2),range(4)):
            H = form(delta,b)
            bits = [int(H[P[i]] not in (0,P[(i+1)%3])) for i in range(3)]
            assert sum(bits) % 2 == delta
    print("Family identities, local signs and 48 cyclic pairing sums checked.")

family_checks()
# Lattice rounding in each half of the joint range, with one place reserved.
targets = 0
for n in range(1,51):
    for rate in (1,2):
        for X in range(2*n+1):
            for Y in range(X+1):
                if rate*Y + 2*(X-Y) > 2*n*rate:
                    continue
                a, b = Y//2, (X-Y)//rate
                if a+b == n:
                    if b:
                        b -= 1
                    else:
                        a -= 1
                if rate == 1 and b and b%2 == 0:
                    b -= 1
                assert a >= 0 and b >= 0 and a+b+1 <= n
                assert 0 <= X-(2*a+rate*b) <= 2 and 0 <= Y-2*a <= 2
                targets += 1
print("Lattice targets checked through n=50", targets)
