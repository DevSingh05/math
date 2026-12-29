"""The pressure saddle on the common-line relaxation. Run beside prices.py."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
base = Path(__file__).with_name("prices.py")
with redirect_stdout(StringIO()):
    env = run_path(str(base))
for name in ("Box", "tail", "root", "root_down", "lg", "ln2", "k", "R", "p", "Dstar"):
    globals()[name] = env[name]


def decaying(t):
    # e^(-t), t in [0,32].
    assert t.a >= 0 and t < 33
    if t.a!=t.b:
        return Box(decaying(Box(t.b,t.b)).a,decaying(Box(t.a,t.a)).b)
    term = val = Box(1)
    for i in range(1, 261):
        term *= -t/i
        val += term
    return Box((val-term).a, val.b)


def box(a,b):
    return Box(Box(a).a,Box(b).b)


def show(key,x):
    print(key, x.fmt(54))


def tbox(x):
    return Box(tail(Box(x.b,x.b)).a,tail(Box(x.a,x.a)).b)


lmin = Box("1.16033933993625542842782e-12")
lmax = Box("1.16033933993625542842784e-12")
lam = Box(lmin.a,lmax.b)
h = box(".172547",".172549")
c = 8-h
M = (k+lam*R)/(tbox(4-h)-R)
T = lam/M
assert 233<M<234
assert Box("1e-4")<Dstar/M<Box("2e-4")
assert 0<T<Box("6e-15")
assert Box(".5")*Box("22e-6")<Box(".001")
assert tail(".16")<Box(".439")
assert decaying(c*c/2-c*Box(".16"))<Box("2e-13")
assert c*root/decaying(Box(".16")*Box(".16")/2)<21
assert lg(Box(".56")/Box(".44"))>Box(".3")
assert 2**20>1000000
assert 2*21*Box(".5")*ln2*Box("4e-4")<1
assert 42*Box("2e-13")<4
assert 4/ln2<6
assert 0<k*Box(".44")-R*Dstar*Box("1e-6")
assert Box("1e-4")>Box("3e-13")*10**8
assert Box("3e-13")/(ln2*2**200)<Box("1e-60")
for H in (Box(".172547"),Box(".172549")):
    gap = tail(8-H)-lmax*Box(".5")*(tail(4-H)-R)/(k+lmax*R)
    assert gap>0
    show("endpoint gap",gap)

# At this interior point D is negative for the upper candidate.
H = Box(".17254775308145")
C = 8-H
U = lmax*(tail(4-H)-R)/(k+lmax*R)
A = decaying(C*C/2)
alpha = ln2/2
assert tail(".000003")<Box(".5")-Box("1e-10")
assert decaying(Box(".000003")*Box(".000003")/2)/root>Box(".398")
assert C*decaying(C*(C/2-Box(".000003")))/Box(".398")<Box("2e-12")
assert Box("1e-10")/alpha>U+Box("2e-13")
margin = U/2-tail(C)-alpha*(A+U)*(A+U)/(4*(1-alpha*Box("1e-12")))
assert margin>Box("1e-38")
show("interior margin before overlap",margin)

# A tangent for the lower candidate. q=Phi(-v) and w=0.
v = Box("2.37131059948155e-14")
q = tail(v)
m = (1-q)*lg(2*(1-q)) - q*lg(1/(2*q))
a = 4-v
def slope(z):
    return decaying(a*(z+a/2))


z = root_down(lambda z: slope(z)*(tail(z)-R) - tail(a+z) + m,
              "3.827451","3.827453", n=140)
L = k*slope(z)/(q-R*slope(z))
assert lmin<L<lmax
show("pressure at explicit zero-overlap witness",L)
show("standardized tangent abscissa",z)

# Bounds for the actual saddle and model.
assert tail(".000000000003")<Box(".5")-Box("1e-12")
assert Box(".5")-Box("1e-12")-Box("22e-6")>tail(".0001")
assert Box(".5")-Box("1e-12")-Box("22e-6")>Box(".499")
kap = box("3.9999","4")
assert Box("1e-11")<decaying(kap*(4-h+kap/2))<Box("1e-5")
assert R-Box("6e-24")/Box("1e-11")>tail("4.1")
assert decaying(Box(".415"))/200>Box(".001")
assert R/Box(".499")<Box(".0001")
val = (31*p-lam*R/Dstar)/32
assert val>Box(".23826376374314652415137625184414661")
assert val<Box(".23826376374314652415137625184414662")
show("limiting bound and relaxed example",val)
print("All saddle comparisons passed.")
