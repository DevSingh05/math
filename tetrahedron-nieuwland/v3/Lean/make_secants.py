"""Generate checked interval constants for the six-coordinate local estimate.
Every numeric operation emitted here is rechecked by Lean's kernel.
"""
from math import isqrt
from pathlib import Path
S=10**8
class I:
    def __init__(self,x,y=None):
        self.l=x*S if y is None else x
        self.u=x*S if y is None else y
        assert self.l<=self.u
    def __neg__(x):return I(-x.u,-x.l)
    def __add__(x,y):return I(x.l+y.l,x.u+y.u)
    def __mul__(x,y):
        a=[m*n for m in (x.l,x.u) for n in (y.l,y.u)]
        return I(min(a)//S,-((-max(a))//S))
    def inv(x):
        assert x.l>0
        return I(S*S//x.u,-((-S*S)//x.l))
    def root(x):
        assert x.l>0
        return I(isqrt(x.l*S),1+isqrt(x.u*S))
    def __repr__(x):return f'⟨{x.l},{x.u}⟩'
rows=[]
def fmt(z,d):
    return '⟨'+str(z)+',⟨'+','.join(map(str,d))+'⟩⟩'
class A:
    def __init__(self,z,d,code):
        self.z=z
        self.d=d
        self.v=z+sum((I(0,S//100)*k for k in d),I(0))
        self.id=f'v{len(rows)}'
        self.detail=fmt(z,d)
        if code.startswith('form_'):
            rows.append(f'  have {self.id} := {code}')
        else:
            rows.append(f'  have {self.id} := ({code}).cast\n    {self.detail} (by decide +kernel)')
    def __add__(x,y):
        return A(x.z+y.z,[a+b for a,b in zip(x.d,y.d)],f'{x.id}.plus {y.id}')
    def __sub__(x,y):
        return A(x.z+-y.z,[a+-b for a,b in zip(x.d,y.d)],f'{x.id}.sub {y.id}')
    def product(x,y,c):
        return A(x.z*y.z,[a*y.v+b*x.z for a,b in zip(x.d,y.d)],c)
    def __mul__(x,y):return x.product(y,f'{x.id}.mul {y.id} hw')
    def square(x):return x.product(x,f'{x.id}.sq hw')
    def __truediv__(x,y):
        z=y.z.inv();w=y.v.inv()
        slopes=[(-a)*(w*z) for a in y.d]
        value=z+sum((I(0,S//100)*k for k in slopes),I(0))
        return A(x.z*z,[a*value+b*x.z for a,b in zip(x.d,slopes)],
                 f'{x.id}.div {y.id} hw (by decide +kernel)')
    def root(x):
        z=x.z.root()
        v=x.v.root()
        return A(z,[a*(v+z).inv() for a in x.d],
                 f'{x.id}.sqrt hw {z} {v} (by decide +kernel)')

zeros=[I(0)]*6
a,b,c,d,e,g=[A(I(0),[I(int(i==j)) for j in range(6)],f'form_{x} w') for i,x in enumerate('abcdeg')]
M=A(I(29072000,29073000),zeros,'form_M w lo hi')
u,o,f,j=[A(I(x),zeros,f'form_{x} w') for x in [1,2,4,20]]
end=A(I(39000000,39000000),zeros,'form_limit w')
m=M-a
t=u-b;r=u-c;v=u-g
h=m+e;k=m;n=m+d
R=u-c-g;p=m+d
s=(f/(f-M)).root()+a/j
st=t.root()
A0=(t-r+h)/o
A1=(t-v+k)/o
z=(t+r-h)/o
P=(t+v-k)/(o*st)
L=(h-A0.square()/t).root()
Q=((h+k-n)/o-A0*A1/t)/L
Z=(k-A1.square()/t-Q.square()).root()
B=u+R-p
J=(f*p-(u-R+p).square()).root()
w=(s.square()*t-u).root()
Y=(P-Q*w)*J-B*((u+w.square()).root()*Z)
U=(u+end.square()).root()
Yu=P-Q*end-Z*(B/J)*U
beta=o*Z*U/(J*st)
alpha=z/t-end*L/st
alpha0=z/t-w*L/st
for term in ['t','L','Z','J','s','w','Y','Yu','beta','alpha','alpha0']:
    y=locals()[term]
    print(term,y.id,y.v)
print(Y.detail)
intro=f'''import RightWindow

/-! A fixed-point certificate for the six-coordinate family.
Each line records a central interval and six slope intervals. -/
noncomputable section
namespace SharpRight.Secant
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def scoreBounds : Form := {Y.detail}

theorem estimates {{M : ℝ}} (lo : 0.29072 ≤ M) (hi : M ≤ 0.29073)
    (w : Vec ℝ) (hw : Vec.box.bind w) :
    Window (family M w) (scale M w.a) ∧
    Bound w (residual (family M (Vec.same 0)) (scale M 0))
      (residual (family M w) (scale M w.a)) scoreBounds := by
'''
outro=f'''
  exact ⟨⟨I.pos ({t.id}.full hw) (by decide +kernel),
    I.pos ({L.id}.full hw) (by decide +kernel),
    I.pos ({Z.id}.full hw) (by decide +kernel),
    I.pos ({J.id}.full hw) (by decide +kernel),
    I.pos ({s.id}.full hw) (by decide +kernel),
    I.leLimit ({w.id}.full hw) (by decide +kernel),
    I.nonpos ({Yu.id}.full hw) (by decide +kernel),
    (I.pos ({alpha.id}.full hw) (by decide +kernel)).le,
    I.leOne ({alpha0.id}.full hw) (by decide +kernel),
    I.leOne ({beta.id}.full hw) (by decide +kernel)⟩,{Y.id}⟩

end SharpRight.Secant
'''
with Path('RightTable.lean').open('x',encoding='utf-8') as output:
    output.write(intro+'\n'.join(rows)+outro)
