"""Strict radius slope for the isosceles one-unit minus equilateral area.
Use python3 -B Slope.py, with TieBrackets.py on the import path.
"""
from TieBrackets import I, interval, root, half, S
T, W = interval('.22'), interval('.0245')
c, b, a = interval('.25'), interval('.75'), interval('1.5')

def test(H,j):
    t, w = H*j, H*(1-j)
    if t.l>T.r or w.l>W.r: return True
    t, w = I(t.l,min(T.r,t.r)), I(w.l,min(W.r,w.r))
    s, q = 1-t, half-t
    e = half-j*w
    g = j/100 + (1-j)/25
    f = e+g
    y = q*(half-w)
    d = y-t/100-w/25
    B = d*d*j*j/(s*s-d)
    x = d*root(1-t*t/(s*s-d))
    def correction(X, v, E, D):
        Z = root(3*(s*s-4*X*X))
        Y = root(3*(q*q-X*X))
        return ((12*D-(j-4*E)*(j-4*E))/(Z+a-2*t+2*(c-v))
               -(3*D-(j-2*E)*(j-2*E))/(Y+b-2*t+(c-v)))
    r = -correction(y,y,e,0)
    R = 1-r*H*H
    p = root(R*R-b)
    L = r*(1+R)/(half+p)
    U = root(3*(d-x*x))
    F = correction(x,d,f,B)+(3*B-4*f*f)/(U+half+d)+r+L
    gap = g + H*(B/(d+x)-y*(2*L-r)/(R+p))
    return F.l>0 and gap.l>0

def halves(x):
    m=(x.l+x.r)//2
    return I(x.l,m), I(m,x.r)

def prove(H,j,level=0):
    try:
        if test(H,j): return 1
    except AssertionError:
        pass
    assert level<20,(H.bounds(8),j.bounds(8))
    return sum(prove(h,k,level+1) for h in halves(H) for k in halves(j))

if __name__=='__main__':
    print('terminal boxes',prove(I(0,T.r+W.r),I(0,S)))
