"""Check monotonicity of the reflection test from the middle normal.
Use alongside Boundary.py and Limits.py with assertions enabled.
"""
from Boundary import I, F, J, f, Q, sq, count
from Limits import D

def sign(t, b, g):
    t = D(t, 1)
    s = 1-t
    N = 3*((s+f)*J+(s-Q).sqrt())
    R = -(sq(t)*b*N.inv())+J
    j = (sq(R)-Q).sqrt()*R.inv()
    k = (1-sq(j)).sqrt()
    c = 1-2*sq(j)
    W0 = (2*sq(c)-1)*(sq(s)-sq(j)).sqrt()+4*sq(j)*k*c
    W = W0*g
    V = (sq(s)-sq(W)).sqrt()
    v = -k*W-j*V+f
    d = s-Q+v
    derivative = 8*(V-j)*W + (k*V-j*W)*(1-sq((s-Q)*d.inv()))
    return derivative.x.l>0 or (t.x.l==0 and derivative.y.l>0)

if __name__ == '__main__':
    print('Endpoint derivative',count(sign,[I(0,F//4),I(0,F),I(0,F)],(6,1,1)))
