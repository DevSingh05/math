"""Endpoint estimates for the comparison of two perimeter models.

Use the directed intervals of Two.py. No floating-point arithmetic is used.
"""

from Two import I, S, num, root


def check(q):
    x = q*q
    y = 1-x
    A = root(1-x*x)
    C = root(2-x)
    H1 = A*C-q*y
    H = q*H1
    P = y*A+x*q*C
    U = y+2*x*H
    D1 = C*(1-2*x*x)-2*q*y*A
    Z = root(1-4*x*x*H*H)
    W = D1*Z+2*q*H*U
    V = U*Z-2*x*H*q*D1
    # At the isosceles endpoint, V = sin(a), W = cos(a)/q.
    radius = (1-W*W/(1+V))*(1/(2*V))
    J = (1-x/(1+A))*q*C-y+y*y/(1+A)+2*y*H1*H1+4*y*P*H*H/(1+Z)
    Q1 = 2+2*y*W*W/(1+V)-x/(1+A)
    lam = H-x*J
    N = 2*y*W
    p = num(4)/3
    F = H1-p*q
    M = q*F
    L = root(1+M*M)
    K = F*F/(1+L)
    v0 = root(1-x*N*N)
    v1 = root(1-x*(N+q)*(N+q))
    cost = (N*N/(v0*(1+v0))+(N+q)*(N+q)/(v1*(1+v1)))/2
    gap = J-p-M*Q1-(lam+q*(N-q))*K
    assert radius < num(29)/100
    assert F.lo > 0 and M < num(22)/100
    assert q*(N+q) < num(3)/4
    assert num(7)/100 < gap
    assert num(1)/10 < 2*p+2*K/L-cost


if __name__ == "__main__":
    assert S*364 % (1000*128) == 0
    step = S*364//(1000*128)
    for i in range(128):
        check(I(i*step, (i+1)*step))
    print("All 128 radical intervals passed.")
