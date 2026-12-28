"""Reproduce the 80 integer tests in the printed middle-band argument."""
from itertools import product

def check(R):
    I=200-R
    J=4*(20000-103*I)
    tests=[[],[],[]]
    for a,b,c,d in product((0,R), repeat=4):
        A,B,C,D=200-a,200-b,200-c,200-d
        def add(index,U,V,W,x,y):
            K=200*(x-y)-103*(U-V)
            L=100*(2*x+2*y-200)-103*(U+V-I-W)
            tests[index].append(J*L-K*K)
        if a>=b and a>=d:add(0,200+A,B+D,C,I,B)
        if a<=b or a<=d:add(1,200+A,B+D,C,A,C)
        add(2,A+C,B+D,200,A,C)
    if J<=0 or any(min(row)<=0 for row in tests):
        raise ArithmeticError('nonpositive witness')
    return J,[(len(row),min(row)) for row in tests]

if __name__=='__main__':
    for R in (7,36):print(R,check(R))
