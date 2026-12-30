"""Exact inequalities for the sublist averaging proof."""
from fractions import Fraction as Q


def check(test, label):
    if not test:
        raise ArithmeticError(label)


k = 5_000_000_000_000
delta_cap = Q(1, 2**100)
rho = Q('1e-19')
twice_r = Q('.0000671')  # Section 48
r = twice_r / 2
check(k > 100 and 2**64 > 10**19, "powers")
check((64 + 2)*rho < Q('1e-16'), "entropy bound")
check(Q('.000336e-8')/(5_500_000_000-1) < rho, "Section 48 inclusion")
check(3**5 < 2**8, "2-log_2 3")
s0 = (twice_r + Q('1e-16'))/Q('.4')
check(s0 < Q('.00017'), "first support bound")
check(s0/(1-r) < Q('.000171'), "availability")
h = Q('6e-9')
check(r*Q('.000171') < h, "shortened dimension")
s = Q('.00007')
gap = s*(1-delta_cap)/2-r-h-Q('1e-16')
check(gap > 0 and gap**2 > s0*h/2, "enlarged support")
check(1-s/(1-r) > Q(1,32), "outer threshold")
check(1/(1-8*delta_cap) < 2 and 8*delta_cap < Q(1,3), "entropy threshold")
check(Q(7,4)**4 > 7 and 1-8*Q(1,8)+8*Q(1,8)**2 >= 0, "D threshold")
cost = s/(2*(k-4))+rho/(1-delta_cap)
check(cost < Q('7.11e-18'), "cost increment")
check(Q('.245')-rho > Q('.244'), "minimum price")
check(delta_cap/(1-delta_cap) < Q('.001') and Q('.000171') < Q(1,2), "z below .001")
gain = (Q('.244')*Q('.999')*Q('3e-17') - Q('7.11e-18'))/32
check(gain > Q('6e-21'), "final gain")
print("Section 48 charge at most", Q('.000336e-8')/(5_500_000_000-1))
print("Gain at least", gain, "times 2^(-%d)" % k)
