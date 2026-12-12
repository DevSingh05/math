"""Exact rational bounds for the constants in the A330445 sign-bias proof."""
from fractions import Fraction as Q
from math import factorial


def atan_bounds(t):
    # Alternating series ending with a negative term, followed by a positive one.
    lo = sum((-1)**j * t**(2*j+1)/(2*j+1) for j in range(10))
    return lo, lo + t**21/21


def exp_bounds(t):
    # Subsequent Taylor terms have ratio at most t/42 after term 41.
    lo = sum(t**j/factorial(j) for j in range(41))
    return lo, lo + t**41/factorial(41)/(1-t/42)


def weighted_tail(m, b):
    return Q(1,8**(m-b)) * (m*Q(8,7)+Q(8,49))


def check():
    lo5, hi5 = atan_bounds(Q(1,5))
    lo239, hi239 = atan_bounds(Q(1,239))
    pi_lo, pi_hi = 16*lo5-4*hi239, 16*hi5-4*lo239  # Machin's identity
    r_lo = 2*sum(Q(1, (2*j+1)*3**(2*j+1)) for j in range(10))
    r_hi = r_lo + 2*Q(1,21*3**21)*Q(9,8)  # log 2 = 2 atanh(1/3)
    b_lo = pi_lo**2*(1-r_hi)/(2*r_hi)
    b_hi = pi_hi**2*(1-r_lo)/(2*r_lo)
    assert b_lo > 3*r_hi
    lower = Q(1,1000)
    upper = Q(102,100000)
    assert 2*lower**2*exp_bounds(6*b_hi)[1] < 1
    assert 2*upper**2*exp_bounds(6*b_lo)[0] > 1
    assert Q(1,8)+Q(2,64)+weighted_tail(4,1) < Q(1,6)
    assert Q(3,2)*weighted_tail(8,4) < Q(1,250)
    assert 6*upper + Q(1,250) < Q(11,1000)
    c_max = Q(1,6)+2*upper
    assert c_max < Q(17,100)
    assert (1-Q(17,100)**2)*Q(102,100)**2 > 1
    assert Q(707,1000)**2 < Q(1,2) < Q(708,1000)**2
    gain_lo = lower*(Q(17,18)*Q(707,1000)-Q(11,1000))/pi_hi
    gain_hi = upper*(Q(708,1000)+Q(11,1000))*Q(102,100)/pi_lo
    assert Q(20,100000) < gain_lo < gain_hi < Q(24,100000)
    print("Certified: the limiting fraction above the leading approximation lies in (0.50020, 0.50024).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
