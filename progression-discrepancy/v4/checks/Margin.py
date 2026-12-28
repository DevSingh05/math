"""Exact scalar comparisons used in Section 12. Python 3.10+."""
from fractions import Fraction as Q

B = Q(125661,100000)
pi_sq_upper = Q(986960441,10**8)
charge = Q(27393,4000)
upper = Q(878828,10**6)
transfer = Q(99999,100000)
keep = Q(1499999,1500000)
gap = transfer*charge*keep/(2*pi_sq_upper) - B**2*upper/4
good = B**2*(Q(1,4)+Q(6,10**6))/transfer
digit = 2*10**9
high = Q(2,5)*16*pi_sq_upper*Q(63,1000)
low = (Q(16,1000)-Q(1,2000))*digit/6012000

if __name__ == '__main__':
    assert __debug__
    assert Q(314159265358979323847,10**20)**2 < pi_sq_upper
    assert 8*B**2 < 13*transfer
    assert gap == Q(2485544229450583173,9869604410000000000000000)
    assert gap > Q(1,4000000)
    assert good < Q(2,5)
    assert high < 4 < 5 < low
    assert Q(16,1000)/(4*digit) > Q(16,10**13)
    assert all(Q(1,b) - Q(1,b+1000) > Q(1,10**10)
               for b in (1500000,1501000,1502000))
    print("B", B, "charge", charge)
    print("Margin", gap)
    print("Good-step upper bound",good)
    print("Digit comparison", high, "< 4 < 5 <", low)
