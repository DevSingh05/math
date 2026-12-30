"""Rational checks for the sliding chord geometry."""

from fractions import Fraction as F
from math import factorial, isqrt

N = 10**20


def sqrt_lo(x):
    return F(isqrt(x * N * N // 1), N)


def sine(x):
    x = F(x)
    return sum((-1)**j * x**(2*j+1) / factorial(2*j+1) for j in range(8))


def sin_hi(x):
    return sine(x) + F(x)**17 / factorial(17)


def cos_hi(x):
    x = F(x)
    return sum((-1)**j * x**(2*j) / factorial(2*j) for j in range(9))


def cosine(x):
    return cos_hi(x) - F(x)**18 / factorial(18)


def tan_hi(x):
    return sin_hi(x) / cosine(x)


def T(l):
    s = 1 - F(l)
    b = 1 / (2*s)
    i = 1 - b
    assert F("3.75") < s / (2*s-1) < F("3.79")
    assert sin_hi(".132") < i < sine(".134")
    s0 = i*sqrt_lo(1-b*b) + b*sqrt_lo(1-i*i)
    assert sin_hi("1.182") < s0 < s0+F(1,N) < sine("1.184")


T(".42315")
T(".424")
assert F("1.184")+F(".0046") < F("1.189")
assert F("1.189") < F("3.14159") / 2
assert F(".763") < F("3.14159") - 2*F("1.189")
assert F("3.14160") - 2*F("1.182") < F(".778")
assert F(".933") < 1/(2*F(".57685")*sin_hi("1.189"))
assert 1/(2*F(".576")*sine("1.182")) < F(".939")
assert F("3.79") * (1-F(".933")) < F(".255")
assert 1/(2*sine("1.182")) - 1/(2*sin_hi("1.1864")) < F(".001")
assert 1/(2*sin_hi("1.184")) - 1/(2*sine("1.1886")) > F(".001")
print("Endpoints and angular strip verified")

u = F("1.1645")
k = F(".939")
assert 1 - k*cos_hi(u)/sqrt_lo(1-(k*sin_hi(u))**2) > F(".266")
assert F(".035")*F(".266") > 2*F(".0046")
assert (F("3.14160")-F("1.182"))/2 < F("1.182") - F(".035")
assert F(".778")+F(".07") < F(".85")
assert F(".778")+F(".07")+2*F(".0046")+F(".134") < 1
assert F(".134")+F(".0092") < F(".144")
assert F("3.79")*F(".0092") < F(".035")
assert F(".035")*(tan_hi(".144")+tan_hi(1)) < F(".060")
assert F(".035")+1-cosine(".08") < F(".02")*F("3.75")*cosine(1)
assert cosine(".08") > sin_hi(".08")*tan_hi(1)
assert sine(".08") > F(".060")+(1-cosine(".08"))*tan_hi(1)
assert F(".933")*sine(".763") > sin_hi(".6")
print("Arc and transversality inequalities verified")

assert F(".134")+F(".0046") < F(".139")
assert F(".255")**2 + F("3.79")**2*F(".139")**2 < F(".59")**2
assert F(".255")/cosine(".85") < F(".4")
assert F(".255")+F("3.79")*F(".139")**2/2 < F(".30")
print("Incircle, disk and width bounds verified")

def tan_lo(x):
    return sine(x) / cos_hi(x)


k0, k1 = F(".933"), F(".939")
T0, T1 = F("3.49"), F("3.56")
assert T0 < F("3.75") * k0 < F("3.79") * k1 < T1
for i in range(4):
    j = F(".107") + F(".008") * i
    J = j + F(".008")
    for l in range(16):
        d = F(".49") + F(".0135") * l
        D = d + F(".0135")
        W = 1 / ((1 + cosine(D)) * sine(d))
        bracket = k1 * sin_hi(J + D)**2 + T1 * sin_hi(J)**2
        assert T1 * (sine(j) + tan_lo(d / 2) * cosine(J) - W * bracket) > -F(".30")
assert D == F(".706") and J == F(".139")

assert tan_hi(D / 2) < F(".37")
assert sin_hi(J) + sin_hi(".987") + F(".74") < F("1.75")
assert 2 * sin_hi(D) * F(".76") < 1
assert sine(".597") + cosine(".085") > F("1.5")
assert sine(".107") + sine(".87") > F(".80")
assert F(".76") * (k0 * F("1.5")**2 + T0 * F(".8")**2) > F("1.75")
assert F("1.570795") - F(".08") - F(".778") - F(".0046") - J > F(".568")
assert (1 + cosine(".568")) * sine(".568") * F("1.02") > 1
assert sin_hi(".845") < F(".75")
assert sin_hi(J) + sin_hi(".917") < F(".934")
assert sine(".107") + sine(".87") + tan_lo(".284") * (cosine(J) + cosine(".917")) > F("1.32")
assert T1 * (F("1.32") - F("1.02") * (k1 * F("1.75")**2 + T1 * F(".934")**2)) > -18


def dK(z):
    a = k0 * sine(z)
    return a * (1 - k1*k1) / (sqrt_lo(1-a*a) + F(1, N))**3


assert F("3.75") * dK(".763") / 2 > F(".30")
assert dK("1.147") > F(".67")
assert 1 - k0 * cosine("1.189") / (sqrt_lo(1-(k0*sine("1.189"))**2) + F(1, N)) < F(".31")
assert F(".67") / 4 - 18 * (F(".31") / 2)**2 + F(".30") > 0
print("64 second derivative rectangles and the mixed edge verified")

# Additional constants in the extension of the two-chord test.
assert sin_hi("1.052") < 1 and 1 / (2 * F(".576")) < sine("1.052")
assert F("1.052") + F(".125") - F("3.14159") / 4 < F(".4")
assert 1 / (4 * F(".527") * F(".576")) < F(5,6)
