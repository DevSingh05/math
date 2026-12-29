"""Rational checks for the asymmetric scalar comparisons."""
import sys
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sampling import I, T, log2, normal_tail, require


def certify_asymmetric():
    s, e, c, b, v0 = map(I, ("0.007824", "0.0000085", "0.00002745", "0.0078665", "0.003435"))
    h = T(s)-c
    r = I(*normal_tail())
    require(0 < r.l and r.u < s.l and 0 < e.l and e.u < s.l and
            s.u < b.l and b.u < h.l and h.u < 1 and
            0 < v0.l and v0.u < s.l and 0 < c.l, "parameter ranges")

    def divergence(u):
        return u*log2(u/s)+(1-u)*log2((1-u)/(1-s))

    def endpoint(u, v):
        cost = divergence(u)+(u-s)*divergence(e)/(s-e)
        return u-s+c+v-(T(v)+e+c)*(h-u)/(h-e)-cost

    margins = (endpoint(s, v0), endpoint(b, v0), endpoint(b, s), endpoint(h, s))
    for x, lower in zip(margins, ("0.139", "0.142", "0.160", "0.215")):
        require(x.l*10**6 > F(lower), "endpoint comparison")
    good = s+(2*e-T(e)-c)/3
    bad = s-c-T(h)
    value = (good-s/32-F(63,32)*r)/(good-bad)
    require(F("0.23822322095") < value.l <= value.u < F("0.23822322096"), "asymmetric comparison")
    print("The four endpoint margins in millionths exceed 0.139, 0.142, 0.160, 0.215.")
    print("The sufficient threshold is between 0.23822322095 and 0.23822322096.")


if __name__ == "__main__":
    certify_asymmetric()
