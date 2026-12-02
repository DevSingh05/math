#!/usr/bin/env python3
"""Two "a(n) = 1 only for ..." lists in OEIS entries of Zhi-Wei Sun are incomplete.

A269400: a(n) = number of ordered (w, x, y, z), w, x, y >= 0, z > 0, n = w^2 + x^2 + y^2 + z^2,
         with 6 w^2 x^2 + 12 x^2 y^2 + 52 y^2 z^2 + 27 z^2 w^2 a square.
         Conjectured: a(n) = 1 only for n = 3, 15, 31, 39, 71, 79, 195, 311, 319, 403, 559, 591,
         683, 719, 1031, 1439, 1643, 2519, 6879, 2^k, 2^(2k+1)*39.          But a(231) = 1.
A272084: a(n) = number of ordered (x, y, z, w) >= 0 with z < w, n = x^2 + y^2 + z^2 + w^2,
         with 4 x^2 + 5 y^2 + 20 z w a square.
         Conjectured: a(n) = 1 only for n = 2^k q (q = 1, 3, 7) and n = 4^k m (m = 21, 30, 38, 62,
         70, 77, 142, 217, 237, 302, 382, 406, 453, 670).                    But a(3013) = 1.

The script reproduces the first terms listed in each entry, then lists every n below a bound with
a(n) = 1 that is not in the conjectured list.      usage: verify.py [BOUND=3100]
"""
import math, sys

def sq(v): return v >= 0 and math.isqrt(v) ** 2 == v

def a269400(n):
    c, R = 0, math.isqrt(n)
    for w in range(R + 1):
        for x in range(R + 1):
            if w * w + x * x > n: break
            for y in range(R + 1):
                r = n - w * w - x * x - y * y
                if r <= 0: break
                z = math.isqrt(r)
                if z * z == r and sq(6 * w*w*x*x + 12 * x*x*y*y + 52 * y*y*z*z + 27 * z*z*w*w): c += 1
    return c

def a272084(n):
    c, R = 0, math.isqrt(n)
    for x in range(R + 1):
        for y in range(R + 1):
            if x * x + y * y > n: break
            for z in range(R + 1):
                r = n - x * x - y * y - z * z
                if r < 0: break
                w = math.isqrt(r)
                if w * w == r and z < w and sq(4 * x*x + 5 * y*y + 20 * z * w): c += 1
    return c

def odd_part(n):
    while n % 2 == 0: n //= 2
    return n

LIST1 = {3, 15, 31, 39, 71, 79, 195, 311, 319, 403, 559, 591, 683, 719, 1031, 1439, 1643, 2519, 6879}
def in_list1(n):
    if n in LIST1 or odd_part(n) == 1: return True
    return odd_part(n) == 39 and (n // 39).bit_length() % 2 == 0      # n = 2^(odd) * 39

LIST2 = {21, 30, 38, 62, 70, 77, 142, 217, 237, 302, 382, 406, 453, 670}
def in_list2(n):
    if odd_part(n) in (1, 3, 7): return True
    while n % 4 == 0: n //= 4
    return n in LIST2

if __name__ == "__main__":
    B = int(sys.argv[1]) if len(sys.argv) > 1 else 3100
    assert [a269400(n) for n in range(1, 21)] == [1,1,1,1,2,2,2,1,3,3,2,3,4,3,1,1,4,5,2,3]
    assert [a272084(n) for n in range(1, 21)] == [1,1,1,1,2,1,1,1,2,3,3,1,2,1,2,1,3,3,2,2]
    print("A269400: a(231) =", a269400(231), " in the conjectured list:", in_list1(231))
    print("A272084: a(3013) =", a272084(3013), " in the conjectured list:", in_list2(3013))
    print("A269400: n <", B, "with a(n) = 1 outside the list:",
          [n for n in range(1, B) if a269400(n) == 1 and not in_list1(n)])
    print("A272084: n <", B, "with a(n) = 1 outside the list:",
          [n for n in range(1, B) if a272084(n) == 1 and not in_list2(n)])
