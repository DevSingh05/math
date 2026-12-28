"""Extend the concavity check to all radii above the free-arc transition.
The first count, printed on import, repeats the Section 12 check.
"""
from Concavity import recurse, F

if __name__ == "__main__":
    print("Full depth range", recurse(
        [56275*F//100000, 3*F//4, 0],
        [57736*F//100000, F, 87*F//1000], 0))
