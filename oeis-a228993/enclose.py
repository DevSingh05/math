"""Uniform enclosure for all future iterates of the A228993 transform.

Use the repeated-last-convergent convention of the Left to Solve statement.
All comparisons and divisions use integers or exact fractions.
"""
from fractions import Fraction as Q


def floor_grid(x, grid):
    return (x.numerator * grid) // x.denominator


def ceil_grid(x, grid):
    return -floor_grid(-x, grid)


def common_prefix(lo, hi):
    """Return shared convergents and bounds on every remaining convergent."""
    # The product of the usual 2-by-2 continued-fraction matrices.
    A, B, C, D = 1, 0, 0, 1
    shared = []
    assert lo < hi
    while hi is not None and int(lo) == int(hi):
        digit = int(lo)
        A, B, C, D = digit*A+B, A, digit*C+D, C
        shared.append(Q(A,C))
        left, right = lo-digit, hi-digit
        lo = 1/right
        hi = 1/left if left else None
    # Every remaining tail convergent lies between floor(lo) and floor(hi)+1.
    # When hi is infinite, the endpoint A/C also covers a terminated expansion.
    a = int(lo)
    first = Q(A*a+B,C*a+D)
    if hi is None:
        last = Q(A,C)
    else:
        b = int(hi)+1
        last = Q(A*b+B,C*b+D)
    return shared, min(first,last), max(first,last)


def image(lo, hi, grid):
    shared, low_coeff, high_coeff = common_prefix(Q(lo,grid), Q(hi,grid))
    lower, upper = 3*grid, 5*grid
    # Every infinite tail lies initially between 3 and 5. Each step pulls
    # the interval back one place, rounding both endpoints outwards.
    low_scaled, high_scaled = floor_grid(low_coeff,grid), ceil_grid(high_coeff,grid)
    for _ in range(grid.bit_length()):
        lower, upper = low_scaled + grid**2//upper, high_scaled - (-grid**2//lower)
    for c in reversed(shared):
        lower, upper = floor_grid(c,grid) + grid**2//upper, ceil_grid(c,grid) - (-grid**2//lower)
    return lower, upper, len(shared)


def certify(digits):
    grid = 10**(digits+12)
    # From any 3 < x < 4 the first coefficient is 3 and all tail coefficients
    # lie in [3,4]. Hence the first image lies in [3+1/5,3+1/3].
    lo, hi = floor_grid(Q(16,5),grid), ceil_grid(Q(10,3),grid)
    depth = 1
    rows = []
    while lo//10**12 != hi//10**12:
        lower, upper, prefix = image(lo,hi,grid)
        lower, upper = max(lower,lo), min(upper,hi)
        if not lo <= lower < upper <= hi or (lo,hi)==(lower,upper):
            raise ArithmeticError("Uniform enclosure stalled before reaching the requested precision")
        lo, hi = lower, upper
        depth += 1
        rows.append((depth,prefix))
    scaled = lo//10**12
    result = f"{scaled//10**digits}.{scaled%10**digits:0{digits}d}"
    return result, depth, rows


if __name__ == "__main__":
    value, depth, rows = certify(160)
    print("Common decimal prefix:",value)
    print("Valid for all iteration indices >=",depth)
    print("Shared coefficient counts:",[p for _,p in rows])
