"""Exact last arithmetic in QuarticEarly.md. Standard library only."""

from fractions import Fraction as Rat


def main():
    total = 0
    for digit in (0, 1):
        h = 11 - 4 * digit
        # d=h+2n divides h^2-4 or h^2+8h-4 according to the sign of n.
        limit = h * h + 8 * h - 4
        choices = []
        for d in range(-limit, limit + 1):
            if (d - h) % 4:
                continue
            n = (d - h) // 2
            z = n * n + 4 * max(-n, 0) - 1
            if z % d:
                continue
            choices.append(n)
            B = n + 1
            norm = z * z // d
            x = Rat(B, 2)
            for U in (1, 2):
                for L in (0, 1):
                    # U is the trace of u, L the quadratic coefficient of m.
                    M = (
                        4 * x**3
                        - 3 * x**2
                        + 2 * L * x
                        + Rat((4 * U + 6 - 4 * B) * norm, 8 * z)
                    )
                    N = Rat(norm, 16) - x**4 + x**3 - L * x**2 + M * x
                    if M.denominator != 1 or N.denominator != 1:
                        continue
                    if not N or not (L - M + N):
                        continue  # m(0) or m(1) is zero
                    total += 1
                    print("digit,n,U,L,M,N", digit, n, U, L, int(M), int(N))
                    assert N > 1 + max(0, M)
        print("possible n for digit", digit, choices)
    assert total == 5


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
