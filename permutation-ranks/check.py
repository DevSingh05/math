"""Reproduce the length-38 interval by deletion, Python 3.10 or later."""
from bisect import bisect_left


def layered(word):
    out = []
    for digit in word:
        start = len(out)
        out.extend(range(start + int(digit), start, -1))
    return tuple(out)


def lis_bounds(p, k):
    # Before each position, least last entry of a length-k increasing subsequence.
    tails, answer = [], []
    for x in p:
        answer.append(tails[k-1] if len(tails) >= k else len(p)+1)
        i = bisect_left(tails, x)
        tails[i:i+1] = [x]
    return answer


def contains_bottom(p):
    # An inversion with six smaller increasing predecessors and seven
    # larger increasing successors realizes the specified bottom.
    n = len(p)
    before = lis_bounds(p, 6)
    after = lis_bounds(tuple(n+1-x for x in reversed(p)), 7)[::-1]
    for i in range(6, n-8):
        for j in range(i+1, n-7):
            if before[i] < p[j] < p[i] < n+1-after[j]:
                return True
    return False


def delete_one(p):
    for i, x in enumerate(p):
        if i and abs(p[i-1]-x) == 1:
            continue  # adjacent consecutive entries give the same deletion
        yield tuple(y - (y > x) for y in p if y != x)


def ranks():
    a = layered("1"*6+"2"+"1"*7)
    b = layered("12"*7+"2")
    top = tuple(x+len(b) for x in a) + b
    level = {top}
    result = [1]
    for _ in range(len(top)-len(a)):
        candidates = {q for p in level for q in delete_one(p)}
        level = {q for q in candidates if contains_bottom(q)}
        result.append(len(level))
    assert level == {a}
    return result[::-1]


if __name__ == "__main__":
    sizes = ranks()
    print(sizes)
    assert sizes[14:17] == [3662, 3659, 3685]
    print("Distinct permutations in the interval", sum(sizes))
