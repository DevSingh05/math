#!/usr/bin/env python3
"""Second, independent exact check of the 16-cover of RP^4 (Section 5 of the paper).

Written from scratch; does not import or reuse the authors' scripts.
Method (different from the authors' cross-product code): work in ambient R^6 with the
equation sum(u)=0 added; for every 4-subset of the 30 inequality normals of a cell solve the
5x6 homogeneous system by exact fraction-free integer elimination; keep the solution line when
it is one-dimensional and +r or -r satisfies all 30 inequalities.
"""
import itertools, sys
from fractions import Fraction
from math import gcd
from collections import Counter

def primitive(v):
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    return tuple(x // g for x in v)

def null_line(rows, ncols):
    """rows: list of integer rows. Return primitive integer vector spanning the null space if it
    is exactly one-dimensional, else None.  Exact integer elimination (row echelon)."""
    M = [list(r) for r in rows]
    piv = []
    rk = 0
    for c in range(ncols):
        p = None
        for i in range(rk, len(M)):
            if M[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                a, b = M[rk][c], M[i][c]
                M[i] = [a * y - b * x for x, y in zip(M[rk], M[i])]
                g = 0
                for y in M[i]:
                    g = gcd(g, abs(y))
                if g > 1:
                    M[i] = [y // g for y in M[i]]
        piv.append(c)
        rk += 1
        if rk == len(M):
            break
    if rk != ncols - 1:
        return None
    free = [c for c in range(ncols) if c not in piv][0]
    # back substitution with Fractions
    sol = [Fraction(0)] * ncols
    sol[free] = Fraction(1)
    for r, c in enumerate(piv):
        # row r: M[r][c]*x_c + M[r][free]*x_free = 0 (reduced echelon: other pivots eliminated)
        sol[c] = Fraction(-M[r][free], M[r][c])
    L = 1
    for x in sol:
        L = L * x.denominator // gcd(L, x.denominator)
    return primitive([int(x * L) for x in sol])

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))

def cell_rays(vecs, i, eqs):
    """extreme rays of C_i = {u : eqs.u = 0, <u,a_i> >= |<u,a_j>| all j} in ambient coordinates"""
    m = len(vecs[0])
    n = m - len(eqs)                       # dimension of the space
    normals = []
    for j in range(len(vecs)):
        if j == i:
            continue
        normals.append(tuple(a - b for a, b in zip(vecs[i], vecs[j])))
        normals.append(tuple(a + b for a, b in zip(vecs[i], vecs[j])))
    rays = {}
    for T in itertools.combinations(range(len(normals)), n - 1):
        r = null_line(list(eqs) + [normals[t] for t in T], m)
        if r is None:
            continue
        vals = [dot(nv, r) for nv in normals]
        if all(v >= 0 for v in vals):
            pass
        elif all(v <= 0 for v in vals):
            r = tuple(-x for x in r)
        else:
            continue
        rays.setdefault(r, set()).add(T)
    return rays, normals

def vectors_paper():
    V = []
    names = []
    for i in range(6):
        v = [-3] * 6
        v[i] = 15
        V.append(tuple(v)); names.append(("simplex", i + 1))
    for S in itertools.combinations(range(6), 3):
        if 0 not in S:
            continue
        v = [-7] * 6
        for s in S:
            v[s] = 7
        V.append(tuple(v)); names.append(("balanced", tuple(s + 1 for s in S)))
    return V, names

def arrangements(t):
    return set(itertools.permutations(t))

def main():
    V, names = vectors_paper()
    assert len(V) == 16 and all(sum(v) == 0 for v in V)
    # the paper's formulas <u,a_i> = 18 u_i, <u,a_S> = 14 u(S) on sum-zero u: check on a basis
    for b in range(5):
        u = [0] * 6; u[b] = 1; u[5] = -1
        for v, nm in zip(V, names):
            if nm[0] == "simplex":
                assert dot(u, v) == 18 * u[nm[1] - 1]
            else:
                assert dot(u, v) == 14 * sum(u[s - 1] for s in nm[1])
    eqs = [(1,) * 6]
    allrays = []
    total = 0
    worst = None
    facets = set()
    for i in range(16):
        rays, normals = cell_rays(V, i, eqs)
        R = sorted(rays)
        total += len(R)
        # tight sets
        for r in R:
            vals = [abs(dot(r, v)) for v in V]
            mx = max(vals)
            assert dot(r, V[i]) == mx > 0
            facets.add(tuple(j for j in range(16) if vals[j] == mx))
        ntight = Counter(sum(1 for nv in normals if dot(nv, r) == 0) for r in R)
        cmin = None; pmin = None
        for a in range(len(R)):
            for b in range(a + 1, len(R)):
                p = dot(R[a], R[b])
                if p <= 0:
                    print("NOT ACUTE: cell", i, R[a], R[b], p); sys.exit(1)
                c2 = Fraction(p * p, dot(R[a], R[a]) * dot(R[b], R[b]))
                if cmin is None or c2 < cmin:
                    cmin = c2; pmin = (p, R[a], R[b])
        sq = Counter(dot(r, r) for r in R)
        print(f"cell {i:2d} {names[i]}: {len(R)} extreme rays; squared lengths {dict(sq)}; "
              f"tight-inequality counts {dict(ntight)}; least cos^2 = {cmin} (min inner product {pmin[0]})")
        allrays.append(R)
        if worst is None or cmin < worst:
            worst = cmin
    print(f"TOTAL extreme rays {total}; least cos^2 over all cells {worst}; 2-2cos^2 = {2 - 2 * worst}")

    # --- entry-by-entry comparison with the lists printed in Proposition 5.1 ---
    paperA = set()
    for w in [(-7, -3, 1, 1, 1), (-7, -1, -1, -1, 3), (-3, -3, -3, -3, 5)]:
        arr = arrangements(w)
        print("  paper list (a): type", w, "has", len(arr), "arrangements")
        paperA |= {(7,) + a for a in arr}
    mineA = set(allrays[0])
    print("Prop 5.1(a): paper list size", len(paperA), "mine", len(mineA), "IDENTICAL" if paperA == mineA else "DIFFERENT")
    if paperA != mineA:
        print("   only paper:", sorted(paperA - mineA)); print("   only mine:", sorted(mineA - paperA))
    iS = names.index(("balanced", (1, 2, 3)))
    paperB = set()
    for p, q in [((-3, 5, 7), (-3, -3, -3)), ((-1, 3, 7), (-7, -1, -1)), ((1, 1, 7), (-7, -3, 1)), ((3, 3, 3), (-7, -5, 3))]:
        s = {a + b for a in arrangements(p) for b in arrangements(q)}
        print("  paper list (b): type", p, q, "has", len(s), "arrangements")
        paperB |= s
    mineB = set(allrays[iS])
    print("Prop 5.1(b): paper list size", len(paperB), "mine", len(mineB), "IDENTICAL" if paperB == mineB else "DIFFERENT")
    if paperB != mineB:
        print("   only paper:", sorted(paperB - mineB)); print("   only mine:", sorted(mineB - paperB))
    # type-by-type least inner products, (a)
    def typeA(r): return tuple(sorted(r[1:]))
    tA = sorted({typeA(r) for r in mineA}, key=lambda t: [(-7, -3, 1, 1, 1), (-7, -1, -1, -1, 3), (-3, -3, -3, -3, 5)].index(t))
    print("least inner products by type pair, cell a_1 (paper: 30,10,46,22,14,14 for (1,1),(2,2),(3,3),(1,2),(1,3),(2,3)):")
    for x, y in [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]:
        print("   ", (x + 1, y + 1), min(dot(r, s) for r in mineA for s in mineA if r != s and typeA(r) == tA[x] and typeA(s) == tA[y]))
    def typeB(r): return (tuple(sorted(r[:3])), tuple(sorted(r[3:])))
    order = [((-3, 5, 7), (-3, -3, -3)), ((-1, 3, 7), (-7, -1, -1)), ((1, 1, 7), (-7, -3, 1)), ((3, 3, 3), (-7, -5, 3))]
    print("least inner products by type pair, cell a_{123} (paper table rows: 10 14 18 54 / 10 6 18 / 10 14 / 10):")
    for x in range(4):
        print("   ", [min(dot(r, s) for r in mineB for s in mineB if r != s and typeB(r) == order[x] and typeB(s) == order[y]) for y in range(x, 4)])

    # --- nerve / boundary complex of P = conv(+-a) modulo antipodes ---
    sizes = Counter(len(F) for F in facets)
    faces = set()
    for F in facets:
        for k in range(1, len(F) + 1):
            faces.update(itertools.combinations(F, k))
    fvec = [sum(1 for F in faces if len(F) == k) for k in range(1, 6)]
    types = Counter(sum(1 for j in F if j < 6) for F in facets)
    print("maximal-label sets at extreme rays: sizes", dict(sizes), "f-vector", fvec,
          "Euler characteristic", sum((-1) ** k * f for k, f in enumerate(fvec)),
          "facets by number of simplex labels", dict(types))

    # --- Remark 5.2: restriction to x0^perp ---
    x0 = (7, -3, -3, -3, -3, 5)
    vals = [abs(dot(x0, v)) for v in V]
    mx = max(vals)
    I = [j for j in range(16) if vals[j] == mx]
    print("x0 =", x0, "max |<x0,a>| =", mx, "attained by", [names[j] for j in I], "; all values", vals)
    keep = [j for j in range(16) if j not in I]
    W = [V[j] for j in keep]
    worst4 = None; tot4 = 0; fac4 = set()
    for i in range(len(W)):
        rays, normals = cell_rays(W, i, [(1,) * 6, x0])
        R = sorted(rays); tot4 += len(R)
        assert R
        for r in R:
            vv = [abs(dot(r, v)) for v in W]; m4 = max(vv)
            fac4.add(tuple(j for j in range(len(W)) if vv[j] == m4))
            # consistency with Lemma 4.2: maximum over ALL sixteen vectors is attained by a kept one
            assert max(abs(dot(r, v)) for v in V) == m4
        for a in range(len(R)):
            for b in range(a + 1, len(R)):
                p = dot(R[a], R[b])
                assert p > 0, ("restricted partition not acute", i)
                c2 = Fraction(p * p, dot(R[a], R[a]) * dot(R[b], R[b]))
                if worst4 is None or c2 < worst4:
                    worst4 = c2
    faces4 = set()
    for F in fac4:
        for k in range(1, len(F) + 1):
            faces4.update(itertools.combinations(F, k))
    print("restricted 11-line partition of RP^3:", tot4, "extreme rays; least cos^2 =", worst4,
          "; (328/4301)^2 =", Fraction(328, 4301) ** 2, "equal:", worst4 == Fraction(328, 4301) ** 2,
          "; facet sizes", dict(Counter(len(F) for F in fac4)),
          "f-vector", [sum(1 for F in faces4 if len(F) == k) for k in range(1, 5)])

if __name__ == "__main__":
    main()
