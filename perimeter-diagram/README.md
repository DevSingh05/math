# The perimeter, diameter and inradius diagram for planar convex bodies

Dev Pratap Singh · 28 December 2026

[Paper](Perimeter.pdf) · [LaTeX](Perimeter.tex)

At fixed diameter, how much boundary can a convex body have if its largest inscribed disk has prescribed radius? Theorem 1.1 gives the exact interval of possible perimeters and all equality cases. [Alexandre Delyon](https://docnum.univ-lorraine.fr/public/DDOC_T_2020_0123_DELYON.pdf#page=117) posed the diagram problem. [Bernardo González Merino](https://arxiv.org/pdf/2309.07772#page=8) describes the gap on the upper boundary. The lower boundary is earlier work.

## The four ranges

Scale the diameter to one and write $r$ for the inradius. Set $F(s)=\arccos s-\sqrt{1-s^2}$. The first transition $r_c$ is the unique positive intersection of the first two formulas in their common domain. It lies strictly between $0.263555$ and $0.263556$.

- Through $r_c$ the maximum is $\pi-2F(2r)$. A disk of radius one half cut by a central strip of width $2r$ realizes it. There are asymmetric maximizers too. The theorem characterizes them by their central symmetral.
- From $r_c$ through $1/\sqrt{12}$ it is $2+2a$, where $r=a\sqrt{(1-a)/(1+a)}$ and $0<a\le1/2$. The sides of the triangle are $1,1,2a$.
- From $1/\sqrt{12}$ through $1-1/\sqrt3$ it is $\pi-6F(r+1/\sqrt3)$. A Reuleaux triangle with three equal caps removed realizes it.
- From $1-1/\sqrt3$ through $1/2$ it is $\pi$, attained exactly by bodies of constant width one in the given class.

At the first transition the slice and the triangle both maximize. At the second transition the triangle is equilateral. At the third transition the caps disappear. Corollary 6.1 applies this diagram to the perimeter of inner parallel bodies as the depth tends to one half.

## Reproducing the finite checks

Run Python 3.10 or later with assertions enabled. Both scripts use only the standard library.

    python3 Short.py
    python3 Lower.py

[Short.py](Short.py) proves the strict short-gap inequality in Section 3 using 1,284 terminal boxes and maximum depth 18. [Lower.py](Lower.py) checks the crossing and the small-angle comparison in Section 5. The five radius intervals give 74, 247, 634, 2,814 and 2,814 terminal rectangles. All boxes have closed endpoints. The tests use rational arithmetic and integer square roots with outward rounding.

## Formal scope

[Variance.lean](Variance.lean) proves the variance and projection estimates for three planar points with pairwise distances at most one. For positive weights it also proves the equality implication for the support points. The geometric reduction, angular inequalities, finite comparisons and the full theorem are outside the formal proof.

The check used Lean 4.37.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). From that Mathlib checkout run the following with the path to this folder.

    lake env lean -DwarningAsError=true /path/to/Variance.lean

Separate AI reviews examined the mathematics and earlier results. An independent interval implementation reproduced both finite comparisons. No journal peer review is recorded.

[File checksums](SHA256SUMS) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
