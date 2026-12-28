# The perimeter, diameter and inradius diagram for planar convex bodies

Dev Pratap Singh · Third edition · 28 December 2026

[Paper](Perimeter.pdf) · [LaTeX](Perimeter.tex) · [First edition](https://github.com/DevSingh05/math/tree/b5c5e3573fabcd653da00737233089b3c06f4df0/perimeter-diagram) · [Second edition](https://github.com/DevSingh05/math/tree/ecf08cef2d1ee2a45c7b9d71aad816eb8a9e3671/perimeter-diagram/v2)

Theorem 1.1 determines the entire interval of perimeters of a planar convex body at fixed diameter and inradius. Sections 6 through 10 apply that result to inner parallel bodies under a circumradius constraint.

## What changes at positive scale?

Fix diameter one. The centers of all disks of radius $t$ contained in a body form its inner body. Let $N$ be the greatest perimeter of this inner body at a prescribed outer circumradius $R$. Write

$$
t=1/2-q,\qquad R=1/2+q(1-2r),\qquad 0<r<1/2.
$$

Here $r$ bounds the inradius of the inner body after dividing lengths by $2q$. The second edition determined the first loss on the slice branch and proved a unique transition $r_*(q)$ near the first crossing. The new Sections 9 and 10 give the **exact maximum** from this moving tie through constant width for all sufficiently small positive $q$.

Set $B=1/(4q)+1/2$, $r_E=1/\sqrt{12}+B-\sqrt{B^2-1/4}$ and $r_w=1-1/\sqrt3$.

- From the tie through $r_E$, the value comes from the intersection of three disks of radius $B$. Two chords between corners have length one. At $r_E$ all three have length one. Theorem 9.1 gives the formula. Corollary 9.2 proves a sharp square-root stability estimate in the class with the larger minimum angle.
- From $r_E$ through $r_w$ the maximizing normalized body can be constructed from three disks of radius $B$ and three disks of radius one. Six arcs occur in the open interval. Theorem 10.1 determines the lengths. Corollary 10.2 gives the leading correction uniformly up to constant width.
- From $r_w$ onwards the maximum divided by $2q$ is $\pi$, with equality exactly for inner bodies of constant width $2q$.

All maximizers are characterized strictly above the moving tie. At the tie the two classes have equal value and the three-arc description covers the class with the larger minimum angle. An exact description of the other class at and below the tie remains open. The results require sufficiently small positive scale and do not specify a numerical cutoff.

## Improvement over the second edition

Let $p$ be the half-base of the isosceles triangle in the limiting diagram. For $r_c\le r\le1/\sqrt{12}$ the earlier comparison bounded the loss by a constant times $q$. The new formula gives

$$
\frac{N}{2q}=2+2p-\frac{4r(1+p^3)}{1-p-p^2}q+O(q^2).
$$

The leading coefficient of the loss is positive. After subtracting this term the error is at most a constant times $q^2$, uniformly over the closed interval.

## Verification

The two integer comparisons have been retained from the first edition. Run on Python 3.10 or later with assertions enabled.

    python3 Short.py
    python3 Lower.py

[Short.py](Short.py) checks 1,284 terminal boxes. [Lower.py](Lower.py) checks the crossing and five intervals with 74, 247, 634, 2,814 and 2,814 terminal rectangles.

The Lean files have separate scopes.

- [Variance.lean](Variance.lean) proves the three-point variance and projection estimates and the equality implication.
- [Selection.lean](Selection.lean) checks a sign estimate, a half-base bracket and the algebraic slope bound given the differentiated triangle equation.
- [Arcs.lean](Arcs.lean) checks the passage from the tangent inequality to the arc comparison, the trimming deficit given the two input bounds, the limiting coefficient and the strict numerical margin in Section 10.

Run with Lean 4.37.0 in [the tested Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), replacing the paths as needed.

    lake env lean -DwarningAsError=true /path/to/Variance.lean
    lake env lean -DwarningAsError=true /path/to/Selection.lean
    lake env lean -DwarningAsError=true /path/to/Arcs.lean

The geometry, interval checks, asymptotics and full optimization theorems remain outside Lean. Separate AI reviews checked the mathematics and priority. No journal peer review is recorded.

[File checksums](SHA256SUMS) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
