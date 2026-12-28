# The perimeter, diameter and inradius diagram for planar convex bodies

Dev Pratap Singh · Sixth edition · 28 December 2026

[Paper](Perimeter.pdf) · [LaTeX](Perimeter.tex) · [Edition history](https://devsingh05.github.io/math/results/perimeter-diagram/#history)

## The complete perimeter diagram

At fixed diameter and inradius, how long can the boundary of a planar convex body be? Theorem 1.1 gives both endpoints of the interval, every equality case and all intermediate values. The new boundary is the maximum below constant width. At diameter one a circular slice and an isosceles triangle tie at an inradius strictly between $0.263555$ and $0.263556$. As the inradius grows, the triangle becomes equilateral, a clipped Reuleaux triangle takes over and eventually constant width is possible.

## Exactly when three points are forced

The centers of disks of radius $t$ contained in a body form its inner parallel body. Prescribe outer diameter one and circumradius $R$. The new Section 15 gives a contact criterion at every depth with a positive maximum inner area.

For $1/2<R\le1/\sqrt3$ and $0\le t<1-R$, **every maximizer of inner perimeter touches its smallest enclosing circle at exactly three points** if and only if

$$
R\ge t+\frac{1-2t}{\sqrt3}.
$$

At and above this threshold, the three opposite directions give every contact of the incircle at every depth before extinction. With strict inequality, each optimal inner body is shared by a continuum of pairwise nonisometric outer maximizers. At equality the outer body is unique up to isometry. Below the threshold there are maximizers touching along entire arcs.

## Which contacts are one diameter apart?

Write $t=1/2-q$, $R=1/2+q(1-2r)$, with $0<r<1/2$. The parameter $r$ bounds the inradius after dividing inner lengths by $2q$. A balancing triple consists of three circumcontacts whose triangle contains the circumcenter.

Theorem 14.1 proves a single rule for all sufficiently small positive $q$, without a positive lower cutoff on $r$.

- Below the transition $r_*(q)$ of Section 8, every balancing triple of every maximizer has a unit side.
- At the transition both maximizing families occur. Only the family with the smaller minimum angle has a unit side.
- Above it no maximizing body has a unit chord between circumcontacts.

The theorem also gives a uniform lower bound on the loss of perimeter when the longest side falls short. For fixed $k>2$, set $e=\sqrt q$ and $r=ke$. Corollary 14.3 concerns bodies within $e^4$ of the optimal normalized perimeter. The maximum angular excess of a balancing triple over the minimum allowed by diameter has order $e^4$. This improves the order-$e^3$ upper estimate obtainable from the preceding expansion.

## Earlier sections

Sections 6 through 11 determine the exact maximum and all equality cases for $\rho\le r<1/2$ once $q$ is sufficiently small depending on the chosen $\rho>0$. Section 12 determines another tie when $r=ke$ and $k$ is near two. For fixed $1<k<2$ the normalized inner body tends to a unit segment centered at the circumcenter. For fixed $k\ge2$ the limiting segment has an endpoint there.

Section 13 gives a uniform approximation with sharp error order across all rates of decay. Exact shapes in some intermediate regimes and the full optimization problem at arbitrary depths remain open.

## Reproducing the checks

Run the standard-library comparisons with Python 3.10 or later and assertions enabled.

    python3 Short.py
    python3 Lower.py
    python3 Sign.py

[Short.py](Short.py) verifies 1,284 boxes. [Lower.py](Lower.py) checks the first crossing and 6,583 rectangles. [Sign.py](Sign.py) checks the polynomial identity and brackets the coefficient zero in Corollary 11.3.

Use Lean 4.37.0 in [the tested Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) with the local paths to these files.

    lake env lean -DwarningAsError=true /path/to/Variance.lean
    lake env lean -DwarningAsError=true /path/to/Selection.lean
    lake env lean -DwarningAsError=true /path/to/Arcs.lean
    lake env lean -DwarningAsError=true /path/to/Correction.lean
    lake env lean -DwarningAsError=true /path/to/Thin.lean
    lake env lean -DwarningAsError=true /path/to/Pin.lean

The formal checks cover the following steps.

- [Variance](Variance.lean) checks the projection and variance inequalities.
- [Selection](Selection.lean) checks a sign, a half-base bracket and slope estimates under the stated equations.
- [Arcs](Arcs.lean) checks the algebra of the arc comparison, trimming bounds and numerical margins.
- [Correction](Correction.lean) proves a polynomial sign reduction and solves the equations for the tie coefficients given their Taylor identities.
- [Thin](Thin.lean) verifies the one-chord comparison and coefficient identities with the stated inputs.
- [Pin](Pin.lean) verifies the distance estimates and projection gain for the deformation in Section 14.

The geometric reductions, finite comparisons, asymptotics and full theorems remain outside Lean. Separate AI reviews examined correctness and priority. No journal peer review is recorded.

## Earlier sources

[First edition](https://github.com/DevSingh05/math/tree/b5c5e3573fabcd653da00737233089b3c06f4df0/perimeter-diagram) · [Second edition](https://github.com/DevSingh05/math/tree/ecf08cef2d1ee2a45c7b9d71aad816eb8a9e3671/perimeter-diagram/v2) · [Third edition](https://github.com/DevSingh05/math/tree/bb03f39463b0e1638a2f8c6aba50bfa2dc0bcd18/perimeter-diagram/v3) · [Fourth edition](https://github.com/DevSingh05/math/tree/b795c16c694f457f7f6038450fc0f4e5abb08069/perimeter-diagram/v4) · [Fifth edition](https://github.com/DevSingh05/math/tree/d18f2cc8643c2b7d3d4db97bb56e6a6d6cc18f54/perimeter-diagram/v5)

[File checksums](SHA256SUMS) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
