# The perimeter, diameter and inradius diagram for planar convex bodies

Dev Pratap Singh · Fifth edition · 28 December 2026

[Paper](Perimeter.pdf) · [LaTeX](Perimeter.tex) · [Edition history](https://devsingh05.github.io/math/results/perimeter-diagram/#history)

## The complete perimeter diagram

At prescribed diameter and inradius, how long can the boundary of a planar convex body be? Theorem 1.1 gives both endpoints, every equality case and every intermediate value. The new boundary is the maximum below constant width. At diameter one the maximizing examples pass from a circular slice to an isosceles triangle, then to a Reuleaux triangle with three equal caps removed, and finally to bodies of constant width. The slice and triangle tie at a unique positive inradius strictly between $0.263555$ and $0.263556$.

## The inner perimeter

The centers of disks of radius $t$ contained in a body form its inner parallel body. Prescribe diameter one and outer circumradius $R$. Write

$$
t=1/2-q,\qquad R=1/2+q(1-2r),\qquad 0<r<1/2.
$$

Here $r$ bounds the inradius after dividing inner lengths by $2q$. Denote the largest inner perimeter by $N$.

Sections 6 through 11 give the exact maximum and all maximizers for every $\rho\le r<1/2$ once $q$ is sufficiently small depending on the fixed cutoff $\rho>0$. These results include an analytic transition between an asymmetric shape with six arcs and a triangle with three circular sides.

## A second tie

What happens if the radius parameter also tends to zero? Section 12 sets $e=\sqrt q$ and $r=ke$. Theorem 12.1 gives the expansion of $N/(2q)$ through order $e^2$, uniformly on every bounded positive range $0<k\le M$ with fixed $M>2$. It also gives exact optimizers from arbitrarily small positive $k$ through a short interval on the far side of a new tie.

- Through $k_0(e)=1-e/2+O(e^2)$ the full symmetric intersection of three disks is optimal.
- From there to $k_1(e)$ two more disks enforce the diameter constraint. The symmetric contact triangle still wins.
- At $k_1(e)$ a different contact triangle ties. It wins up to $k_2(e)$.
- The proof determines all maximizing bodies up to and including $k_2(e)$. The interval between these last two thresholds has length $10e^2+O(e^3)$.

The analytic thresholds satisfy

$$
k_1(e)=2-6e+3e^2+\frac{161}{3}e^3+O(e^4),\qquad
k_2(e)=2-6e+13e^2-24e^3+O(e^4).
$$

For fixed $1<k<2$ the limiting unit segment is centered at the circumcenter. For fixed $k\ge2$ the center lies at an endpoint instead. In the first of these ranges the new estimate is

$$
\frac{N}{2q}=2+4(k-1)e+(12k+2-4k^2)e^2+O(e^3).
$$

The earlier fixed-radius expansion cannot be used by simply inserting $r=ke$. That substitution gives an incorrect quadratic coefficient in this range. For bounded $k$ above $k_2(e)$ the expansion leaves the exact shapes open.
## A uniform bound across scales

Section 13 connects these estimates without requiring any relation between the two small parameters. Let $P_f$ be the normalized perimeter of the full symmetric intersection before imposing the diameter constraint. Let $S$ be the limiting slice perimeter and $C$ the coefficient from the asymmetric branch. Up to the first transition $r_*(q)$ the following estimate holds uniformly for every positive $r$.

$$
\frac{N}{2q}=\min\{P_f,S(r)-C(r)\sqrt q\}+O(q).
$$

The order of this error is sharp. The formula also covers parameters tending to zero more slowly than $\sqrt q$. The exact shapes in that intermediate range and the general problem at arbitrary depths remain open.

## Verification

Run the three standard-library checks with assertions enabled on Python 3.10 or later.

    python3 Short.py
    python3 Lower.py
    python3 Sign.py

[Short.py](Short.py) verifies 1,284 boxes. [Lower.py](Lower.py) checks the first crossing and 6,583 rectangles. [Sign.py](Sign.py) proves the degree-bounded identity and brackets the zero of the correction in Corollary 11.3.

Use Lean 4.37.0 in [the tested Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) with local paths to the files.

    lake env lean -DwarningAsError=true /path/to/Variance.lean
    lake env lean -DwarningAsError=true /path/to/Selection.lean
    lake env lean -DwarningAsError=true /path/to/Arcs.lean
    lake env lean -DwarningAsError=true /path/to/Correction.lean
    lake env lean -DwarningAsError=true /path/to/Thin.lean

The formal checks cover the following parts of the argument.

- [Variance](Variance.lean) checks the three-point projection and variance bounds and the equality implication.
- [Selection](Selection.lean) checks a sign, a half-base bracket and slope estimates given the differentiated triangle equation.
- [Arcs](Arcs.lean) checks the algebra of the arc comparison and trimming bound and two numerical margins.
- [Correction](Correction.lean) reduces the sign of the correction to a polynomial and solves the tie equations given the Taylor identities.
- [Thin](Thin.lean) checks the one-chord comparison, conditional equality, the quadratic coefficient and the balance determining the second tie at quadratic order.

The geometry, asymptotics, finite comparisons and complete theorems remain outside Lean. Separate AI reviews examined the mathematics and priority. No journal peer review is recorded.

## Earlier sources

[First edition](https://github.com/DevSingh05/math/tree/b5c5e3573fabcd653da00737233089b3c06f4df0/perimeter-diagram) · [Second edition](https://github.com/DevSingh05/math/tree/ecf08cef2d1ee2a45c7b9d71aad816eb8a9e3671/perimeter-diagram/v2) · [Third edition](https://github.com/DevSingh05/math/tree/bb03f39463b0e1638a2f8c6aba50bfa2dc0bcd18/perimeter-diagram/v3) · [Fourth edition](https://github.com/DevSingh05/math/tree/b795c16c694f457f7f6038450fc0f4e5abb08069/perimeter-diagram/v4)

[File checksums](SHA256SUMS) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
