# The perimeter, diameter and inradius diagram for planar convex bodies

Dev Pratap Singh · Fourth edition · 28 December 2026

[Paper](Perimeter.pdf) · [LaTeX](Perimeter.tex) · [First edition](https://github.com/DevSingh05/math/tree/b5c5e3573fabcd653da00737233089b3c06f4df0/perimeter-diagram) · [Second edition](https://github.com/DevSingh05/math/tree/ecf08cef2d1ee2a45c7b9d71aad816eb8a9e3671/perimeter-diagram/v2) · [Third edition](https://github.com/DevSingh05/math/tree/bb03f39463b0e1638a2f8c6aba50bfa2dc0bcd18/perimeter-diagram/v3)

## The diagram

At fixed diameter and inradius, how long can the boundary of a planar convex body be? Theorem 1.1 gives both endpoints of the interval, every equality case and every intermediate value. At diameter one the first positive crossing lies between $0.263555$ and $0.263556$. A circular slice and an isosceles triangle tie there. As the inradius increases, the triangle becomes equilateral, the edges give way to circular arcs, and finally constant width becomes possible.

## Which shape remains after erosion?

The centers of disks of radius $t$ contained in the body form its inner parallel body. Keep diameter one and prescribe the outer circumradius $R$. Write

$$
t=1/2-q,\qquad R=1/2+q(1-2r),\qquad 0<r<1/2.
$$

Here $r$ is an upper bound on the inradius after dividing inner lengths by $2q$. For every fixed $0<\rho<1/2$, the paper now determines the **maximum inner perimeter and all equality cases** throughout $\rho\le r<1/2$ for all sufficiently small positive $q$ depending on $\rho$. This gives the exact answer for each fixed positive $r$ in the stated range as the depth approaches one half.

- **Below the moving tie**, three large disks and two unit disks give an asymmetric shape with six arcs. Its top corners are one unit apart. A short extra cut on one side is essential in the proof of optimality. Theorem 11.1 gives the equations and all outer maximizers.
- **At the tie**, the asymmetric and three-arc families both win. Theorem 8.1 and Corollary 11.2 locate the transition and show that it is analytic in $\sqrt q$.
- **Above the tie**, Theorem 9.1 gives a three-arc body with two unit chords. Once the three chords are equal a different six-arc construction takes over. It has threefold symmetry. Theorem 10.1 gives its perimeter and the final constant-width regime.

The threshold on $q$ is existential. Uniformity down to $r=0$ and a classification at arbitrary depths remain open.

## The new coefficient

For the normalized maximum on the first branch the second and third editions gave $S(r)-C(r)\sqrt q+O(q)$. Corollary 11.2 gives $S(r)-C(r)\sqrt q+K(r)q+O(q^{3/2})$. The sign of $K$ changes just once on the branch. Corollary 11.3 brackets the zero strictly between $0.25834148$ and $0.25834149$. This zero concerns a correction term. The first change of maximizing shape in the limiting diagram occurs at the larger crossing of the slice and triangle perimeters.

## Reproducing the checks

Use Python 3.10 or later with assertions enabled. These checks require only the standard library.

    python3 Short.py
    python3 Lower.py
    python3 Sign.py

[Short.py](Short.py) checks 1,284 terminal boxes. [Lower.py](Lower.py) verifies the crossing and five intervals with 74, 247, 634, 2,814 and 2,814 terminal rectangles. [Sign.py](Sign.py) checks a polynomial identity of degree at most twelve at thirteen distinct integers and verifies the two rational endpoint signs.

Run the formal checks with Lean 4.37.0 in [the tested Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) using the local paths to the files.

    lake env lean -DwarningAsError=true /path/to/Variance.lean
    lake env lean -DwarningAsError=true /path/to/Selection.lean
    lake env lean -DwarningAsError=true /path/to/Arcs.lean
    lake env lean -DwarningAsError=true /path/to/Correction.lean

[Variance.lean](Variance.lean) checks the projection and variance estimates. [Selection.lean](Selection.lean) checks sign, half-base and slope estimates under the indicated equations. [Arcs.lean](Arcs.lean) verifies the algebra of the arc comparison and trimming bounds and their numerical margins. [Correction.lean](Correction.lean) proves the reduction of the new coefficient to a polynomial sign and solves for the tie coefficients given the Taylor equations.

The geometry, analytic expansions, finite checks and complete theorems remain outside Lean. Separate AI reviews examined the mathematics and prior work. No journal peer review is recorded.

[File checksums](SHA256SUMS) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
