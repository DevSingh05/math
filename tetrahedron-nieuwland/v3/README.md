# The minimum Nieuwland number among tetrahedra

Dev Pratap Singh · Version 3 · 28 December 2026

[Paper](Tetrahedron.pdf) · [LaTeX](main.tex) · [Formal theorem](Lean/SharpStability.lean) · [Verification record](Lean/Verification.txt)

## The sharp coefficient

Let $T$ be a nondegenerate tetrahedron with shortest edge length $\ell$ and longest edge length $d$. Its Nieuwland number $\nu(T)$ is the supremum of scales at which a copy can pass through a straight tunnel in the original with positive clearance and without turning. Put $q=2\sqrt3-\sqrt6$. The largest real number $c$ satisfying

$$
\nu(T)\ge q+c(1-\ell/d)
$$

for every such tetrahedron is

$$
c_* = \frac{\sqrt{4/(4-M)}-q}{1-\sqrt M},\qquad
 M(4-M)^2=4,\qquad 0.29072<M<0.29073.
$$

The enclosure $0.05173011231861822684<c_*<0.05173011231861822685$ is proved by exact comparisons. The algebraic expression specifies the value. Rounding up even to the upper endpoint makes the universal inequality false.

Equality holds for the regular tetrahedron and for one nonregular shape up to similarity. To construct the second, take an equilateral base of side $\sqrt M$ and put the apex above the centroid so that all three lateral edges have length one.

## What changed

Bence Hervay [conjectured the minimum](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) and established the value at the regular tetrahedron. Raj Gosain and Benjamin Grimmer gave the regular pose. The quantitative stability problem is a further question.

- [Version 1](https://hexagonmath.org/2612.10082v1) proved the minimum, uniqueness of the minimizer and a coefficient of $1/3700$.
- [Version 2](https://devsingh05.github.io/math/tetrahedron-nieuwland/v2/Tetrahedron.pdf) proved $1/20$ in Lean and supplied a [separate computer-assisted proof](https://devsingh05.github.io/math/tetrahedron-nieuwland/v2/Sharp-stability.pdf) for the sharp value.
- Version 3 proves the optimal coefficient, attainment and both equality cases in Lean. It uses a secant estimate near the second extremizer and an algebraic discriminant argument in the exact-contact chart. The full proof covers every shape, including ties in the shortest and longest edges.

## Reproduction

[Download the Lean project](Lean-supplement.zip) and see the [build instructions](Lean/README.md). Two [standalone checks](Tetrahedron-checks.zip) independently replay the 303,943 terminal regions of the global subdivision. That subdivision is one part of the proof. The formal project also verifies the local inequalities, the spectral obstruction, and how these results apply to the geometric statement.

This is a preprint. No journal peer review is recorded.
