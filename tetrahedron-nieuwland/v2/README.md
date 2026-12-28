# The minimum Nieuwland number among tetrahedra

Dev Pratap Singh · Version 2 · 28 December 2026

[Paper](Tetrahedron.pdf) · [Source](main.tex) · [Formal proof](Lean/Lower.lean) · [Verification](Lean/Verification.txt) · [First version on Hexagon](https://hexagonmath.org/2612.10082v1)

## Theorem 1.1

For a nondegenerate tetrahedron $T$, let $\ell$ and $d$ be its shortest and longest edge lengths. The Nieuwland number is the supremum of the positive scales at which a copy can pass through a straight tunnel in the original with positive clearance and without turning.

$$
\nu(T)\ge 2\sqrt3-\sqrt6+\frac{1-\ell/d}{20}.
$$

The earlier [coefficient of 1/3700](https://github.com/DevSingh05/math/blob/0b9e2ee6312817a14a1cdbd5e3232201f7e10f21/tetrahedron-nieuwland/Lean/Lower.lean) increases by a factor of 185. The sharp minimum $2\sqrt3-\sqrt6$ is unchanged. Equality in the minimum holds exactly for regular tetrahedra.

[Hervay’s numerical conjecture](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) concerns the minimum. Bence Hervay also established the value for the regular solid. Raj Gosain and Benjamin Grimmer gave the regular pose. The paper discusses the earlier work and the additional stability question.

## What changed

The new proof uses a scale adapted to the shortest edge in each region of shape space. It also introduces two tilted projections for thin tetrahedra. The proof in Lean establishes the bound with coefficient $1/20$ for all tetrahedra and the corresponding physical passage at every smaller positive scale.

- [Lean supplement](Lean-supplement.zip) and [build instructions](Lean/README.md)
- [Standalone checks](Tetrahedron-checks.zip) for the 223,374 terminal cells of the formal proof

## Sharp stability coefficient

The [sharp supplement](Sharp-stability.pdf) gives a separate computer-assisted proof of the best coefficient, approximately $0.05173011231861822684$. Its extremal nonregular shape has an equilateral base and its apex above the centroid. The [reproduction files](Sharp-stability.zip) include the exact upper-bound calculation, local inequalities and a second certificate with 303,943 terminal cells. The sharp result uses written arguments and exact arithmetic outside Lean. It is independent of the formal verification of the $1/20$ coefficient.

This is a preprint. No journal peer review is recorded.
