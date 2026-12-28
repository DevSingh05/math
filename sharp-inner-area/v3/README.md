# Contact triangles for the Cheeger minimum at fixed diameter and circumradius

Dev Pratap Singh · 28 December 2026 · Third edition

[Paper](Inner-Area.pdf) · [LaTeX](Inner-Area.tex) · [Switch and coexistence proof](Transitions.md) · [Checksums](SHA256SUMS) · [Second edition](https://github.com/DevSingh05/math/blob/c5565a25e423b46b84cb30e0e1dbfe7da0a0c443/sharp-inner-area/v2/Inner-Area.pdf) · [First edition](https://github.com/DevSingh05/math/blob/7ac09c2e38162b3e67f7ff241c47a2bea61f1b1e/sharp-inner-area/Inner-Area.pdf)

## Which three points touch the smallest enclosing circle?

Every planar Cheeger minimizer at diameter one and circumradius $1/2<R\le1/\sqrt3$ has exactly three contacts. The three points form an equilateral triangle or at least one side has length one. Sections 11–13 reduce the problem to at most three triangles at each test depth needed in the intermediate range. At the optimal depth at most two triangles up to isometry can win.

| Circumradius | Necessary shape at the minimum |
|---|---|
| Above 1/2 through 0.5618 | Equilateral |
| 0.5646918 through the switch below | Isosceles with one unit side |
| Above the switch through 0.5682 | Scalene with one unit side |
| 0.5683 through the Jung radius | Two unit sides, with three at the Jung radius |

The [supplement](Transitions.md) places the isosceles-to-scalene switch strictly between 0.56767042347278 and 0.56767042347280. It also proves that two nonisometric triangles tie for the minimum at some radius strictly between 0.5682 and 0.5683.

The short list and area equation apply in the omitted intervals. We have not located the exact switches between the competing candidates there. Uniqueness of the contact triangle does not imply uniqueness of the original convex body. The sharp minimum is unchanged if constant width one is required.

The second edition reached the two-unit triangle from a threshold between 0.57149580470 and 0.57149580471. The third reaches 0.5683. From 0.5683 up to that earlier threshold, excluding the threshold itself, the two-unit triangle still wins. Its uncut three-disk intersection violates the diameter constraint at the optimal depth. The uniform equilateral area result through radius 0.56 remains in force at all depths from zero through one quarter.

In Section 12 take the angle in equation (29) in the principal interval $(-\pi,\pi]$ before using the chord restrictions. The equilateral formula through the free-arc transition applies to the fixed triple by the converse in Section 9, since the model of Section 2 consists of contact arcs and opposite pairs. The fixed triple need not win globally.

## Reproduction

In this directory run each script with Python 3.10 or newer and ordinary assertions. All use the standard library.

    python3 -B Caps.py
    python3 -B bracket.py
    python3 -B Witness.py
    python3 -B Concavity.py
    python3 -B Feasible.py
    python3 -B Endpoint.py
    python3 -B Range.py
    python3 -B Depths.py
    python3 -B Zones.py
    python3 -B Switch.py
    python3 -B TransitionsExact.py

The first three programs cover the overlap estimate, numerical brackets and four-cut construction of the second edition. [Concavity.py](Concavity.py) checks the second derivative. [Feasible.py](Feasible.py) checks the ordered normals, absent-pair distances and derivative under rotation. [Endpoint.py](Endpoint.py) treats the two-unit boundary. [Range.py](Range.py), [Depths.py](Depths.py) and [Zones.py](Zones.py) check the sign tables in Sections 12 and 13. The geometric deductions use the written proof.

For the algebraic end of Proposition 5.1, run the following with Lean 4.37.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a).

    lake env lean /path/to/Overlap.lean

[Overlap.lean](Overlap.lean) takes the mixed area, integral and scalar bounds as hypotheses. Its two declarations use only propext, Classical.choice and Quot.sound. There is no claim that Lean verifies the contact classification.

To typeset the paper, run the following three times with TeX Live.

    pdflatex -no-shell-escape -halt-on-error Inner-Area.tex

Separate AI reviews checked the arguments, prior work and finite inequalities. No journal peer review is recorded.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the repository’s MIT license.
