# Sharp inner areas and Cheeger contact transitions at fixed diameter and circumradius

Dev Pratap Singh · 28 December 2026 · Fifth edition

[Paper](Inner-Area.pdf) · [LaTeX](Inner-Area.tex) · [Cheeger transitions](Transitions.md) · [Checksums](SHA256SUMS)

## How far does the equilateral formula hold?

Fix the diameter of a planar convex body at one. Prescribe the radius $R$ of its smallest enclosing circle. At depth $t$, keep the points that can serve as centers of disks of radius $t$ contained in the body. How large can the area of this inner body be?

For all depths from zero to one quarter the equilateral formula in Theorem 1.1 is sharp simultaneously through a largest radius $b_*$. The fifth edition proves

$$0.562074373170543029133108<b_*<0.562074373170543029133109.$$

At that radius and depth one quarter, two nonisometric inner bodies maximize. One has nine circular arcs, the other seven. Their respective outer bodies touch the smallest enclosing circle in an equilateral triangle and an isosceles triangle with one unit side. Both are possible at constant width one. The formula fails immediately above this radius at depth one quarter.

For fixed $0.22\le t\le0.25$ and $1/2<R<1/\sqrt3$, Theorem 15.3 shows that an equilateral triple wins precisely for $R\le R_*(t)$. This threshold decreases strictly and is real analytic. Corollary 15.4 gives the sharp simultaneous endpoint $R_*(T)$ for every interval of depths $[0,T]$ with $0.24\le T\le0.25$.

| Depth | Lower and upper bounds for the threshold |
|---|---|
| 0.22 | 0.56612861463919 to 0.56612861463920 |
| 0.24 | 0.56351598384633 to 0.56351598384634 |
| 0.25 | 0.56207437317054 to 0.56207437317055 |

The [fourth edition](https://github.com/DevSingh05/math/blob/39d4273b219d24736e43eb454bebb50e995dce70/sharp-inner-area/v4/Inner-Area.pdf) gave the Cheeger classification below. Its uniform inner-area guarantee was 0.56, with a sufficient condition reaching just above 0.56002. The new argument compares perimeters to follow the change of optimizer as the depth varies.


## Which points touch the smallest enclosing circle?

Every planar Cheeger minimizer at diameter one and circumradius $1/2<R\le1/\sqrt3$ has exactly three contacts. Theorem 1.3 identifies every triangle they can form up to isometry. Write $J_*=1/\sqrt3$.

| Circumradius | Contact triangle |
|---|---|
| $1/2<R\le R_f$ | Equilateral |
| $R_f\le R\le R_s$ | Isosceles with exactly one unit side |
| $R_s<R\le R_c$ | Scalene with exactly one unit side |
| $R_c\le R\le J_*$ | Two unit sides, with three at the Jung radius |

The first tie is near 0.56423261541403, the change of symmetry near 0.56767042347279 and the last tie near 0.56826398308734. Only the isosceles triangle wins at the middle change. Section 14 gives [strict enclosures](Transitions.md). Both triangles at each tie occur even among bodies of constant width one.

The minimum is $1/\tau$, where the maximum inner area at depth $\tau$ equals $\pi\tau^2$. Corollaries 1.2 and 7.4 and Theorem 12.1 give the scalar equations. Each optimal triple determines its inner body uniquely at this depth. Theorem 1.3 describes the possible outer bodies by inclusions.

## Earlier editions

The [third edition](https://github.com/DevSingh05/math/blob/a971cc7169d5a84b1fa726adcdfb8b5a0df798f3/sharp-inner-area/v3/Inner-Area.pdf) and its supplement located the middle switch and showed a tie between scalene and two-unit triangles. The fourth settles both intervals of competition. The guaranteed equilateral range at the Cheeger minimum grows from 0.5618 to 0.56423261541 and the two-unit range starts at 0.56826398309 instead of 0.5683. These decimals round inward. The table gives the sharp endpoints.

The [first edition](https://github.com/DevSingh05/math/blob/7ac09c2e38162b3e67f7ff241c47a2bea61f1b1e/sharp-inner-area/Inner-Area.pdf) reached 0.54 for the equilateral inner-area formula at all depths through one quarter. The [second edition](https://github.com/DevSingh05/math/blob/c5565a25e423b46b84cb30e0e1dbfe7da0a0c443/sharp-inner-area/v2/Inner-Area.pdf) reached 0.56 and proved a terminal formula with a full three-disk intersection. Both remain in force. Below the threshold in Corollary 7.4, the winning two-unit triangle needs a smaller inner body at the Cheeger depth.

## Reproduction

Run each script from this directory with Python 3.10 or newer and ordinary assertions. All use the standard library.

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
    python3 -B FirstTie.py
    python3 -B SingleCrossing.py
    python3 -B TieBrackets.py
    python3 -B Reduction.py
    python3 -B Uniform.py

The first three programs cover the overlap estimate, numerical brackets and four-cut construction of the second edition. [Concavity.py](Concavity.py) checks the second derivative. [Feasible.py](Feasible.py) checks the ordered normals, absent-pair distances and derivative under rotation. [Endpoint.py](Endpoint.py) treats the two-unit boundary. [Range.py](Range.py), [Depths.py](Depths.py) and [Zones.py](Zones.py) check the sign tables in Sections 12 and 13. The geometric deductions use the written proof.

[Switch.py](Switch.py) verifies the middle switch tests. [TransitionsExact.py](TransitionsExact.py) retains the earlier tie checks and provides interval differentiation. [FirstTie.py](FirstTie.py), [SingleCrossing.py](SingleCrossing.py) and [TieBrackets.py](TieBrackets.py) check the two uniqueness comparisons and the final enclosures.

[Reduction.py](Reduction.py) checks the exclusion of other contact patterns through the free-arc transition. [Uniform.py](Uniform.py) checks the 24 rectangles for the two area derivatives, the transition signs and the three threshold brackets of Theorem 15.3.

For the three formal supplements use Lean 4.37.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a).

    lake env lean /path/to/Overlap.lean
    lake env lean /path/to/Ordering.lean
    lake env lean /path/to/Uniform.lean

[Overlap.lean](Overlap.lean) checks two algebraic steps in Proposition 5.1 given the mixed area, integral and scalar bounds. [Ordering.lean](Ordering.lean) proves the order of the winners and uniqueness of the last tie given the nested angle intervals and the integrated estimate of Section 14.3. [Uniform.lean](Uniform.lean) proves the simultaneous range criterion in Corollary 15.4 from the fixed-depth criterion, monotonicity and endpoint hypotheses. These five declarations use only propext, Classical.choice and Quot.sound. The geometry, interval estimates and full classification are outside Lean.

To typeset the paper, run the following three times with TeX Live.

    pdflatex -no-shell-escape -halt-on-error Inner-Area.tex

Separate AI reviews checked the arguments, prior work and finite inequalities. No journal peer review is recorded.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the repository’s MIT license.
