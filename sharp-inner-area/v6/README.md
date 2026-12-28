# The sharp equilateral cutoff for inner areas at fixed diameter and circumradius

Dev Pratap Singh · 28 December 2026 · Sixth edition

[Paper](Inner-Area.pdf) · [LaTeX](Inner-Area.tex) · [Cheeger transitions](Transitions.md) · [Checksums](SHA256SUMS)

## When does the equilateral triangle win?

Fix the diameter of a planar convex body at one and prescribe the radius $R>1/2$ of its smallest enclosing circle. Keep the points that can serve as centers of disks of radius $t$ contained in the body. How large can the area of this inner body be?

The three points where a maximizing body touches its circumcircle form a triangle. For every depth $0\le t\le1/4$, Theorem 1.4 gives the exact cutoff $R_*(t)$ for the equilateral triangle. In the range $1/2<R<1/\sqrt3$ it wins precisely for $R\le R_*(t)$. The Jung endpoint $1/\sqrt3$ is separate. Only an equilateral triangle is possible there.

The cutoff decreases continuously and has one corner. The depth and circumradius of the corner satisfy

$$0.198288207759216027903414<t_c<0.198288207759216027903415,$$

$$0.568579657746733948039208<R_*(t_c)<0.568579657746733948039209.$$

| Depth | Cutoff | Optimal inner bodies at the cutoff |
|---|---|---|
| $0\le t<t_c$ | Disappearance of the six free arcs | One with three arcs |
| $t=t_c$ | Disappearance of the six free arcs | Two with three and seven arcs |
| $t_c<t\le1/4$ | Equality of two areas before the free arcs disappear | Two with nine and seven arcs |

For $0\le t\le t_c$ the formula is

$$R_*(t)=\sqrt{3/4-t}-(1/2-t)/\sqrt3.$$

For larger depths use the unique tie of the equilateral triangle and the isosceles triangle with one unit side in the interval of Theorem 1.4. Both types can be realized at constant width one. Beyond the cutoff through the disappearance of the six free arcs only the isosceles triangle wins. Some comparisons beyond that transition remain open.

For **every** final depth $0\le T\le1/4$, the largest radius through which the equilateral formula works at all depths from zero to $T$ is $R_*(T)$. In particular

$$0.562074373170543029133108<R_*(1/4)<0.562074373170543029133109.$$

## Why the earlier argument stopped

The [fifth edition](https://github.com/DevSingh05/math/blob/a4382216c9e6ee221371166a02d4d0066b54ce41/sharp-inner-area/v5/Inner-Area.pdf) proved the fixed-depth result from 0.22 through 0.25. The sign used in the earlier second variation can fail below a depth near 0.20589108. Lemma 16.1 treats the radius as a function of angle along a family of stationary configurations. Strict concavity and a comparison with the endpoint give the needed sign up to the disappearance of the free arcs at every positive depth.

A different calculation locates the corner near 0.19828821. It compares the two areas at the precise radius where the equilateral model loses its free arcs. The sign of the difference changes just once for positive depths through 0.22. Section 16 removes cancelling low-order terms before bounding the derivative on intervals that reach zero. The zero-depth comparison is included for completeness.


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
    python3 -B Boundary.py
    python3 -B Slope.py
    python3 -B Change.py

The first three programs cover the overlap estimate, numerical brackets and four-cut construction of the second edition. [Concavity.py](Concavity.py) checks the second derivative. [Feasible.py](Feasible.py) checks the ordered normals, absent-pair distances and derivative under rotation. [Endpoint.py](Endpoint.py) treats the two-unit boundary. [Range.py](Range.py), [Depths.py](Depths.py) and [Zones.py](Zones.py) check the sign tables in Sections 12 and 13. The geometric deductions use the written proof.

[Switch.py](Switch.py) verifies the middle switch tests. [TransitionsExact.py](TransitionsExact.py) retains the earlier tie checks and provides interval differentiation. [FirstTie.py](FirstTie.py), [SingleCrossing.py](SingleCrossing.py) and [TieBrackets.py](TieBrackets.py) check the two uniqueness comparisons and the final enclosures.

[Reduction.py](Reduction.py) checks the exclusion of other contact patterns through the free-arc transition. [Uniform.py](Uniform.py) checks the 24 rectangles for the two area derivatives, the transition signs and the three threshold brackets of Theorem 15.3.

[Boundary.py](Boundary.py) excludes the remaining unit-chord configurations up to the transition. [Slope.py](Slope.py) checks the sign of the radius derivative of the area difference. [Change.py](Change.py) checks the loss of equilateral optimality at the transition and the additional perimeter comparisons.

For the four formal supplements use Lean 4.37.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a).

    lake env lean /path/to/Overlap.lean
    lake env lean /path/to/Ordering.lean
    lake env lean /path/to/Uniform.lean
    lake env lean /path/to/Concave.lean

[Overlap.lean](Overlap.lean) checks two algebraic steps in Proposition 5.1 given the mixed area, integral and scalar bounds. [Ordering.lean](Ordering.lean) proves the order of the winners and uniqueness of the last tie given the nested angle intervals and the integrated estimate of Section 14.3. [Uniform.lean](Uniform.lean) proves the simultaneous range criterion in Corollary 15.4 from the fixed-depth criterion, monotonicity and endpoint hypotheses. [Concave.lean](Concave.lean) proves the strict second derivative sign from the bounds and two differentiated identities of Lemma 16.1. These six declarations use only propext, Classical.choice and Quot.sound. The geometry, interval estimates and full classification are outside Lean.

To typeset the paper, run the following three times with TeX Live.

    pdflatex -no-shell-escape -halt-on-error Inner-Area.tex

Separate AI reviews checked the arguments, prior work and finite inequalities. No journal peer review is recorded.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the repository’s MIT license.
