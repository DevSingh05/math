# Inner area at fixed diameter and circumradius through every feasible depth

Dev Pratap Singh · 28 December 2026 · Tenth edition

[Paper](Inner-Area.pdf) · [LaTeX](Inner-Area.tex) · [Cheeger transitions](Transitions.md) · [Checksums](SHA256SUMS)

## The complete classification

Fix the diameter of a planar convex body at one and prescribe its circumradius $1/2<R\le1/\sqrt3$. The centers of all radius-$t$ disks that fit inside the body form its inner body. How large can the inner area be?

The paper gives the maximum and the equality cases at **every depth**. The maximum is positive exactly when $0\le t<1-R$. In that range each maximizing body touches its circumcircle at exactly three points. Their triangle determines the optimal inner body up to isometry. The outer bodies are described by inclusions and need not be unique. Requiring constant width one does not change the maximum.

Here is a guide to the formulas and contact triangles as the radius increases. At a tie two nonisometric contact triangles maximize for the same radius and depth.

| Depth | Result | What happens |
|---|---|---|
| $0\le t\le1/4$ | Theorem 1.6 | The full order includes an interval of scalene winners for every positive depth in this range. |
| $1/4\le t\le1/3$ | Theorem 1.7 | The scalene interval disappears near depth 0.260187. |
| $1/3\le t<1/2$ | Theorem 1.8 | Only the three symmetric types occur, with exactly two ties. |
| $t\ge1-R$ | Lemma 20.1 | Every admissible body has zero inner area. |

The first three rows apply in the positive-area range only. At fixed depth, the number of radii with a tie is zero, one or two as specified in Corollary 1.9. The sharp equilateral cutoff $R_*(t)$ decreases strictly from $1/\sqrt3$ to $1/2$.

## The remaining depths from one third onward

The [ninth edition](https://github.com/DevSingh05/math/blob/3fa128585d8f50affd62d731f47b9739dfc076cc/sharp-inner-area/v9/Inner-Area.pdf) reached depth one third. For every $1/3\le t<1/2$ the sequence on the positive-area range is now known.

| Radius | Maximizing triangle |
|---|---|
| $R\le R_*(t)$ | Equilateral |
| $R_*(t)\le R\le R_2(t)$ | Isosceles with one unit side |
| $R_2(t)\le R$ | Two unit sides, with three at the Jung radius if it is in range |

Both rows apply at a shared endpoint. These examples give strict lower bounds truncated at 14 decimal places. Adding $10^{-14}$ to each gives a strict upper bound. Sections 21–23 give enclosures of width $10^{-24}$.

| Depth | First tie | Second tie |
|---|---|---|
| $1/3$ | 0.54619275945128 | 0.55188415025332 |
| $3/8$ | 0.53555748282478 | 0.54150942715797 |
| $9/20$ | 0.51324832564333 | 0.51792310706925 |

As the depth tends to one half, the positive-area interval shrinks. Measure the two tie radii from one half in units of $q=1/2-t$. Their limiting values are $1-2/D^*$ and $2/5$, respectively. The first is the earlier diameter and inradius transition of [Delyon, Henrot and Privat](https://doi.org/10.5802/aif.3484). The two competitors with a unit side have identical leading scaled areas. Theorem 24.1 and the expansions that follow distinguish them and give the first corrections to both tie radii.

## The two changes near depth one quarter


The [eighth edition](https://github.com/DevSingh05/math/blob/e9f59c83dbad9a0801bbf792d633e51c13798952/sharp-inner-area/v8/Inner-Area.pdf) determined the answer through depth one quarter. Theorem 1.7 extends the classification through one third. A scalene triangle is optimal on an open interval of circumradii at each positive depth below $t_L$, where

$$0.260186925507777594496505<t_L<0.260186925507777594496506.$$

At $t_L$ the scalene interval collapses. Two isosceles triangles tie, one with a single unit side and the other with two. The radius of that tie lies strictly between 0.564775826508268281670186 and 0.564775826508268281670187.

The earlier obstruction near 0.25009679 has a different meaning. The angular tests at the two ends of the one-unit family change order there. The areas determine the actual winning triangle. Lemma 20.3 locates the reversal and Section 22 proves that the scalene interval persists past it. Its length tends to zero linearly, with coefficient about 0.01791435. The radius where the second unit side appears has a continuous first derivative at $t_L$, but its second derivative jumps.

## From one quarter to one third

For each depth in this range there are exactly two radii with nonisometric maximizing contact triangles. The table gives the sequence as the radius increases. At a tie both indicated triangles win, even at constant width one.

| Depth | First tie | Between the ties | Second tie |
|---|---|---|---|
| $1/4\le t<t_L$ | Equilateral and isosceles with one unit side | Isosceles, then scalene | Scalene and two-unit |
| $t_L\le t\le1/3$ | Equilateral and isosceles with one unit side | Isosceles with one unit side | One-unit and two-unit isosceles triangles |

Below the first tie only the equilateral triangle wins. Above the second only the two-unit triangle wins, with three unit sides at the Jung radius. At depth one third the two radii satisfy

$$0.546192759451281136373488<R_*(1/3)<0.546192759451281136373489,$$

$$0.551884150253327962959048<R_2(1/3)<0.551884150253327962959049.$$

## Results through depth one quarter


Theorem 1.6 describes the earlier regimes for depths from zero to one quarter. Each maximizing body touches its smallest enclosing circle at exactly three points. The three points form its contact triangle. At positive depth, increase $R$ from one half toward the Jung radius $J_*=1/\sqrt3$.

| Open interval in radius | Contact triangle |
|---|---|
| $1/2<R<R_*$ | Equilateral |
| $R_*<R<R_u$ | Isosceles with a longer base, all sides shorter than one |
| $R_u<R<R_0$ | Isosceles with exactly one unit side |
| $R_0<R<R_2$ | Scalene with one unit side |
| $R_2<R<J_*$ | Two unit sides |

The second interval disappears at depths $t\ge t_c$. The scalene interval is nonempty for every $0<t\le1/4$. At the Jung radius all three sides are unit. At zero depth the equilateral triangle wins throughout.

At a boundary the two adjacent shapes meet continuously unless there is a tie. At $R_0$ only the symmetric one-unit triangle wins. The three critical depths below specify all other boundary cases through depth one quarter. Each optimal triangle gives a unique inner body at the prescribed depth. Different outer bodies can realize the same inner body, and each triangle is realized at constant width one.

## The last change through depth one quarter

The [seventh edition](https://github.com/DevSingh05/math/blob/d17445432a2c82ecdc4e417c97c9200b28005c83/sharp-inner-area/v7/Inner-Area.pdf) gave a two-triangle test. Section 19 proves that the change from a scalene triangle to two unit sides happens exactly once. It is continuous through the depth $t_*$ given by

$$0.22965218854665<t_*<0.22965218854667.$$

From just above that depth through one quarter the two distinct triangles tie at $R_2$. The endpoint equation $G(H)=0$ then occurs too early. The proof compares the areas by integrating the angular derivative from the scalene winner to the two-unit endpoint.

| Depth | Number of radii with two nonisometric optimal triangles |
|---|---|
| $0\le t\le t_0$ | Zero |
| $t_0<t\le t_*$ | One |
| $t_*<t\le1/4$ | Two |

At depth one tenth the triangle becomes scalene just above a radius near 0.57587992668771. The second unit chord appears continuously near 0.57642609791473. At depth one quarter the last change is a tie, with

$$0.566114063598757786552203<R_2(1/4)<0.566114063598757786552204.$$


## When does a side reach one?

At any fixed depth $0<t\le1/4$, increase the circumradius. Theorem 1.5 determines the first radius $R_u(t)$ at which a contact triangle with a unit side is optimal. Below it all three sides are shorter. Above it every maximizing triangle has a unit side.

| Depth | What happens at the first unit side |
|---|---|
| $0<t\le t_0$ | The longer base of an isosceles triangle reaches length one continuously. |
| $t_0<t<t_c$ | Two different isosceles triangles tie. Only one has a unit side. |
| $t_c\le t\le1/4$ | An equilateral triangle ties with an isosceles triangle with a unit side. |

The first critical depth is isolated by the determinant test in Section 18.

$$0.185131469542575363<t_0<0.185131469542611743.$$

At depth $1/10$, for example, a side first reaches one at a radius strictly between 0.57565745259204 and 0.57565745259205. The full intersection of the three disks for the two-unit triangle in Theorem 7.1 becomes optimal only at a radius between 0.57655720262784 and 0.57655720262785.

## How to use the area comparison through depth one quarter

The [sixth edition](https://github.com/DevSingh05/math/blob/e3540fb11261a6b3f03fd78613f59e11f420683a/sharp-inner-area/v6/Inner-Area.pdf) determined the equilateral cutoff. For $0<t<t_c$ there is a further interval in which no side has reached one and the equilateral triangle has already lost. The new maximizing triangle there is isosceles with a longer base and all sides shorter than one.

1. Up through the disappearance of the six free arcs of the equilateral model, use Theorem 1.4.
2. From there up to the radius $R_{\rm b}$ of Lemma 16.3, compare the two isosceles candidates of Section 18. Theorem 18.1 gives the winner on each side of the change.
3. Above $R_{\rm b}$ and below $R_{\rm end}$ use the last two changes proved in Section 19. Section 17 gives the angle rule, geometric tests and area formulas.
4. From $R_{\rm end}$ through the Jung radius use the disk intersection in Theorem 7.1.

## The equilateral cutoff

The curve $R_*(t)$ gives the largest radius up through which the equilateral triangle wins at depth $t$. At $R=1/\sqrt3$ only the equilateral triangle is possible when the maximum area is positive. At zero depth it wins over the entire range.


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

For $t_c<t\le1/4$ use the unique tie in Theorem 1.4. In this depth range, above the cutoff up through the disappearance of the six free arcs, only the isosceles triangle with a unit base wins. For greater depths use Theorems 1.7 and 1.8. The equilateral and isosceles winners can both be realized at constant width one.

For **every** final depth $0\le T<1/2$, the largest radius through which the equilateral formula works at all depths from zero to $T$ is $R_*(T)$. In particular

$$0.562074373170543029133108<R_*(1/4)<0.562074373170543029133109.$$

## Why the earlier argument stopped

The [fifth edition](https://github.com/DevSingh05/math/blob/a4382216c9e6ee221371166a02d4d0066b54ce41/sharp-inner-area/v5/Inner-Area.pdf) proved the fixed-depth result from 0.22 through 0.25. The sign used in the earlier second variation can fail below a depth near 0.20589108. Lemma 16.1 treats the radius as a function of angle along a family of stationary configurations. Strict concavity and a comparison with the endpoint give the needed sign up to the disappearance of the free arcs for every $0<t\le1/4$.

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
    python3 -B Strip.py
    python3 -B Angles.py
    python3 -B Limits.py
    python3 -B Stationary.py
    python3 -B Fold.py
    python3 -B Edges.py
    python3 -B EndpointTurn.py
    python3 -B Loss.py
    python3 -B Diagram.py
    python3 -B Geometry.py
    python3 -B AnglesDeep.py
    python3 -B Deep.py
    python3 -B FirstCaps.py
    python3 -B First.py
    python3 -B Merger.py
    python3 -B Rise.py
    python3 -B Kink.py
    python3 -B SinglePair.py
    python3 -B Crossing.py
    python3 -B Double.py
    python3 -B Examples.py

The first three programs cover the overlap estimate, numerical brackets and four-cut construction of the second edition. [Concavity.py](Concavity.py) checks the second derivative. [Feasible.py](Feasible.py) checks the ordered normals, absent-pair distances and derivative under rotation. [Endpoint.py](Endpoint.py) treats the two-unit boundary. [Range.py](Range.py), [Depths.py](Depths.py) and [Zones.py](Zones.py) check the sign tables in Sections 12 and 13. The geometric deductions use the written proof.

[Switch.py](Switch.py) verifies the middle switch tests. [TransitionsExact.py](TransitionsExact.py) retains the earlier tie checks and provides interval differentiation. [FirstTie.py](FirstTie.py), [SingleCrossing.py](SingleCrossing.py) and [TieBrackets.py](TieBrackets.py) check the two uniqueness comparisons and the final enclosures.

[Reduction.py](Reduction.py) checks the exclusion of other contact patterns through the free-arc transition. [Uniform.py](Uniform.py) checks the 24 rectangles for the two area derivatives, the transition signs and the three threshold brackets of Theorem 15.3.

[Boundary.py](Boundary.py) excludes the remaining unit-chord configurations up to the transition. [Slope.py](Slope.py) checks the sign of the radius derivative of the area difference. [Change.py](Change.py) checks the loss of equilateral optimality at the transition and the additional perimeter comparisons.

[Strip.py](Strip.py) extends the unit-chord test in Lemma 16.4. [Angles.py](Angles.py) and [Limits.py](Limits.py) verify concavity and the variation at a scalene candidate. [Stationary.py](Stationary.py) and [Fold.py](Fold.py) check the base comparison, the transition in Section 18 and the example at depth one tenth.

[Edges.py](Edges.py) checks the order of the two angular endpoint tests and the last critical depth. [EndpointTurn.py](EndpointTurn.py) checks a necessary condition for a two-unit winner. [Loss.py](Loss.py) verifies the derivative and feasibility bounds in Lemma 19.3. [Diagram.py](Diagram.py) checks the examples at depths one tenth and one quarter.

[Geometry.py](Geometry.py), [AnglesDeep.py](AnglesDeep.py) and [Deep.py](Deep.py) check the angle tests, their reversal and the two symmetric areas in Section 20. [FirstCaps.py](FirstCaps.py) and [First.py](First.py) check the equilateral range. [Merger.py](Merger.py) and [Rise.py](Rise.py) check the disappearance of scalene winners. [Kink.py](Kink.py) verifies the second derivative jump in Corollary 22.3.

[SinglePair.py](SinglePair.py) checks the variation that rules out one remaining asymmetric configuration. [Crossing.py](Crossing.py) and [Double.py](Double.py) verify the two comparisons in Section 23, using normalized equations to cover arbitrarily small positive values of $q$. [Examples.py](Examples.py) checks the four tie brackets at depths $3/8$ and $9/20$.

For the eight formal supplements use Lean 4.37.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a).

    lake env lean /path/to/Overlap.lean
    lake env lean /path/to/Ordering.lean
    lake env lean /path/to/Uniform.lean
    lake env lean /path/to/Concave.lean
    lake env lean /path/to/Tangent.lean
    lake env lean /path/to/Slack.lean
    lake env lean /path/to/DeepOrder.lean
    lake env lean /path/to/Scaled.lean

[Overlap.lean](Overlap.lean) checks two algebraic steps in Proposition 5.1 given the mixed area, integral and scalar bounds. [Ordering.lean](Ordering.lean) proves the order of the winners and uniqueness of the last tie given the nested angle intervals and the integrated estimate of Section 14.3. [Uniform.lean](Uniform.lean) proves the simultaneous range criterion in Corollary 15.4 from the fixed-depth criterion, monotonicity and endpoint hypotheses. [Concave.lean](Concave.lean) proves the strict second derivative sign from the bounds and two differentiated identities of Lemma 16.1. [Tangent.lean](Tangent.lean) proves the radius bound in Lemma 16.3 from the tangent, slope and angle estimates. [Slack.lean](Slack.lean) checks the endpoint identity of Lemma 19.2 and the deduction of a strict opposite distance bound from the factored inequality in Lemma 19.3. [DeepOrder.lean](DeepOrder.lean) checks the sign of the derivative numerator in Lemma 20.2 and a conditional implication for the jump in Corollary 22.3. [Scaled.lean](Scaled.lean) checks a projection estimate, two polynomial signs and the interior solution of the limiting tie equation. These fifteen declarations use only propext, Classical.choice and Quot.sound. The geometry, interval estimates and full classification are outside Lean.

To typeset the paper, run the following three times with TeX Live.

    pdflatex -no-shell-escape -halt-on-error Inner-Area.tex

Separate AI reviews checked the arguments, prior work and finite inequalities. No journal peer review is recorded.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the repository’s MIT license.
