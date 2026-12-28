# The exact threshold for two neighbouring steps

Dev Pratap Singh · 28 December 2026 · Research proofs for review

[Three-page classification](Classification.pdf) · [Six-page proof](Joint.pdf) · [All eight notes in one PDF](https://devsingh05.github.io/math/progression-structures/joint/Together.pdf) · [Source, Lean and tests](https://devsingh05.github.io/math/progression-structures/joint/Joint.zip) · [Try choosing the steps](https://devsingh05.github.io/math/results/progression-structures/#joint-choice)

Take an infinite sequence of plus and minus signs. Let $D_x(d)$ be the largest absolute lead of either sign when reading a finite progression with step $d$, allowing any start and length.

For a fixed list $T$, ask for a common constant $C$ such that

$$
D_x(d)\le C\sqrt d \quad\text{and}\quad
D_x(d+1)\le C\sqrt{d+1} \qquad(d\in T).
$$

**A family of positive entropy can obey both bounds exactly when the sum of $1/d$ over $T$ is finite.** Positive entropy means that at least $\exp(cN)$ different words of length $N$ occur in the family, for some fixed $c>0$ and all $N$. The same bound on the sum applies to a single sequence containing that many different words.

The [previous result](https://devsingh05.github.io/math/progression-structures/adjacent/Steps.pdf) needed a slowly growing factor to make the sum converge. This proof removes it completely.

There is a reason to ask for both steps. The [single-step construction](https://devsingh05.github.io/math/progression-structures/overlap/Moving.pdf) gives a list with divergent reciprocal sum on which a positive-entropy family can even beat the square root. Requiring the next step too rules this out on every such list.

## Why the second step helps

The fractions on a step's grid tell us where the Fourier spectrum must have very little mass. For step $d$ the grid is

$$
G(d)=\{0,1/d,\ldots,(d-1)/d\}.
$$

Fractions can repeat. For example, $2/6$ and $5/15$ use the same point. The earlier argument assigned each index to one grid, then tried to find enough different points on the assigned grids. Some lists defeated that rule almost as badly as the upper estimate allowed.

The new arithmetic theorem says that for every set $I$ of sufficiently large indices between $D$ and $3D/2$, the union

$$
\bigcup_{d\in I}\big(G(d)\cup G(d+1)\big)
$$

contains at least $cD|I|$ distinct points for an absolute $c>0$. A fixed fraction of the total survives even if the list was chosen to create overlaps.

The proof records a conflict in one of two colours when a pair of indices shares a relevant divisor. The two colours correspond to dilations about 0 and about $-1$. If both colours were unavoidable everywhere, following the dilations through shorter and shorter walks would force the two centres to agree.

So there is an index with a free choice. Give it that side, remove it and repeat. The order matters. In the [six-index example](https://devsingh05.github.io/math/results/progression-structures/#joint-choice), removing an endpoint makes a new choice available to the next row.

Some primes have to fall into gaps between ranges for this argument to work. Requiring all the primes of a cofactor to miss the gaps would bring back a loss. Instead the proof groups cofactors by the largest prime where they differ. Only the probability that this one prime falls in a gap enters the estimate. [Eight choices of gaps](Discrete.pdf) suffice.

## Which polynomial lists behave like neighbours?

[The classification](Classification.pdf) answers this for any fixed finite list of nonconstant integer polynomials with positive leading coefficients. Take the same positive nondecreasing bound $Cg(d)$ at every listed step at index $d$. Ask whether the criterion $\sum_{d\in T}1/g(d)^2<\infty$ characterizes feasibility at any prescribed entropy rate strictly between zero and $\log 2$, for every choice of $T$ and $g$.

| Steps tested together | Does the criterion always hold? |
| --- | --- |
| $d$ and $d+1$ | Yes |
| $d$ and $2d$ | No |
| $d^2$ alone | Yes |
| $3d+1$ and $6d+2$ | No |
| $d^2$ and $d^2+d$ | Yes |

The only exceptions are lists of multiples of a single affine form. In every exceptional case we construct a list of divergent reciprocal sum where the ratio to $\sqrt d$ tends to zero at every listed step, even at entropy arbitrarily close to $\log 2$.

## What else follows

- The [two-step theorem](Joint.pdf) applies to any two nonproportional integer affine expressions in $d$ with positive slopes, at indices where the values are positive.
- [One nonlinear polynomial is enough](Single.pdf) gives a shorter proof for a single step $P(d)$ when $P$ is an integer polynomial of degree at least two with positive leading coefficient. For any positive nondecreasing $g$, the exact condition for $D_x(P(d))\le Cg(d)$ on $T$ at positive entropy is $\sum_{d\in T}g(d)^{-2}<\infty$. For squares and $g(d)=\sqrt d$, the bound is the fourth root of the actual step $d^2$.
- [Two polynomial steps](Polynomial.pdf) gives another proof for a pair without a common complex root, and gives a quantitative word count. For the steps $d,d+1$ through $X$, keeping any fixed entropy rate strictly between zero and $\log 2$ costs a square-root multiplier of order $\sqrt{\log(2X)}$.
- [Rounding near maximum entropy](HighEntropy.pdf) supplies the upper estimate at every such entropy rate. The constant may grow as the rate approaches $\log 2$.

The arguments use the [divisor criterion](https://devsingh05.github.io/math/progression-structures/overlap/Moving.pdf) and build on [Cinna Davis's entropy theorem](https://itsdavis.com/solved-conjectures/results/erdos-177-discrepancy/entropy/) and [Samuel Korsky's rounding argument](https://hexagonmath.org/pdf/2612.00414v1).

## What remains open

[Erdős problem 177](https://www.erdosproblems.com/177) asks at the endpoint whether even one infinite sequence can obey the square-root bound at every step. Such a sequence would have zero entropy. The new positive-entropy theorem therefore leaves the unrestricted problem open. The [general lower bound](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-6) stays at 1.25661 for arbitrarily large steps.

[Three separate arguments for zero entropy](Zero.md) address measurable sign rules over clocks, circle rotations and words built by substitution.

## Verification

These are research drafts. No external peer review. Lean checks the loss of a colour along walks, the successive choice of sides, the weighted tree estimate and the charge sum given the arithmetic hypotheses. It also checks parts of the polynomial, rounding and zero-entropy arguments. The counting of exceptional prime divisors, the spectral inputs and the complete theorems remain written proofs. [Verification and reproduction](Checks.md) lists each file and its scope.
