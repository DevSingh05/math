# What happens when entropy is zero?

Dev Pratap Singh · 28 December 2026 · Research proofs for review

[Back to the two-step theorem](README.md) · [Verification](Checks.md)

The [two-step proof](Joint.pdf) needs exponentially many words. A single signing could have a very small collection of different blocks. These three notes study such possibilities directly. None excludes every zero-entropy signing.

## A clock and a moving point

Imagine a clock that tells you the time modulo 2, 4, 8 and so on. At each tick, use the whole clock reading $z$ to choose an integer $m(z)$ and a shift $\gamma(z)$. Move two circular coordinates by

$$
(x,y)\longmapsto (x+\alpha,\ y+m(z)x+\gamma(z))\pmod 1.
$$

Read a sign using any fixed measurable rule of the clock and the two coordinates. There is no bound on the integers used in the updates. Initialize the clock and the two circles independently with their uniform distributions.

[Permuted Fourier coordinates](Labels.pdf) proves a strong form of separation. For almost every starting point, every length-$N$ word meeting the square-root bound with fixed constant $C$ disagrees with the generated signs in $N/2+o(N)$ positions. The error is uniform in the competing word. In particular this construction almost surely fails the square-root bound.

The result extends to measurable choices of affine automorphisms of compact metrizable groups. The clock can use any increasing sequence of moduli dividing each other, provided only finitely many different primes occur. The proof studies what happens when one Fourier coordinate returns to its original class. On a sufficiently uniform part of the clock, one return forces a whole subgroup of returns. Neither that behaviour nor the absence of returns can supply the continuous spectral component that the signing would need.

This distinction between almost every orbit and a prescribed orbit matters. A measurable rule can be changed on a countable orbit without affecting its probability law.

## An irrational rotation

[A clock and a circle](Skew.pdf) lets the clock control compact group translations. There is also an irrational rotation and a further circle coordinate, with an integer winding and a periodic perturbation whose derivative has bounded variation. The theorem allows any invariant probability. Even allowing a polynomial phase of any fixed degree does not restore correlation with the competing words. For continuous update and observation maps the conclusion is uniform over starting points.

Both arguments use the finite-prime theorem in [Section 19 of the counting paper](https://devsingh05.github.io/math/results/erdos-177/), including the earlier approach of Cinna Davis.

## Substitutions on any finite alphabet

[Integrating signs at every order](Towers.pdf) starts with the weaker assumption that every step has some finite discrepancy bound, with no restriction on the growth of those bounds.

For a minimal system, each sign can then be written as the difference of two integer heights a step apart. A height is local if one can determine it by reading a finite window. The question is whether this procedure can be repeated at every order. If it fails, a group of local integer functions defined in the paper must contain a copy of the additive rationals after taking a quotient. Moreover the reading windows for heights at prime multiples are subject to a strong arithmetic restriction.

For a growing primitive substitution on any finite alphabet, with arbitrary nonempty sign strings assigned to the letters, the differences can be repeated at every order if all steps have finite discrepancy. This forces the spectral mass within distance $u$ of each fixed rational to be at most $\exp(-c\log^2(1/u))$ for small $u$, with $c>0$ depending on the system and rational.

The proof gives a [decision procedure](checks/StepTest.py) for a **fixed** step. For a fixed rule the number of operations is polynomial in the numerical value of the step. In the three-letter example of Section 7 the first step is bounded, while steps 2, 3 and 4 each have unbounded sums. Deciding one step does not decide a uniform bound over infinitely many steps.

These are necessary conditions and exclusions for specified classes. The question of one unrestricted signing in [Erdős problem 177](https://www.erdosproblems.com/177) remains open.
