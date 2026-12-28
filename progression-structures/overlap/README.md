# What changes when every step goes up by one?

Dev Pratap Singh · 28 December 2026 · Research drafts for review

[Main proof](Moving.pdf) · [Finite words](FiniteLists.pdf) · [Distant observations](Distant.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/overlap/Overlap.zip) · [Try the fractions](https://devsingh05.github.io/math/results/progression-structures/#moving-steps)

Start with a line of plus and minus signs. Pick a step $d$ and read every $d$th sign. How far can one sign get ahead of the other? Let $D_x(d)$ be the largest absolute lead over all starting points and lengths, allowing infinity.

[Erdős problem 177](https://www.erdosproblems.com/177) asks, at the square-root endpoint, whether **one** infinite signing can keep $D_x(d)\le C\sqrt d$ at **every** step. That remains open. The [general lower bound](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-6) stays at 1.25661 for arbitrarily large steps.

## What the new proof changes

Suppose we require the bound only on a list of steps $S$. How many different words can satisfy it? Positive entropy means that for some $c>0$ there are at least $\exp(cN)$ different length-$N$ words in the family for every $N$. A list has divergent harmonic sum if adding up $1/d$ over the list gives infinity. This still allows very sparse lists.

The [main paper](Moving.pdf) constructs a list $S$ of divergent harmonic sum with a sharp change in behaviour.

| Steps tested | What happens to the number of words? |
| --- | --- |
| The original steps $d$ in $S$ | Exponential growth is possible even with $D_x(d)/\sqrt d$ tending to zero along the list. |
| Every step moved to $d+1$ | At most subexponential growth under any fixed square-root bound, even for words tested only internally. |
| Only some steps moved to $d+1$ | Exponential growth at a fixed square-root bound is possible exactly when the sum of $1/d$ over the moved steps is finite. |

The constant in the last row can depend on which steps moved. The same list works for every choice of moves. The second row leaves room for a single infinite signing or a family of zero entropy.

## Why a shift matters

At step 6 the fractions include $3/6$. At step 10 they include $5/10$. Both are the same point, $1/2$. A bound on a progression asks the Fourier spectrum to have little mass near each fraction on that step's grid. If many grids reuse one point, one reduction of mass can help many steps.

In the construction, replacing a prime in the numerator and denominator by another prime leaves a fraction unchanged. The proof arranges many such replacements at once. It then adapts [Samuel Korsky's rounding argument](https://hexagonmath.org/pdf/2612.00414v1) to turn the shared estimates into actual signs. The converse builds on [Cinna Davis's entropy theorem](https://itsdavis.com/solved-conjectures/results/erdos-177-discrepancy/entropy/) and the counting theorem of [Dimitris Koukoulopoulos, James Maynard and Daodao Yang](https://arxiv.org/abs/2404.14628).

Section 8 gives an exact test for the existence of a nonzero absolutely continuous spectral measure satisfying the second-moment inequalities. Its sign construction still loses a factor of order $\sqrt{1+\log(d/\varphi(d))}$. Section 9 gives a second pair of lists so close that even the ratios $\varphi(d)/d$ match asymptotically. Counting shared fractions across the lists is essential.

## How often can a signing beat the square root?

For large $d$ put $L(d)=\log\log\log d$. For one signing whose orbit closure has positive entropy, Section 6 determines the growth exponent of the harmonic sum of **all** steps satisfying

$$
D_x(d)\le c\sqrt d/L(d)^\gamma .
$$

For every $c>0$ and $0\le\gamma<1$, the sum up to $X$ grows as $L(X)^{2-2\gamma+o(1)}$. The same signing works throughout. At $\gamma=1$ the sum is finite for every signing with positive-entropy orbit closure.

Section 10 shows a different behaviour for neighbouring steps. If one asks for $D_x(d)\le C\sqrt d$ and $D_x(d+1)\le C\sqrt{d+1}$ together, saving even a fixed positive power of $L(d)$ on one side forces finite harmonic sum. The argument uses the fact that two different fractions competing for the same divisor cannot share certain large primes. This result also assumes positive entropy.

## Two companion proofs

[A finite word count](FiniteLists.pdf) turns the divisor test into an upper bound on the number of admissible words for an arbitrary finite list. [Recovering a sign from distant products](Distant.pdf) returns to the original all-step question. Any stationary process obeying the bound would allow recovery of each sign from distant observations, even with independent erasures and some wrong signs. The required distances can be enormous. The linear estimates also work with vectors, so recovery alone gives no contradiction.

## What was checked

The analytic arguments are written proofs for review. No external peer review. Lean checks 23 selected statements across nine files. [Divisors](lean/Divisors.lean), [Infinity](lean/Infinity.lean) and [Extension](lean/Extension.lean) check the finite optimization and passage to a countable list. [Exchange](lean/Exchange.lean) and [StageWeights](lean/StageWeights.lean) cover the prime exchange, measure comparison and width sums. [Obstruction](lean/Obstruction.lean) and [HarmonicProfile](lean/HarmonicProfile.lean) cover the normalized-counting implication and weighted summability estimates. [Patterns](lean/Patterns.lean) and [Neighbours](lean/Neighbours.lean) check parts of the two-form argument, including the determinant, exclusions and summation.

The external metric theorem, spectral arguments, analytic rounding, asymptotic prime estimates and full theorems have no complete Lean verification. The [band checks](checks/check_bands.py) use smaller omission counts and test 73,704 numerators and 28,588 exchanges. The [product checks](checks/Products.py) verify the interactive counts and two exact expansions of the predictor. These finite checks do not establish the asymptotic estimates.

Run the [reproduction script](checks/recheck.sh) from a built Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Use Python 3.10 or later with assertions enabled.

~~~sh
lake env sh /absolute/path/to/overlap/checks/recheck.sh
~~~

Compile each file in the source directory three times with pdfLaTeX. See the [checksums](SHA256SUMS) for the released files.
