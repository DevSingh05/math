# How often can neighbouring steps both have small discrepancy?

Dev Pratap Singh · 28 December 2026 · Research draft for review

[Full proof](Steps.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/adjacent/Adjacent.zip) · [Earlier divisor criterion](https://devsingh05.github.io/math/progression-structures/overlap/Moving.pdf)

Take one infinite signing. Let $D_x(d)$ measure the greatest lead of either sign on a finite progression of step $d$. Mark every $d$ where both

$$
D_x(d)\le C\sqrt d,\qquad D_x(d+1)\le C\sqrt{d+1}.
$$

How much can the reciprocals of the marked indices add up to?

## The bound

Suppose the orbit closure of the signing has positive entropy. In concrete terms, for some $c>0$ the signing contains at least $\exp(cN)$ different contiguous words of every length $N$. Let $T$ be the marked indices. Put

$$
W(X)=\log(2+\log^* X),
$$

where $\log^* X$ counts how many natural logarithms it takes to get down to 2 or less. The proof gives

$$
\sum_{d\in T}\frac{1}{d\,W(d)^2}<\infty,\qquad
\sum_{\substack{d\in T\\d\le X}}\frac1d=o(W(X)^2).
$$

This upper estimate grows more slowly than any positive power of any fixed number of iterated logarithms. If both bounds are improved by dividing by $W(d)$, the ordinary sum of reciprocals converges. The same proof works for any two integer affine expressions with positive slopes that are not proportional.

## What changed in the proof

The earlier paper splits the relevant primes once. Its loss involves five logarithms. Here the number of splits grows with the size of the steps. At each split we try to assign a divisor to one step without any other step claiming it on the same side.

The difficult case is a pair of competing steps whose ratio has a small denominator. The proof uses a competitor's primes to get information about the other side of the pair. After this comparison, at most one small denominator per level still needs to be avoided for any given index. Paying for those exceptions gives the factor $W$.

A further result identifies where any remaining difficulty must occur. For every fixed number of neighbours, the indices with at most that many nearby ratios of small denominator on both sides have finite harmonic sum.

The last section tests the method against a deliberately chosen list. For that list the rule picks the first step of every pair, and almost the entire loss is unavoidable once that choice is made. Switching to the second step retains at least half the mass in every case. This shows exactly which decision needs a new idea.

The proof does not show that the ordinary sum of reciprocals converges under just the two square-root bounds. More importantly, the entire argument requires positive entropy. A hypothetical signing with the square-root bound at every step would have zero entropy by [Cinna Davis's theorem](https://itsdavis.com/solved-conjectures/results/erdos-177-discrepancy/entropy/). The unrestricted question remains open.

## Checks

[Allocation.lean](lean/Allocation.lean) checks the transfer identity, the small-ratio comparison and descent through arbitrarily many levels given the size tests and rejection rules. The [log](logs/Allocation.log) records the axiom checks. [Terminal.lean](lean/Terminal.lean) and its [log](logs/Terminal.log) cover two finite sums in the final example. The probability estimates, spectral input, prime counting and full proof are written arguments. No external peer review.

Run the following from a built Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

~~~sh
lake env lean -DwarningAsError=true /absolute/path/to/lean/Allocation.lean
lake env lean -DwarningAsError=true /absolute/path/to/lean/Terminal.lean
~~~

Compile [the source](source/Steps.tex) three times with pdfLaTeX. The [checksums](SHA256SUMS) cover the distributed files.
