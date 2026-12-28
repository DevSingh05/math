# A lower bound for arithmetic progression discrepancy at large steps

Dev Pratap Singh · 28 December 2026 · Fourth edition

[Paper](Chords.pdf) · [Web edition](https://devsingh05.github.io/math/results/progression-discrepancy/read/) · [Verification](REPRODUCE.md) · [Earlier editions](https://devsingh05.github.io/math/results/progression-discrepancy/#history)

## What must happen far out in every colouring?

Colour the nonnegative integers red and blue. Start at any integer, read every $q$th number and count the lead of one colour over the other. Let $D(q)$ be the supremum of the absolute lead, over all starting positions and all finite lengths.

Every colouring satisfies

$$
    \limsup_{q\to\infty}\frac{D(q)}{\sqrt q}\ge 1.25661.
$$

For arbitrarily large steps $q$, one progression has a lead exceeding $1.25661\sqrt q$ and contains between $q$ and $Kq$ terms, for an absolute constant $K$. Theorem 6 also retains the finite step count and the positive-density statement of Theorem 1. Whether the ratio must be unbounded remains open.

## Why the number changed

In the third edition, the two calculations on continued fractions verified a logarithmic coefficient of 6.848. Finer units let both calculations verify 6.84825 on the same graph. The other gain comes from comparing the height of a walk with its lowest point. Only the times very close to that minimum need the larger error allowance. That gives a sharper estimate on steps without a large sum.

Section 12 combines the two changes. The [exact comparison](reports/Margin.log) leaves a margin above one part in four million. The [Lean files](lean/) check specific implications and inequalities, including the margin. The full theorem uses written proofs and separately executed graph computations. No external peer review is claimed.

The [third edition](https://github.com/DevSingh05/math/tree/3ad1db3f4d61e134f120657d0c1b683253209a70/progression-discrepancy/v3) includes the associated construction that changes signs at selected primes. The [research collection](https://devsingh05.github.io/math/results/progression-structures/) studies disjoint blocks, substitutions and rounding.
