# A lower bound for arithmetic progression discrepancy at large steps

Dev Pratap Singh · 28 December 2026 · Preprint v2

[Paper (PDF)](Chords.pdf) · [Web edition](https://devsingh05.github.io/math/results/progression-discrepancy/read/) · [LaTeX](Chords.tex) · [Verification guide](REPRODUCE.md) · [File hashes](SHA256SUMS)

## A lead that has to appear at large steps

Colour the nonnegative integers red and blue. Start anywhere, read every $q$th integer, and stop whenever you like. Let $D(q)$ be the supremum of the lead of either colour, over all starts and lengths at that step.

For every colouring there are arbitrarily large steps at which the lead exceeds $1.2528\sqrt q$. In particular,

$$
\limsup_{q\to\infty}\frac{D(q)}{\sqrt q}\ge\frac{783}{625}=1.2528 .
$$

Theorem 4 in Section 8 gives a finite version. For all sufficiently large $X$, every word of length $N\ge LX^2$ has more than $X^{1/4+10^{-14}}$ different steps $q\le X$ with such a lead. Each witness reads between $q$ and $Kq$ terms, for absolute constants $K,L$. Under a uniform square-root bound the theorem gives a positive proportion of steps, lengths and starts.

The question of [Erdős](https://www.erdosproblems.com/177) at the square-root scale remains open. Does one colouring keep $D(q)/\sqrt q$ bounded for all $q$?

## Why the second edition gains something

The [first edition](https://github.com/DevSingh05/math/tree/0e101bcfd14c286937bf26499a66a2f2e2cd617d/progression-discrepancy) gave $5/4$. Its argument compares consecutive blocks of sixteen pairs of lengths. To see what the revision adds, split a progression into its even and odd terms. Now measure all three sums at the same cuts.

Suppose the even terms contribute $+3$ and $+1$ on successive blocks, while the odd terms contribute $-1$ and $-3$. Each part favours the same colour twice. The combined sums, $+2$ and $-2$, cancel. The three products of consecutive gains are $3,3,-4$. Keeping the negative product in the comparison gives a tighter estimate. Section 8 makes this work for all the configurations in the proof.

Klaus Roth established the square-root scale. The [finite bound of Ivaj1](https://github.com/Ivaj1/erdos-177-discrepancy/blob/main/docs/finite.md) gives a ratio of at least three at some step through eleven. Requiring arbitrarily large steps is a different constraint. The [earlier counting paper](https://devsingh05.github.io/math/results/erdos-177/) studies how many words could satisfy a uniform bound.

## What happens to the repayment?

The [periodic example](https://devsingh05.github.io/math/results/progression-discrepancy/#experiment) lets a lead of six grow to eight and then ten. Ten is the exact maximum at step two. The word repeats and fails at its period.

The new note [Repayment on all multiples](Repayment.pdf) goes further. For a target step $d$ that is a power of two, it constructs a single infinite word with prescribed range $H$ at that step. The absolute discrepancy is finite at every step. Splitting the original walk among $q$ residue classes gives the lower bound $D(qd)\ge H/q$. The construction stays within an error depending on $q$ and the choice of error function, independently of $H$. This applies to every multiple simultaneously.

If a square-root bounded word exists, the construction gives an error of order $\sqrt q$ on the multiples. Section 7 gives a second construction with logarithmic loss on the nonmultiples. Increasing $H$ changes the word. These arguments do not force an unbounded ratio in a single colouring.

The [first extension argument](https://devsingh05.github.io/math/progression-discrepancy/Beyond.pdf) uses the separate conditional multiplier of 1.24. It still chooses the step after the number of additional positive signs has been fixed.

## Checking the result

Two graph calculations independently checked [34,744,464](reports/Interlaced-graph.log) and [37,918,008](reports/InterlacedReverse-graph.log) directed edges. Two rational calculations check the allocations and the new inequalities. The [Lean audit](reports/InterlaceAudit.log) includes the finite configurations, the 4,242 ordered triples, the common-time comparison and the numerical margin. The main theorem still relies on written arguments, including the spectral transfer, geometric reductions, continued fractions and the asymptotic counts.

[Read the verification guide](REPRODUCE.md) for the exact dependencies, checks and remaining limits.
