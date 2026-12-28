# A lower bound for arithmetic progression discrepancy at large steps

Dev Pratap Singh · 28 December 2026 · Preprint v3

[Paper (PDF)](Chords.pdf) · [Web edition](https://devsingh05.github.io/math/results/progression-discrepancy/read/) · [LaTeX](Chords.tex) · [Checks](REPRODUCE.md) · [File hashes](SHA256SUMS)

## How large a lead is unavoidable?

Colour the nonnegative integers red and blue. Choose a starting point, read every $q$th integer, and stop whenever you like. Write $D(q)$ for the supremum of the lead of either colour, over all starting points and lengths at that step.

For every colouring there are arbitrarily large steps at which the lead exceeds $1.2565\sqrt q$. In particular,

$$
\limsup_{q\to\infty}\frac{D(q)}{\sqrt q}\ge \frac{2513}{2000}=1.2565 .
$$

Theorem 5 in Section 9 gives a finite version. For every sufficiently large $X$, a word of length $N\ge LX^2$ has more than $X^{1/4+10^{-14}}$ distinct steps $q\le X$ with that property. The witnessing progression has between $q$ and $Kq$ terms. Both $K$ and $L$ are absolute. A second conclusion gives a positive proportion of steps, lengths and starts under a uniform square-root bound.

Klaus Roth established the square-root scale. [Ivaj1's finite result](https://github.com/Ivaj1/erdos-177-discrepancy/blob/main/docs/finite.md) forces a ratio of at least three at some step through eleven. Here we require the steps to grow without bound. The square-root question in [Erdős problem 177](https://www.erdosproblems.com/177) is still open. Can a single colouring keep the ratio bounded at every step?

## Why keeping the same heights matters

Take every third term of a progression, once from each of the three possible starting positions. Each of these three progressions splits again into its even and odd terms. The first split and the second share three running sums. If we estimate them separately, we lose the information that they had to take the same values in both calculations.

For example, suppose each of the three sums lies in an interval, and rescale each interval to run from zero to one. If all three rescaled heights are within 0.02 of an endpoint, their sum must be within 0.06 of an integer. Conversely, a sum far from an integer forces some of the heights into the interior. Section 10 quantifies the saving and uses the same 22 heights at every cut in the comparison.

The [first edition](https://github.com/DevSingh05/math/tree/0e101bcfd14c286937bf26499a66a2f2e2cd617d/progression-discrepancy) gave $5/4$ by comparing pairs of lengths. The [second edition](https://github.com/DevSingh05/math/tree/884e7beb8c9688adc1825ad2de9e71dedc42db24/progression-discrepancy/v2) raised the bound to $1.2528$ by using the even and odd terms at the same cuts. Sections 9 to 11 give the third comparison.

## What can be changed at a single prime?

The new companion note [Changing a sign word at sparse sites](Editing.pdf) takes a different direction. Suppose a recurrent word has finite discrepancy at each step. One can change signs at increasingly distant sites to raise its maximum discrepancy at step 11 by ten. At steps 22, 33, 44 and 55 the increases are then exactly six, four, four and two. On every progression whose step is not a multiple of 11, the sum changes by at most four.

The new lead can extend an intact block that already attained the old maximum. The construction also works at infinitely many primes, with a bounded additive error. For any length limits fixed in advance, the changes can be placed so far apart that every progression within those limits sees at most two of them.

This is a statement about **changing the colouring**. It cannot force the original colouring to exceed its own bound. One consequence is that if a finite value of the limsup occurs, every larger finite value occurs as well.

## Verification

Two integer implementations checked 57,625,176 directed edges each. The geometric calculation covers 292 parameter vertices, 2,818 planar vertices and 366,730 ordered triples before grouping equal sums. A second calculation reconstructs the coefficients at all 35 indices. The [Lean reports](reports/ThirdAudit.log) cover selected inequalities, the combination of the 30 rows, the numerical margin and parts of the sparse construction. The entire theorem has no end-to-end formalization. The [verification guide](REPRODUCE.md) separates the written arguments and computations.

The [periodic example](https://devsingh05.github.io/math/results/progression-discrepancy/#experiment) and the [note on repayment at all multiples](https://devsingh05.github.io/math/progression-discrepancy/v2/Repayment.pdf) explore why extending a large lead is difficult. The [earlier counting paper](https://devsingh05.github.io/math/results/erdos-177/) concerns a separate question about the number of words that meet a uniform bound.
