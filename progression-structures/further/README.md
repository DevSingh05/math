# Longer blocks and the eight-letter cutoff

Dev Pratap Singh · 28 December 2026 · Supplement to [Signs on arithmetic progressions](https://devsingh05.github.io/math/results/progression-structures/)

Four notes extend the [first collection](https://devsingh05.github.io/math/progression-structures/Collected.pdf). The general multiplier in the [fourth edition of the large-step paper](https://devsingh05.github.io/math/progression-discrepancy/v4/Chords.pdf) is now 1.25661. Whether it must be unbounded is open.

## Moving the cut

[Arithmetic progressions with freely chosen block offsets](Linear.pdf) compares two ways to sample a sum of $m$ consecutive signs in a row of step $d$. One uses every possible start. The other divides each row into disjoint blocks and lets you choose the starting offset in every row separately. The choices can depend on the signs.

[A comparison up to nearly quadratic block lengths](Near.pdf) lets $d$ range through $X$ and the block length through $M$, with $X\le M=o(X^2)$. The finite word has length $H\ge XM^2$ and must obey a fixed square-root bound through step $X$. For almost all pairs of parameters, the two distributions of sums divided by $\sqrt X$ become close in the metric of the paper, even for the best offsets. There may be exceptional pairs.

For linear lengths a shorter word suffices. If $H\ge L_0 X^2\log^2(2X)$ with $L_0$ sufficiently large, a positive proportion of the steps admit a positive proportion of lengths for which every offset choice leaves a positive proportion of the disjoint blocks with absolute sum above $1.2566\sqrt d$. This deduction assumes the finite-word cap and uses the stronger general multiplier in Theorem 6 of the fourth edition.

[A finite choice of scales](Runs.pdf) gives a single probability on finitely many intervals of exponents that works for every sufficiently long capped word. The selection can be made before seeing the signs. A second result compares the full matrices of pair correlations for arbitrary block lengths at the specified steps. Its trace norm bound still permits a single direction with a large error.

## Unequal replacements

[The eight-letter argument](Eight.pdf) treats every primitive substitution on a three-letter alphabet in which each replacement has size at most eight and at least one has size strictly below eight. Arbitrary nonempty sign words can be used to code the letters. The normalized discrepancy is unbounded for every covered signing. The case in which all three images have exactly eight letters remains open here.

Three growth-rate cases need additional finite checks. The last one leaves 32 candidates. The swap argument rules out six. The first coefficients of a rational function rule out 24 more, and a gap in the allowed exponents eliminates the final two.

## Checking this supplement

The [C++ program](checks/Screen.cpp) uses unsigned 128-bit integers. The [Python wrapper](checks/CheckIrrational.py) checks the counts at each stage and rejects missing or duplicate output. A [separate computation](checks/CheckGerm.py) checks the 24 short expansions directly from words. The [stage counts](logs/CheckIrrational.log) and [expansion report](logs/CheckGerm.log) are included.

In a built Mathlib environment at revision `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1, Python 3.10 or later and a C++17 compiler, run

~~~sh
lake env sh /absolute/path/to/further/checks/recheck.sh
~~~

The four modules in [the Lean folder](lean/) check 13 selected finite statements, including the estimates for doubling a window and the final exponent gap. They do not verify the entire analytic argument or the enumeration. The notes have had separate proof checks and no external peer review.
