# Checking the six papers on periodic information

[Overview](README.md) · [Combined PDF](https://devsingh05.github.io/math/progression-structures/clock/Phase.pdf) · [Source archive](https://devsingh05.github.io/math/progression-structures/clock/Phase.zip) · [Checksums](SHA256SUMS)

Ten Lean modules contain 148 selected statements. Separate reviews examined the arguments about conditional laws, the roundings, the clock construction, the variance estimate, the recovery of signs from heights and the moving-row experiment. There has been no external peer review. The complete proofs remain research drafts.

## Formal scope

- [Band](lean/Band.lean) has 15 checks on finite estimates in the rounding, collision counts, moment bounds and the sum over prime steps.
- [Lift](lean/Lift.lean) has 20 on reading a signed product of words along one progression. It verifies the splitting, the multiplier step and cancellation in opposite halves. [Marked](lean/Marked.lean) has seven on the disjoint denominators, including the exact totient mass.
- [Overlap](lean/Overlap.lean) has 21 checks on intersecting grids, repeated rational centres and the weighted count of discarded positions. [Gram](lean/Gram.lean) has 12 on weighted sums of rank-one operators and the comparison for two different lists of steps.
- [Balance](lean/Balance.lean) has eight checks on selecting a band and obtaining positive fractions in both directions. [NearPairs](lean/NearPairs.lean) has 15 on collisions between distinct prime steps and on the deterministic score estimates. The extension to a rectangle of steps uses an additional written gcd estimate.
- [MovingRows](lean/MovingRows.lean) has 17 checks on the finite information and prediction estimates. [Readout](lean/Readout.lean) has 22 on the height records and their recovery bounds. [Unrelated](lean/Unrelated.lean) has 11 on the arithmetic of competing steps, coefficient budgets and errors.

The analytic rounding, construction of the infinite process, use of earlier results, spectral and ergodic theory, Fourier integrals, probability limits and assembly of the proofs are outside the complete scope of these checks.

## Finite example

The [example script](checks/Clock.py) calculates the simultaneous distribution of the three row scores for all 210 phases and eight multipliers. Each unseen fair sign contributes a vector of three integers, taking account of any repeated visits to the same sign. Starting with mass one at zero, add and subtract each vector in turn, keeping integer counts. The script checks total mass, symmetry and each second moment. It records the exact probability of having one score at least +4 and another at most −4.

For example, at phase 2 with multiplier 1 this probability is 9/128. The outcome depends on which readings are linked, even though every individual reading is fair. See the [recorded counts](logs/Clock.log) and [interactive example](https://devsingh05.github.io/math/results/progression-structures/#one-clock).

## Reproduction

In the extracted directory, run the following commands with Python 3 and assertions enabled.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/Clock.py
~~~

From a built Mathlib project using Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, run the checking script with its absolute path.

~~~sh
lake env sh /absolute/path/to/clock/checks/recheck.sh
~~~

The script compiles the modules with warnings treated as errors in a new directory. The [audit](checks/audit.py) compares each named declaration with its axiom report and rejects proof placeholders. The original reports are in the logs directory.

Compile each TeX source with pdfLaTeX three times. With PyMuPDF installed, run the following command from the collection directory to combine the PDFs, add bookmarks and check links within the collection. Choose a fresh output path.

~~~sh
python3 checks/collect.py /path/to/new-copy.pdf
~~~
