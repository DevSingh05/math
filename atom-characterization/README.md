# K-triviality and the atoms of derivative measures

Dev Pratap Singh · 1 January 2027

[Paper](Criterion.pdf) · [TeX](Criterion.tex) · [Lean sources](lean) · [Axiom reports](lean/axioms.txt)

An open set is enumerated a piece at a time. How much of the remaining mass can keep gathering near a single sequence? Measure the mass in each binary cylinder against the error in approximating a random left-c.e. real. This gives a derivative measure for each open set.

## Exact criterion

Fix any oracle $B$. Use $B$ for the enumerations and the benchmark randomness. A point is an atom of at least one such measure if and only if both of these conditions hold.

1. It is Martin-Löf random relative to $B$.
2. With the jump $B'$ available, each prefix costs at most a fixed number of extra bits to describe beyond the complexity of its length.

The second condition is K-triviality relative to the jump. The [previous bounds](https://devsingh05.github.io/math/results/late-law-spectrum/) gave sufficiency for random points computable in the jump. Every cylinder contains points beyond that class which still satisfy the two conditions. The open set may depend on the point.

**Theorem 2** replaces a convergent approximation by predictions that receive a fixed positive share of the remaining weight at every precision. It also gives one nonatomic probability on tables of description lengths. Given the jump and a table drawn under this probability, the chance of computing a specified sequence is one for each relative K-trivial and zero for every other sequence. This statement has no randomness requirement on the specified sequence.

**Theorem 8** uses only the prefix-free complexities of finite words relative to the original oracle. Compare the weight of long extensions of a prefix with the total weight of long words. Penalizing extensions with a compressible prefix detects exactly the atoms. Leaving out the penalty detects all relative K-trivials.

**Corollary 9** applies to the normalized conserved scalar for [late Newtonian explosions](https://devsingh05.github.io/math/results/late-newtonian-explosions/). It assumes the programmable delays of Section 3.1 there. The base is the ordinary halting problem, and the complexity oracle is the second jump. The masses are positive, computable and sum to one. There are at least six bodies in dimension two or three, gravitational constant one and independent standard normal launch coordinates. A scalar level may have positive probability without a single launch having positive probability.

## Formal scope

* [MedianCode.atom](lean/MedianApply.lean) derives positive singleton mass for a member of the constructed family and for a dominating measure. Its inputs include dyadic stages, convergent oracle tapes, the stage Kraft bound, eventual reproduction of true descriptions, two error-ratio laws, the word mass inequality, search and coding capabilities, test avoidance, fair cylinder masses and absolute continuity.
* [Tables](lean/Tables.lean), [MedianCode](lean/MedianCode.lean) and [Tight](lean/Tight.lean) use the table law to bound short descriptions and to produce infinitely many accurate rows. [WordBound](lean/WordBound.lean), [Lists](lean/Lists.lean) and [Criterion](lean/Criterion.lean) show how a finite certificate search recovers each target. The additive constant of the target enters the list width.
* [Functional](lean/Functional.lean), [Realize](lean/Realize.lean) and [Success](lean/Success.lean) obtain a common successful machine, transfer a positive probability to finite forecasts and capture their weight by disjoint allocation. The finite-use machine model records persistence in time and dependence on finite oracle prefixes.
* [UpperCode.atom_upper](lean/UpperCode.lean) derives a single additive bound for every prefix from a normalized atom. It uses the stage shares, the cylinder limit law, coverage by true oracle program records, pointwise Kraft bounds on records, avoidance of the indicated test and coding of the interval requests. Here programs can specify a length and a threshold. For each fixed threshold the extra description cost is constant. [Exclusion](lean/Exclusion.lean) excludes an atom on a test intersection from the aggregate error limits.
* [KTail](lean/KTail.lean) checks the decreasing limit and the reduction of a positive penalized score to long extensions of bounded deficiency. [Comparison](lean/Comparison.lean) checks comparison estimates given coding and delay bounds.

The seven modules Dyadic, Prefix, Disjoint, Realization, Exclusion, Crossing and GeneralCover use the [earlier allocation and interval proofs](https://github.com/DevSingh05/math/tree/66261496bf0662a85457a41e0acc6f735eae0f6d/late-law-spectrum/lean). The formal interval integral for the upper direction has finitely many labels per record. The paper proves the countable-label version as well.

The effective implementations of the oracle machines and tests, the external results on ratios, randomness and prefix-free coding, the assembly of the equivalences, the nonatomicity argument and the application to gravity are written mathematics. The audit covers 173 theorems including auxiliary lemmas. Its permitted axioms are propext, Classical.choice and Quot.sound.

## Reproduction

In a fresh extraction, use Python 3.10 or newer, latexmk and Lean 4.34.1 with the included manifest pinning Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Criterion.tex)
    cd lean
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    sh check.sh > local-report.txt
    python3 -B audit.py local-report.txt

The proof script treats warnings as errors and writes to a new directory called proof-build. Pass a new relative directory name for a further run. The exact arithmetic tests cover 364 prefix-free machines, 17,576 triples of weighted tables, 2,430 moving-interval scans and 10,240 allocation runs. They include exact ties and partially successful predictions. They do not test the infinite equivalences or randomness.
