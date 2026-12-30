# Many peaks in the ranks of permutation pattern intervals

Dev Pratap Singh · 30 December 2026

A permutation contains another if some subsequence has the same relative order. Count each distinct permutation between two fixed endpoints once, grouped by its length.

For every fixed factor greater than one and every sufficiently large upper length, we construct an interval with at least a constant times the square root of that length in high ranks. Between successive high ranks lies a low rank. Even the smallest selected high rank exceeds the largest selected low rank by the prescribed factor. Both endpoints are separable and have no decreasing subsequence of length five.

## A short example

Form the bottom by putting decreasing blocks of the indicated sizes in increasing order. Use six singletons, a pair and seven singletons. The second permutation uses seven repetitions of a singleton and a pair, then one last pair. To form the top, place the bottom above and to the left of the second permutation.

The interval has 40,106 elements. At lengths 29, 30 and 31 its counts are 3,662, 3,659 and 3,685. Thus the minimum upper length for a failure of unimodality is at most 38. We do not claim minimality.

The first counterexample is due to [aadrianvv](https://itsdavis.com/solved-conjectures/results/mcnamara-steingrimsson-rank-unimodality/proof/). [Farilyaz](https://itsdavis.com/solved-conjectures/results/mcnamara-steingrimsson-rank-unimodality/smaller_witness/) gave a top of length 372. The paper adapts their counting argument. The question about principal downsets is separate.

## Verification

Run the following from this directory with Python 3.10 or later. No packages are needed.

    python3 check.py

The program starts from the top and deletes one entry at a time. Removing either member of an adjacent pair of consecutive values gives the same permutation after renumbering. A set removes all remaining duplicates. An inversion can serve as the doubled layer exactly when it has a smaller increasing subsequence of length six before it and a larger increasing subsequence of length seven after it. Keeping the smallest possible last entry for each increasing length tests these conditions.

For the coefficient calculation use Lean 4.34.1 in a Mathlib checkout at revision d13f23b723b8a846827a245b89c10fc7d3f11612. From that checkout run

    lake env lean /path/to/Ranks.lean

The declarations IntervalRanks.expansion, IntervalRanks.threeRanks and IntervalRanks.strictDip check the polynomial expansion, its three coefficients and their inequalities. They use only propext, Classical.choice and Quot.sound. The combinatorial interpretation and the asymptotic results are proved in the paper.

The source Ranks.tex builds with three passes of pdfLaTeX. The final numbered section also gives uniform and Cantor limits for the normalized rank.
