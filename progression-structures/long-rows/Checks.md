# Checking the long-row results

[Main article](README.md) · [Complete package](https://devsingh05.github.io/math/progression-structures/long-rows/LongRows.zip) · [Checksums](SHA256SUMS)

The nine papers are written proofs for review. Lean checks 86 selected statements across 12 files. It does not certify the complete results. No external peer review has taken place.

## Length and entropy

- [Horizon](lean/Horizon.lean) checks the spacing of grid intersections, estimates on the mass of restricted coefficients and a common-vector comparison.
- [Price](lean/Price.lean) checks weighted bounds, the comparison of exponents and the integral giving the entropy score.

The probability coupling, control of rare events and construction using the earlier [entropy rounding proof](https://devsingh05.github.io/math/progression-structures/rigidity/EntropyPrice.pdf) require mathematical review.

## Reading one row

- [Masks](lean/Masks.lean) checks selected estimates on correlations, sampling, messages and boundary terms.
- [Transport](lean/Transport.lean) and [Chords](lean/Chords.lean) check parts of the determinant argument, including the integral comparison for chord lengths, the logarithmic inequality and the deduction for monic predictors.
- [Taper](lean/Taper.lean) and [Shorter](lean/Shorter.lean) check the polynomial identity, bounds away from roots, energy estimates and the finite differences used to control the ends.
- [Connected](lean/Connected.lean) and [DenseConnected](lean/DenseConnected.lean) check finite steps in the argument on correlation orders, the signs of power sums and comparisons on related lengths.

The distribution of the transported points, spectral estimates, the passage through growing scales, the removal of repeated sites in the cumulants and the asymptotic conclusions remain written arguments.

## Moving and omitting readings

- [Schedule](lean/Schedule.lean) checks complementary moves, the prefix difference, translation of a start, the block gain and finite averaging.
- [Omissions](lean/Omissions.lean) and [Repayment](lean/Repayment.lean) check parts of the thinning, truncation, counting and opposite-lead arguments.

The random choices and limiting probabilities require the written proofs. In the [finite example](checks/Choices.py), a schedule acts on one residue class modulo four among the 32 readings. Number its eight members from zero. For each three-bit vector, use the signs determined by even or odd parity of its bitwise intersection with these numbers. Test those eight patterns and their negatives. Each of the four residue classes gives 16 choices. The empty choice occurs four times, leaving 61 distinct sets of moves. The program checks all 6,561 possible ternary vectors on one class and verifies the exact energy identity for the eight patterns. [Output](logs/Choices.log)

## Reproduction

Use Python 3.10 or later with assertions enabled. For the Lean checks use a built Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

~~~sh
lake env sh /absolute/path/to/long-rows/checks/recheck.sh
python3 /absolute/path/to/long-rows/checks/Choices.py
~~~

The [script](checks/recheck.sh) uses a fresh directory and treats warnings as errors. The [audit](checks/audit.py) checks the reported declarations and axiom dependencies and rejects proof placeholders. [Individual logs](logs/)

Run pdfLaTeX three times per document in the [source directory](source/). Place the individual PDFs beside the article. To create a bookmarked reading copy with internal links, install PyMuPDF and specify a fresh destination.

~~~sh
python3 checks/collect.py /new/path/Reading.pdf
~~~
