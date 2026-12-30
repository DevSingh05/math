# Checking the four papers on prescribed scores

[Overview](README.md) · [Combined PDF](https://devsingh05.github.io/math/progression-structures/cascade/Cascade.pdf) · [Archive](https://devsingh05.github.io/math/progression-structures/cascade/Cascade.zip) · [Checksums](SHA256SUMS)

Eleven Lean modules contain 100 selected statements. Each passed with warnings treated as errors. The audit allows only propositional extensionality, classical choice and quotient soundness. The complete theorems are written arguments. Separate reviews checked the new arguments, including the choice of reserved pairs, the return modulo powers of two, the transfer to primes and the clock joinings. There has been no external peer review.

## What the checks cover

- [Rows](lean/Rows.lean) has 12 checks on the entropy inequalities, the two-step calculation, the three-step exponent comparison and a finite sumset bound. [Purity](lean/Purity.lean) adds three checks on frequency multiplicity and the entropy threshold count.
- [Plant](lean/Plant.lean) has 13 checks on residue sums and repetition on intact progressions. It also gives an alternative way to detect a nonzero row using a root of unity. [Reserve](lean/Reserve.lean) has 15 checks, including both bounds on the number of bad orientations in the construction. [Same](lean/Same.lean) has five checks for passing from an old score to the new common length.
- [Masks](lean/Masks.lean) has eight checks on ordering and divisibility of terms, including exclusion of an isolated lowest coefficient under the stated separation hypotheses. [Return](lean/Return.lean) has four checks proving the return along an arithmetic subsequence and the contradiction for a sum of odd powers with an eventually nonzero value. [Balance](lean/Balance.lean) has ten checks on the explicit length matrix, the odd-index congruence and the exact cancellation with rates 4 and 2.
- [Rereading](lean/Rereading.lean) has nine checks on clock counts, phase separation and the sum after the change of index.
- [Bridge](lean/Bridge.lean) has nine checks on polynomial interpolation and cancellation for the modulo-four records. [Scales](lean/Scales.lean) has twelve on the corresponding complex polynomial argument for exact integer records.

The construction of the infinite word, entropy and probability estimates, formal series and their rational recovery, Fourier and prime estimates, spectral disjointness, the record count, and deductions joining these ingredients are outside these formal checks.

## Finite examples

The [example script](checks/Examples.py) constructs each physical word before reading its progression. It checks 84 cases, 17,556 window scores and all 630 marked starts. Every mark is the last visit to its score, and the score stays higher through the next mark. The script also checks 4,494 reductions of opposite pairs, a balanced extension from eight to 128 signs and 80 levels of the two length examples. See the [recorded results](logs/Examples.log) and [interactive example](https://devsingh05.github.io/math/results/progression-structures/#choose-a-score).

## Reproduction

In the extracted directory, run the following commands with Python 3 and assertions enabled.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/Examples.py
~~~

From a built Mathlib project using Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, run the checking script with its absolute path.

~~~sh
lake env sh /absolute/path/to/cascade/checks/recheck.sh
~~~

The script compiles the modules with warnings treated as errors in a new directory. The [audit](checks/audit.py) compares each named declaration with its axiom report and rejects proof placeholders. The original reports are in the logs directory.

Compile each TeX source with pdfLaTeX three times. With PyMuPDF installed, run the following command from the collection directory to combine the PDFs, add bookmarks and check links within the collection. Choose a fresh output path.

~~~sh
python3 checks/collect.py /path/to/new-copy.pdf
~~~
