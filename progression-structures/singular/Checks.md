# Checking the six singular-spectrum papers

[Overview](README.md) · [Combined PDF](https://devsingh05.github.io/math/progression-structures/singular/Singular.pdf) · [Download the archive](https://devsingh05.github.io/math/progression-structures/singular/Singular.zip) · [Checksums](SHA256SUMS)

Twelve modules include 142 selected statements checked in Lean. The full theorems still require mathematical review. The distinction is particularly important for the measure arguments and the two substitution proofs.

## The finite signing

[Example](lean/Example.lean) has thirteen checks. Its explicit formula gives the sign at site $i$ by taking $(-1)$ to the sum of the integer parts of $i/2,i/16,i/384,i/18432$. The four divisors are the successive half-lengths. Each negative half flips the sign from the preceding level. Since each half-length divides every later half-length with even quotient, taking a remainder at a later level preserves the earlier parities.

The Lean kernel evaluates the sums starting at 20 and 9,358. It also checks that a chain of 150 starts exists between them, with scores from 0 through 298 in steps of two. The [independent script](checks/Examples.py) compares the formula with all 36,864 recursively generated signs. It checks every score in the three online examples, identifies the last visits and verifies the finite maxima by scanning every residue. The [output](logs/Examples.log) records the actual sites.

## Returns and spectral tests

- [Resets](lean/Resets.lean) has 23 checks of finite entropy, scale, overlap and clipping estimates. [Harmonic](lean/Harmonic.lean) has twelve checks including the partial summation, separate budgets and transfer to scores.
- [SelfProduct](lean/SelfProduct.lean) has twelve checks on estimates in the product comparison. The decomposition of measures, fourth moments and stationary joinings are written arguments.
- [Forced](lean/Forced.lean) has thirteen checks including the height and chain calculations. [AllAngles](lean/AllAngles.lean) adds eleven checks of estimates used in the rotation argument. Compact groups, spectral limits and smooth matrix estimates are treated in the papers.

## Substitutions

- [Images](lean/Images.lean) has five checks on the rank of a restricted map, stabilization, propagation of a fixed generating space and the exterior-power kernel.
- [Tria](lean/Tria.lean) checks twenty statements including cyclic row selection, scalar reduction, the leading equation and triangularization given the scalar solvability input. [Drift](lean/Drift.lean) checks eight finite steps including persistence and growing divisibility.
- [Gauge](lean/Gauge.lean) has sixteen checks including the companion matrix, rank of the invariant columns and the change of basis by blocks.
- [Scales](lean/Scales.lean) checks seven separation and valuation calculations. [Tail](lean/Tail.lean) checks two statements giving a common starting level for a family of eventual linear or quadratic equations in a fixed finite dimension.

The analytic construction of the series fields, passage to a rational description, estimates at prime grids, earlier cited inputs and connections between the verified steps are written proofs.

## Reproduction

In the extracted directory, run the following commands with Python 3 and assertions enabled.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/Examples.py
~~~

From a built Mathlib project using Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, run the checking script with its absolute path.

~~~sh
lake env sh /absolute/path/to/singular/checks/recheck.sh
~~~

The script compiles the modules with warnings treated as errors in a new directory. The [audit](checks/audit.py) compares each named declaration with its axiom report and rejects proof placeholders. The original reports are in the logs directory.

Compile each TeX source with pdfLaTeX three times. With PyMuPDF installed, run the following command from the collection directory to combine the PDFs, add bookmarks and check links within the collection. Choose a fresh output path.

~~~sh
python3 checks/collect.py /path/to/new-copy.pdf
~~~
