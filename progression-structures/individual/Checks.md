# Checking the arguments for individual signings

[Main note](README.md) · [Complete source and checks](https://devsingh05.github.io/math/progression-structures/individual/Individual.zip) · [Checksums](SHA256SUMS)

The collection contains eight written proofs for review. There has been no external peer review. Lean checks 53 selected statements across 11 files. It does not certify the complete theorems.

## Gaussian observations

- [Selected](lean/Selected.lean) and [FareyTest](lean/FareyTest.lean) check the rotation comparison, subcell variance and parts of the arithmetic estimates.
- [Separation](lean/Separation.lean) checks the bounded-gap argument given the limiting correlation inequality.
- [Crossing](lean/Crossing.lean) checks the interval produced by a crossing, the probability calculation and numerical exponent margins.
- [Paths](lean/Paths.lean) checks the simultaneous scales and fractional moment estimates.

The Hermite representation, the local limit estimate, the spectral approximation, compactness and the construction of continuous conditional paths are written arguments.

## Substitutions and changing rules

- [Critical](lean/Critical.lean) checks a cyclic linear dependence, the contradiction to isolating one atom, a mass comparison and the finite estimate for counting large intervals.
- [Cycles](lean/Cycles.lean) checks parity, divisibility, an exact recurrence and the effect of moving cuts.
- [FinitePrime](lean/FinitePrime.lean) and [Scales](lean/Scales.lean) check parts of the argument changing the prime factors and reducing real scales to integer ratios.
- [Dyadic](lean/Dyadic.lean) and [Recenter](lean/Recenter.lean) check algebra of the fractional transformations, the rank comparison, separation, the change of coordinates and two calculations with blocks.

The proofs of the spectral limit, the conditional measures, the bounded-error extension, the formal series lifting and the use of the earlier substitution results require mathematical review.

## Reproduction

Use a built Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, with Python 3.10 or later and assertions enabled.

~~~sh
lake env sh /absolute/path/to/individual/checks/recheck.sh
~~~

The [recheck script](checks/recheck.sh) writes to a fresh directory. The [audit](checks/audit.py) compares the declarations and their axiom reports. The [logs](logs/) give each recorded result. Run pdfLaTeX three times on each file in the source directory. Keep the papers together for the companion links to work. With PyMuPDF, the following command combines them into a single reading copy with internal links. Use a fresh output path.

~~~sh
python3 checks/collect.py /new/path/Reading.pdf
~~~
