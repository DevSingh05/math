# Checking the digits and clocks papers

[Main article](README.md) · [All files](https://devsingh05.github.io/math/progression-structures/digits/DigitsAndClocks.zip) · [Checksums](SHA256SUMS)

There are nine written papers. Lean checks 70 selected statements in 11 files. The two enumerations of 32-sign words run separately. There has been no external peer review. The full analytic arguments and the asymptotic claims are not formally certified.

## Digit predictions and the finite calculation

- [Carry](lean/Carry.lean) checks the expansion of a phase with vanishing third differences into single and pair terms, the update for simultaneous changes, and invertibility of the shear.
- [Fifteen](lean/Fifteen.lean) checks the projection over the binary field that separates a chosen vertex from each of fourteen others using at most three coordinates. The inverse theorem, the joining argument, the Cauchy–Schwarz steps and the limit remain written arguments.
- [DigitCover](lean/DigitCover.lean) checks bounds for covering the bad scales and for converting an entropy lower bound into a count. The Fourier estimate and compactness argument require mathematical review.

For the table of optimizers, [DigitFrontier](checks/DigitFrontier.py) uses a shortest-path calculation in the quotient by the space of quadratic rules. [Direct](checks/Direct.py) checks every relevant progression using bit masks and compares every surviving word with all 65,536 rules. Run from the extracted folder with Python 3.10 or later and assertions enabled.

~~~sh
python3 checks/DigitFrontier.py
python3 checks/Direct.py
~~~

The [first log](logs/DigitFrontier.log) and the [second log](logs/Direct.log) agree on all seven counts. The global minimum of the squared ratio is 16/3. The examples use bit zero for the first site and a set bit for a minus sign.

## Several rates and clocks

- [Cyclic](lean/Cyclic.lean) checks the matrix contradiction given the row rotations by field automorphisms, the two index equalities and injectivity after removing a fixed filling. [Residues](lean/Residues.lean) checks the high and low exponents, two factorizations and the regrouping of a multiplier by bands.
- [Moving](lean/Moving.lean) checks divisibility, displacement estimates and propagation of boundary changes.
- [Splices](lean/Splices.lean) checks parity flips, propagation and agreement of profiles. [ClockCuts](lean/ClockCuts.lean) checks consequences for periods, finite differences and digit labels. [Collision](lean/Collision.lean) checks parts of the phase argument, exception count and digit-sum example.

The separation of the spectrum, the passage to limiting measures, the geometric argument about zero sets and the construction of minimal systems are written proofs. The finite-prime input to the several-rate theorem is in Section 19 of the [counting paper](https://devsingh05.github.io/math/results/erdos-177/).

## Two probabilistic tests

- [Angles](lean/Angles.lean) checks selected inequalities involving congruences, translations, approximation error and a dyadic sum. The residue distribution of the convergents, the spectral argument, the fourth-moment estimate and the construction on the circle remain written arguments.
- [SparseRead](lean/SparseRead.lean) checks finite estimates for the sampling set, Fourier coefficients, noise, the truncation and the Gaussian obstruction. The analytic predictor and infinite construction require mathematical review.

## Reproducing the files

Use a built Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

~~~sh
lake env sh /absolute/path/to/digits/checks/recheck.sh
~~~

The [script](checks/recheck.sh) writes into a fresh directory and treats warnings as errors. The [audit](checks/audit.py) checks names, declared axiom dependencies and absence of proof placeholders. The [logs](logs/) give the individual reports.

Run pdfLaTeX three times on each file in the [source folder](source/). Place the nine PDFs in the top directory beside the article. The following command uses PyMuPDF and a fresh destination to combine them with internal links.

~~~sh
python3 checks/collect.py /new/path/Reading.pdf
~~~
