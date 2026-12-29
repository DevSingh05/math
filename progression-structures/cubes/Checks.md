# Checking the cube and progression papers

[Main article](README.md) · [All files](https://devsingh05.github.io/math/progression-structures/cubes/Corners.zip) · [Checksums](SHA256SUMS)

There are ten papers and 75 selected declarations checked in Lean across 11 modules. The full theorems rely on written arguments. The collection has no external peer review.

## The sixteen-sign test

[Towers](lean/Towers.lean) covers the operator identities, eigenfunction calculation, finite table update and the exponent of a difference operator. [Moments](lean/Moments.lean) checks the sign pattern identity, summation and the finite error bound for reconstructing a law from its moments. [Distal](lean/Distal.lean) checks finite unitary, Gram matrix and eigenvalue identities, state counting and a prediction estimate.

The passage to a stationary process, disintegration into components, spectral exclusions, the measurable operator fields and the applications of the inverse theorems require mathematical review. The fixed prime version uses the earlier finite-prime theorem. For unbounded sets of primes the arguments indicated in the papers also use the [all-prime transversal result](https://devsingh05.github.io/math/progression-structures/rigidity/Rational.pdf).

The [finite experiment](checks/CubeLaw.py) computes the laws of all 65,536 patterns for the two specific examples at the end of the first paper. It counts affine bit functions, computes the Walsh transform with integers, raises the counts in the transform to the chosen power and inverts. Probabilities and total variation distances are exact fractions until the final display. [The log](logs/CubeLaw.log) shows rounded values. This experiment illustrates the parity distinction. It cannot verify an asymptotic statement about all colourings.

## Ordinary progressions

[Ordinary](lean/Ordinary.lean) checks the real finite identities behind averaging a shorter direction and the second-moment estimate for disjoint blocks. [RowRate](lean/RowRate.lean) checks parts of the prediction and penalty calculation. The spectral statements about nilsystems, the joining argument, the passage through dynamical cube measures, the entropy bounds and the limiting rate are written proofs.

## Fixed digits, observers and recovery

- [Axes](lean/Axes.lean) and [Branch](lean/Branch.lean) check selected parity identities, replacements of digits, propagation of errors and finite calculations for the tower.
- [Matches](lean/Matches.lean) checks finite identities used in conditioning and the block comparison.
- [Countermodel](lean/Countermodel.lean) and [Labels](lean/Labels.lean) check selected growth, collision and counting estimates and the agreement bound under local prescriptions.
- [Copies](lean/Copies.lean) checks the regrouping of repeated readings, invariance under changing representatives, the cost of deleting classes, the finite divergence estimate and a filter inequality.

The infinite tower construction, the stationary example, the random sampling and the conditional reconstruction theorem are not fully formalized.

## Reproduction

Use a built Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The Python checks use Python 3.10 or later with assertions enabled.

~~~sh
lake env sh /absolute/path/to/cubes/checks/recheck.sh
python3 /absolute/path/to/cubes/checks/CubeLaw.py
~~~

The [script](checks/recheck.sh) uses a fresh directory and treats Lean warnings as errors. The [audit](checks/audit.py) compares each declaration to its axiom report and rejects proof placeholders. The [logs](logs/) list the recorded dependencies.

Run pdfLaTeX three times per file in the [source directory](source/). Keep the individual PDFs in the directory containing this article. To rebuild the combined reading copy with bookmarks and internal links, install PyMuPDF and specify a fresh destination.

~~~sh
python3 checks/collect.py /new/path/Reading.pdf
~~~
