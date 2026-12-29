# Checking the fifth edition

[The paper](Chords.pdf) · [Section 13 in context](Chords.tex) · [Files and checksums](SHA256SUMS)

Sections 1 through 12 use the existing certificates. The [fourth edition](https://github.com/DevSingh05/math/tree/ddacced7ed0aff56f23426e63f1710db985e470b/progression-discrepancy/v4) records the graph bound. The [third edition](https://github.com/DevSingh05/math/tree/3ad1db3f4d61e134f120657d0c1b683253209a70/progression-discrepancy/v3) gives the allocation proof. The [counting argument](../background/Counts.pdf) supplies the smoothing construction and the earlier digit estimate. Section 13 specifies the changes to those arguments.

## Replaying the coefficients

From the repository root, use Python 3.10 or later with assertions enabled and a C++17 compiler supporting signed 128-bit integers. The [script](checks/replay.sh) uses the original inputs in this checkout and compares the new runs with the earlier logs.

~~~sh
sh progression-discrepancy/v5/checks/replay.sh "$PWD"
python3 progression-discrepancy/v5/checks/Margin.py
~~~

The [row bounds](reports/Plateau.log) and [coefficient identities](reports/InspectAllocation.log) agreed. The [forward](reports/PhaseForward.log) and [reverse](reports/PhaseReverse.log) scans each verified 57,625,176 edges on 4,294,296 vertices with charge 27393/4000. [Exact rational arithmetic](reports/Margin.log) records the new margins.

## Lean

Use a built Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

~~~sh
lake env sh /absolute/path/to/v5/checks/recheck.sh
~~~

- [LongHorizon](lean/LongHorizon.lean) checks the margin, transfer estimates, good-step cost, the scalar comparison with its two analytic bounds supplied, and the ceiling with both coefficients fixed.
- [Tilt](lean/Tilt.lean) proves the lower-tail estimate on a finite probability space from the weighted conditional hit inequalities.
- [DigitTest](lean/DigitTest.lean) checks the exponent comparisons, the surviving mass, the upper and lower hit estimates and their incompatibility under the stated inputs.

The [audit](checks/audit.py) compares all 21 declarations with the axiom reports under [reports](reports/). It also rejects proof placeholders in these files. The geometric and spectral reductions, the passage to continued fractions, the smoothing estimates and the asymptotic argument are written proofs. The graph and allocation programs run separately. There is no complete formalization.

For a fresh PDF run pdfLaTeX three times on Chords.tex.
