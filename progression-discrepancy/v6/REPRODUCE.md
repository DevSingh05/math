# Checking the sixth edition

[Paper](Chords.pdf) · [Source](Chords.tex) · [Checksums](SHA256SUMS)

Section 14 changes the upper estimate. The lower estimate uses the graph in the [fourth edition](https://github.com/DevSingh05/math/blob/ddacced7ed0aff56f23426e63f1710db985e470b/progression-discrepancy/v4/REPRODUCE.md). The count of distinct steps uses the rare-digit argument in the [fifth edition](https://github.com/DevSingh05/math/blob/f95b8e8c03d481201a9754e9f8a20c7301a43f08/progression-discrepancy/v5/REPRODUCE.md). The row geometry and the product tables are in the [third edition](../v3/Chords.pdf).

## Rational and graph calculations

From the repository root use Python 3.10 or later with assertions enabled. The first two checks need only the Python standard library and the earlier files in this checkout.

~~~sh
python3 -B progression-discrepancy/v6/checks/EveryStep.py
python3 -B progression-discrepancy/v6/checks/Margin.py
~~~

The [local calculation](reports/EveryStep.log) verifies the four fork bounds, the three links and the coefficient identities on all 108 residue classes. It also prints the old thirty-row calculation when importing the earlier product table. The new upper coefficient before errors is about 0.87682670453. The [margin calculation](reports/Margin.log) uses the rounded upper bound 0.876827 and adds one part in a billion for errors.

For a comparison with the recorded logs, including the earlier rows and both graph runs, use a C++17 compiler with signed 128-bit integers and undefined-behaviour sanitization.

~~~sh
sh progression-discrepancy/v6/checks/replay.sh "$PWD"
~~~

The [forward](reports/PhaseForward.log) and [reverse](reports/PhaseReverse.log) scans each verified 57,625,176 edges on 4,294,296 vertices at charge 27393/4000.

## Lean

Use a built Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

~~~sh
lake env sh /absolute/path/to/v6/checks/recheck.sh
~~~

- [Cover](lean/Cover.lean) adds finitely many overlapping rows under the transfer and local cost hypotheses. It checks the weight and lag identities and positivity estimates.
- [Prices](lean/Prices.lean) checks the ternary endpoints, admissible parameters, total weight and rational cost.
- [AllStepMargin](lean/AllStepMargin.lean) checks the final margin, selected transfer estimates and the comparison conditional on the analytic bounds.

The [audit](checks/audit.py) checks 25 declarations against their recorded axiom reports. The geometric interpolation, Fourier analysis, graph construction, estimates for the omitted steps and asymptotic argument remain written proofs. The rational and graph calculations run separately.

For a fresh PDF run pdfLaTeX three times on Chords.tex.
