# Checking the seventh edition

[Paper](Chords.pdf) · [Source](Chords.tex) · [Checksums](SHA256SUMS)

The new proofs are in Section 15. They use the [sixth edition](https://github.com/DevSingh05/math/tree/f588bf9b21a3e195bbfe59519d6fb40890bfef1a/progression-discrepancy/v6) and the [counting argument](https://devsingh05.github.io/math/progression-discrepancy/background/Counts.pdf).

## Numerical and graph checks

From a checkout of the repository, run Python 3.10 or later with assertions enabled. The following commands need only the standard library and the earlier files in the checkout.

~~~sh
python3 -B progression-discrepancy/v7/checks/EveryStep.py
python3 -B progression-discrepancy/v7/checks/Margin.py
python3 -B progression-discrepancy/v7/checks/Frequency.py
~~~

The [local calculation](reports/EveryStep.log) checks 108 residue classes and gives an upper coefficient less than 0.876826705 before errors. The [margin calculation](reports/Margin.log) checks the two numerical comparisons, the scales and the estimates for partial digit contributions.

A [separate calculation](checks/Frequency.py) reconstructs the row total from the four local bounds, encloses π using Machin’s formula and checks the estimates in the two rows.

For a fresh reproduction including both graph runs, use a C++17 compiler supporting signed 128-bit integers and undefined-behaviour sanitization.

~~~sh
sh progression-discrepancy/v7/checks/replay.sh "$PWD"
~~~

The [forward](reports/PhaseForward.log) and [reverse](reports/PhaseReverse.log) runs each verified 57,625,176 edges on 4,294,296 vertices. The charge is unchanged at 27393/4000.

## Lean

From a built Mathlib project using Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, use the absolute path to the script.

~~~sh
lake env sh /absolute/path/to/v7/checks/recheck.sh
~~~

- [Frequency](lean/Frequency.lean) has sixteen checks of the exact upper cost, the two comparison margins, exponents, digit constants and the iteration of a finite weighted bound.
- [Blocks](lean/Blocks.lean) has four checks of the dyadic maximal argument and the total energy bound from the block estimates.
- [Slide](lean/Slide.lean) has six checks for the last crossing, the gain at every intermediate time, the ordering of the starts, independent endpoint moves and the parity of the gain.

The [audit](checks/audit.py) verifies the reports for all 26 declarations. The graph and vertex calculations run separately. The analysis, transfer to continued fractions, probability estimates, selection of steps and the complete proof have no end-to-end formalization.

To rebuild the paper run pdfLaTeX three times on Chords.tex.
