# Reproducing the large-step comparison

Run from the v2 directory in a checkout of the math repository. Keep the parent directory with the first edition. The second edition uses its geometry, finite reductions and Lean dependencies. The graph computations are separate from the formalization.

## Proof dependencies

Sections 1 to 7 reproduce the five-quarters argument. The [first edition's verification guide](https://github.com/DevSingh05/math/blob/0e101bcfd14c286937bf26499a66a2f2e2cd617d/progression-discrepancy/REPRODUCE.md) gives the checks for those sections and the accompanying notes. See also the [first backward calculation](checks/ChordsReverse.md). The direct sources are [Counts](../background/Counts.pdf), [Six](../background/Six.pdf), [Fork](../background/Fork.pdf) and [Clock](../background/Clock.pdf).

## Section 8

Use Python 3.10 or later with assertions enabled. The programs require only the standard library.

~~~sh
python3 -B ../checks/CheckFork.py
python3 -B ../checks/CheckChords.py
PYTHONPATH=../checks python3 -B checks/CheckInterlaced.py
python3 -B checks/VerifyRows.py
~~~

The earlier checks include the unmodified comparison for row A. The two later programs use separate ways of enumerating the strip vertices and solving the weighted system. Compare [the exact allocation](reports/Interlaced.log) and [the independent calculation](reports/VerifyRows.log). They cover 4,242 ordered triples and 744 further vertex tests.

Use a C++17 compiler supporting signed 128-bit integers. The forward calculation takes about a gigabyte of memory. Run each check separately.

~~~sh
build="$(mktemp -d)"
c++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all checks/Interlaced.cpp -o "$build/forward"
"$build/forward"
c++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all checks/InterlacedReverse.cpp -o "$build/backward"
"$build/backward"
~~~

Both programs check the fixed target 6.842. The [forward report](reports/Interlaced-graph.log) uses 332 intervals per axis. The [backward report](reports/InterlacedReverse-graph.log) uses 347. See the [rounding proof](checks/InterlacedReverse.md) for the second implementation. After allowing for the transfer error and the restricted measure, the final margin is greater than 0.000029.

## Lean

Use Lean 4.33.1 through elan and a Lake project with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` already built as a dependency. The script writes into a fresh directory.

~~~sh
MATHLIB_PROJECT=/absolute/path/to/project sh lean/verify.sh
~~~

The [audit](lean/InterlaceAudit.lean) reports dependencies for 48 additional declarations. In particular Lean checks the following parts of the argument.

* The finite lists, their intersection and vertex tests, and the row E comparisons use integer arithmetic. The centres in the Lean data are rounded to ten decimal places and all inequalities are checked again at those centres.
* The cyclic averaging, row budgets and interpolation are checked under the stated positivity hypotheses. The weights and margins use exact rational values. The fourth-root implication assumes the two analytic comparisons.
* [LargerLanes.lean](lean/LargerLanes.lean) checks residue cancellation, proportional errors and the conversion of prefix estimates to interval bounds in [Repayment](Repayment.pdf).

The interpretation of the strip geometry, positivity from the Fourier transform, graph enclosures, spectral estimates, strict exponent, density proof and construction of an infinite word have written proofs. A successful run of the scripts alone does not establish them.

## Typesetting

~~~sh
typeset_dir="$(mktemp -d)"
for file in Chords.tex Repayment.tex
do
  for pass in 1 2 3
  do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$typeset_dir" "$file"
  done
done
shasum -a 256 -c SHA256SUMS
~~~
