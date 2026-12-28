# Reproducing the third edition

Use a checkout of the math repository and run these commands from the v3 directory. Keep the parent directories with the earlier comparisons. All numerical programs below run locally and require no external data.

## Reading order

Sections 1 to 8 repeat the arguments for 1.25 and 1.2528. Their dependencies are in the [first guide](https://github.com/DevSingh05/math/blob/0e101bcfd14c286937bf26499a66a2f2e2cd617d/progression-discrepancy/REPRODUCE.md) and the [second guide](https://github.com/DevSingh05/math/blob/884e7beb8c9688adc1825ad2de9e71dedc42db24/progression-discrepancy/v2/REPRODUCE.md). The two earlier rounding notes cover the [first graph](checks/ChordsReverse.md) and the [use of two different lags](checks/InterlacedReverse.md).

The new comparison uses [Counts](../background/Counts.pdf) for the finite reductions and the strict exponent, [Six](../background/Six.pdf) for the continued-fraction estimates and [Fork](../background/Fork.pdf) for the four interleaved progressions. The [new numerical note](checks/Frequency.md) explains the rounding for Section 9. The argument in Section 10 uses the same intervals on the three shared paths.

## Finite comparisons

Use Python 3.10 or later with assertions enabled. These scripts need only the standard library.

~~~sh
python3 -B ../checks/CheckFork.py
PYTHONPATH=../checks python3 -B checks/CheckSeparate.py
PYTHONPATH=../checks python3 -B checks/Plateau.py --separate
python3 -B checks/CheckCoefficients.py
python3 -B checks/CosineProof.py
python3 -B checks/Geometry.py
python3 -B checks/InspectAllocation.py
~~~

The second command checks the preliminary 35-row comparison. The third is essential for the 30 rows used in Theorem 5. It gives the [exact numerical margin](reports/Plateau.log). The alternative checks use Bernstein coefficients, a separate enumeration of strip vertices and a direct comparison of the variance and product coefficients. See the [geometry](reports/Geometry.log) and [allocation](reports/InspectAllocation.log) reports.

## Graphs

Use a C++17 compiler with signed 128-bit integers and the count-leading-zeros intrinsic. Run the checks sequentially.

~~~sh
build="$(mktemp -d)"
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all checks/TightForward.cpp -o "$build/forward"
"$build/forward"
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all checks/FineReverse.cpp -o "$build/reverse"
"$build/reverse"
~~~

The [forward](reports/TightForward.log) and [backward](reports/FineReverse.log) checks should both conclude with the line below. The implementations use the same partition, different numerical enclosures and opposite directions of propagation.

~~~text
verified 6848/1000 vertices 4294296 edges 57625176
~~~

## Lean

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` already built as a dependency of a Lake project. The script builds in a new directory.

~~~sh
MATHLIB_PROJECT=/absolute/path/to/project sh lean/verify.sh
~~~

The [audit](lean/ThirdAudit.lean) prints dependencies for 74 declarations. It includes the distance inequalities, ternary bounds, averaging, the exact 30-row combination, estimates used in the strict exponent argument and a conditional deduction of the fourth-root count. The sparse-change files check the congruences, repeated residues, cancellation over whole stages, bounds on partial intervals, and scalar estimates used to prescribe the limsup.

The graph programs, spectral estimates, geometric reduction to the tested vertices, full counting and density arguments, and infinite construction rely on computations or written proofs outside Lean.

## Typesetting and integrity

~~~sh
typeset_dir="$(mktemp -d)"
for file in Chords.tex Editing.tex
do
  for pass in 1 2 3
  do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$typeset_dir" "$file"
  done
done
shasum -a 256 -c SHA256SUMS
~~~
