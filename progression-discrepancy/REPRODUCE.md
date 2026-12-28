# Reproducing the calculations

Dev Pratap Singh · Version 1 · 28 December 2026

Run the commands from the folder containing this guide. The inputs to each calculation are local. The [reports](reports/) give the expected output. The analytic arguments and the strict improvement in the exponent are written proofs.

## Where the estimates enter

* [Counts](background/Counts.pdf) develops the finite variance estimates in Sections 1–3. Sections 7–10 cover short denominators, the fourth-root count, density and the strict exponent. The selected background material retains the section numbers cited in the papers.
* [Six](background/Six.pdf) proves the continued-fraction comparison at 6.57 and explains the summation over 35 indices. [Fork](background/Fork.pdf) gives the seven-walk inequalities. [Clock](background/Clock.pdf) treats adjacent equal blocks, finite endpoints and the cosine table. [Chords](Chords.pdf) uses these reductions with its own graph at 6.864. Both numerical targets enter [Conditional](Conditional.pdf), which uses [Moving](background/Moving.pdf) for conditional heights.
* [Exact](Exact.pdf) uses the sampling argument in [Residues](background/Residues.pdf) and the multiple averages in [Cascade](background/Cascade.pdf). [Beyond](Beyond.pdf) combines Exact and Conditional with the placement argument in [Accumulation](background/Accumulation.pdf). [Sharp](Sharp.pdf) tests the resulting identities on a periodic word. [Strips](Strips.pdf) and [Extreme](Extreme.pdf) are separate investigations of sliding sums and accumulated heights.

## Exact calculations and the example

Use Python 3.10 or later with assertions enabled and Node.js for the page test. These scripts use only standard libraries.

~~~sh
python3 -B checks/CheckFork.py
python3 -B checks/CheckChords.py
python3 -B checks/CheckConditional.py
python3 -B checks/six/Table.py
python3 -B checks/additional/cosine_check.py
python3 -B checks/additional/geometry_check.py
python3 -B checks/additional/weights_check.py
python3 -B checks/Example.py
node checks/Test.cjs
~~~

The additional checks use a Bernstein polynomial bound, a second enumeration of the planar vertices and a separate solution of the linear systems. The example script checks 64 schedules and 576 protected comparisons. The Node.js test compares all 36,000 signs in [the demonstration](Record.html) with the formula in [Witness](lean/Witness.lean) and exercises its three controls using display stubs. It does not check browser rendering.

## Graph computations

Use a C++17 compiler with signed 128-bit integers, the count-leading-zeros intrinsic and undefined-behaviour sanitization. Run the programs sequentially. The [rounding note](checks/ChordsReverse.md) describes the second implementation.

~~~sh
set -eu
build="$(mktemp -d)"
run_graph() {
  c++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all \
    "checks/$1.cpp" -o "$build/$2"
  "$build/$2"
}
run_graph Chords forward
run_graph ChordsReverse backward
run_graph six/ModSix six_forward
run_graph six/Verify six_backward
run_graph additional/rectangle_check diagnostic
~~~

| Target | Forward edges | Backward edges |
|---|---|---|
| 6.864 | [15,228,960](reports/GraphChecked.log) | [16,231,248](reports/BackwardChecked.log) |
| 6.57 | [4,669,032](reports/ModSix.log) | [11,716,992](reports/VerifySix.log) |

The last program samples 52,800 rectangle costs using floating-point arithmetic. This diagnostic is outside the proof.

## Lean checks

Use Lean 4.33.1 through elan with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` already built as a dependency of a Lake project. Set the path to the project containing `.lake/packages/mathlib`.

~~~sh
MATHLIB_PROJECT=/absolute/path/to/project sh lean/verify.sh
~~~

The script builds 24 modules in a fresh directory and runs [Audit.lean](lean/Audit.lean). It checks for warnings, errors and 177 axiom reports. Compare the output in the new build directory with [Audit.log](reports/Audit.log). The checked statements include scalar identities, weighted inequalities, a fourth-root implication assuming the analytic estimates and parts of the periodic example. The graph programs run separately. The full theorems have no end-to-end formalization here.

## Typesetting

With pdfLaTeX and the packages listed in each preamble, build the papers in a fresh directory.

~~~sh
set -eu
typeset_dir="$(mktemp -d)"
for file in Chords.tex source/*.tex background/*.tex
do
  for pass in 1 2 3
  do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$typeset_dir" "$file"
  done
done
~~~
