# The minimum Nieuwland number among tetrahedra

Dev Pratap Singh · Supplementary material · 28 December 2026

This archive contains the proof sources and the data for the finite computation. No precompiled project modules are required. The mathematical conclusions are theorems over the reals in Lean. The text and Python checks are supplementary.

## Read the target

Start with [MatrixAudit.lean](MatrixAudit.lean). Its local definitions use a finite set of points, a scaled vertex set, two special orthogonal matrices, a planar translation and the interior of a projected convex hull. See [the public definitions](https://github.com/bence-hervay/nopert-nieuwland-lean/blob/6e5b9fbf5f24845b10e50ae981332e99f04acc06/Definitions/Rupertness.lean) and [the conjecture](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices).

- `FourVertices.scale_set` gives equivalence at every scale. The correspondence between the published definition and this local transcription is a source comparison. Lean verifies the equivalence from the transcription to the internal definition. The main proof project is self-contained relative to mathlib. The optional direct check below also verifies the match against the original files.
- `FourVertices.matrix_minimum` gives the least value over full-dimensional four-element sets and characterizes all equality cases. The displayed radical is the one used in the numerical conjecture.
- [Passage.lean](Passage.lean) states the sharp minimum, equality case, uniform strict passage and endpoint results for labelled nondegenerate tetrahedra. [Lower.lean](Lower.lean) proves the stability estimate. [Sharp.lean](Sharp.lean) provides the regular upper bound locally.
- [Proper.lean](Proper.lean) defines the scale set. [SanityTransit.lean](SanityTransit.lean) formalizes a fixed straight bore with a positive clearance radius for all points and all times. [Sanity.lean](Sanity.lean) checks the strict endpoint. [Audit.lean](Audit.lean) includes an explicit restatement and two rational scales separated by one unit in the thirtieth decimal.

## Build

Use Lean 4.37.0 through elan and mathlib revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The two dependency files specify these versions. If using Lake in a new working copy, obtain dependencies with `lake update` and `lake exe cache get`. The supplied build script uses Python 3.10 or later and its standard library. From the directory containing this file, with mathlib built in `.lake/packages`, run

```sh
python3 -B build.py --root MatrixAudit --jobs 4 --out checked
python3 -B inspect_proof.py checked
python3 -B attack.py --objects checked --out negative-tests
```

For an existing set of compiled packages, pass `--packages /path/to/.lake/packages` to the first and last commands. This is the workflow tested for the release. Use a fresh output directory each time. Reduce the job count if memory is limited. The two output directories hold compiled modules, diagnostics and isolated, intentionally invalid variants. The main result alone has a closure of 126 local modules. The matrix comparison includes the audit and reaches all 130.

The project also supports a fresh replay of the compiled result. In a POSIX shell with the default package directory, use

```sh
export LEAN_PATH="$PWD/checked:$(printf '%s:' "$PWD"/.lake/packages/*/.lake/build/lib/lean)"
leanchecker +leanprover/lean4:v4.37.0 --fresh --verbose MatrixAudit
```

This extra check includes imported dependencies. It can take longer than the parallel build. To check the unpacked files against the archive manifest, run `shasum -a 256 -c SHA256SUMS` in this directory, or the equivalent command for your platform.

## Optional check using the upstream definitions

From this same directory, after the MatrixAudit build, run

```sh
python3 -B comparison/check_original.py --objects checked --out direct
```

This optional step fetches two source files from Bence Hervay’s public repository at commit `6e5b9fbf5f24845b10e50ae981332e99f04acc06`. It checks their SHA-256 digests before compiling either file, then builds [Original.lean](comparison/Original.lean). For an offline check pass `--definitions` followed by a folder containing the pinned Polyhedra.lean and Rupertness.lean files. As with the main build, `--packages` can point to an existing mathlib installation.

The proofs of `Original.same_fit` and `Original.same_number` are by reflexivity. The final theorem `Original.four_vertex_conjecture` uses Hervay’s own polyhedron and Nieuwland-number definitions. The only downloaded modules are definitions. No theorem about the optimum is used. The optional comparison is stored separately so a missing network connection cannot prevent a rebuild of the main result.

## Certificate

All 77 proof batches and their aggregator are ordinary Lean sources. Lean verifies 150 starting simplices, 44,832 bisections and 44,982 leaves. No parser verdict or floating-point result is trusted. To compare the text proposal to the stored proof batches and run two small independent checks, use

```sh
python3 -B KernelBuild.py
python3 -B check_far.py
python3 -B middle_check.py
```

The generator refuses to overwrite a differing source file. The 80 tests in `middle_check.py` check the shorter presentation in the manuscript. The Lean middle-band proof checks 480 corner instances including repetitions. The separate C++17 program can propose a new outer certificate. In a fresh working directory containing the supplied source and checker, run

```sh
c++ -O3 -std=c++17 create_far.cpp -o propose
./propose > candidate.txt
python3 -B check_far.py candidate.txt
```

Floating-point search choices may differ by platform. The stored witnesses and the Lean proofs determine the result.

## Dependencies within the proof

The near construction ends in `NearGeom`. The middle band uses `Strong` and `Middle`. The outer cover uses `FarOrder`, `FarTree`, `FarSound`, `FarApply`, `KernelFast`, `KernelTree` and `KernelCert`. The small-height proof uses `Main`, `Bridge`, `Discovery`, `Combine` and `Thin`. The singular-value argument is in `Affine`. Scaling, labels, proper placements and passage to the supremum are integrated through `Assemble`, `Rigid`, `Proper` and `Strict`.

The upper bound passes from a fit to variance growth in `FitGrowth`, reduces the support in `Sparse`, and classifies the resulting configurations in `Patterns` and `Symmetries`. The exclusions are in `SparseCases` and `UpperHard`. The final comparison uses `Hervay` and `MatrixAudit`.

See the manuscript for the computational methods, acknowledgement and references.
