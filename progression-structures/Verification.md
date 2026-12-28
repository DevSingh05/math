# What has been checked

[Return to the research note](README.md) · [Verification files](checks/) · [Lean sources](lean/) · [Recorded outputs](logs/)

There are three layers to the argument. Spectral estimates, the analytic limiting arguments and the use of earlier theorems are written proofs. The exhaustive searches use ordinary integer programs. Lean checks selected statements, including the two-word obstruction conditional on the earlier aligned-block theorem.

## The two seven-letter calculations

The proof reduces the new finite work to two growth rates. The counts below include all orderings within the retained count matrices, with simultaneous relabelling as specified in the paper.

| Growth rate | Matrices | Ordered rules | After the first two tests | Not ruled out |
| --- | ---: | ---: | ---: | ---: |
| $1+\sqrt{17}$ | 35 | 32,760 | 3,913 | 0 |
| $1+\sqrt{33}$ | 4 | 10,395 | 0 | 0 |

[CheckSeven](checks/CheckSeven.py) propagates a length vector and works backwards through the matrices. [VerifySeven](checks/VerifySeven.py) computes the even root by binary lifting and multiplies the matrices forwards. The [first report](logs/CheckSeven.log) and [second report](logs/VerifySeven.log) agree on the number of rules removed and those left. The first failing Taylor coefficient can differ because the two implementations examine the coordinates in different orders.

The bound of seven applies to primitive substitutions on three letters. The proof at $2+2\sqrt2$ in [the two-adic note](Sharp.pdf) has no restriction on the replacement size. The full eight-letter case remains unresolved here.

## Earlier reductions

Two inventories of the matrices for growth rate four agree. The [integer approximation](checks/Displacement.cpp) and the [finite-field calculation](checks/Independent.cpp) test all 10,855,611 orderings across 365 matrices. Both start with a superset of the pairs that might obstruct the proof. No pairs survive in either [the first](logs/Displacement.log) or [the second](logs/Independent.log) computation.

[Two implementations](checks/CheckSilver.py) of the earlier Taylor test eliminate 114 pairs through image size five and 3,932 through size seven at the specified irrational growth rate. The [second program](checks/IndependentSilver.py) also checks through size ten. Its [ten-letter report](logs/IndependentSilver10.log) concerns just that rate. The two-adic theorem now supersedes that cutoff.

The tests of rotation blocks and walks are examples. They do not exhaust the objects in the analytic results.

## Scope of Lean verification

The 26 modules have 165 distinct dependency reports, using only standard Lean dependencies. The [audit](checks/audit.py) matches the reported declarations against the source files. A dependency count does not measure how much of a paper has been formalized.

- [LargeSteps](lean/LargeSteps.lean) proves that in a covered two-word hierarchy a single progression exceeds any proposed multiplier beyond any prescribed minimum step, assuming the [aligned-block input](lean/Aligned.lean). That input is a consequence of Corollary 19.2 of [the earlier paper](https://hexagonmath.org/2612.09297v1).
- [Offsets](lean/Offsets.lean), [PhaseList](lean/PhaseList.lean) and [Packing](lean/Packing.lean) check the finite inner-product, phase and counting arguments.
- [Windows](lean/Windows.lean), [Orbit](lean/Orbit.lean), [Swap](lean/Swap.lean), [Sharp](lean/Sharp.lean) and [Seven](lean/Seven.lean) check selected rank, separation, divisibility, trace and norm arguments.
- The remaining modules include the finite arithmetic of the earlier reductions and selected inequalities for rounding and Gaussian processes.

## Reproduction

Use Lean 4.33.1, a built Mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`, Python 3.10 or later and a C++17 compiler. From the Mathlib project root, supply the absolute path to the script.

~~~sh
lake env sh /absolute/path/to/progression-structures/checks/recheck.sh
~~~

The [script](checks/recheck.sh) builds in a fresh directory, treats warnings as errors, checks dependencies and compares the new numerical reports with the recorded ones. Keep Python assertions enabled. The [file manifest](SHA256SUMS) covers the working files. For each manuscript, compile its LaTeX source three times with pdfLaTeX. Keep the PDFs together so that companion links work. With PyMuPDF installed, run [the assembly script](checks/collect.py) with a new output path to make a bookmarked reading copy.
