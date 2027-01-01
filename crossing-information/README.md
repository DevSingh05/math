# Tidal records at a Cauchy horizon and two notions of Gaussian recovery

Dev Pratap Singh · 1 January 2027

[Paper](Horizon.pdf) · [TeX](Horizon.tex) · [Lean proofs](lean) · [Axiom inventory](lean/axioms.txt)

All derivatives of a tidal reading at a crossing can agree for different smooth futures. Choose positive measurement times decreasing strictly to the crossing. Can the record still carry arbitrary information? How much of it survives noise?

## Main claims

**Theorem 1.** Under the stated local vacuum inputs, fix one regular observer and one known parallel rest axis. For any sufficiently early strictly decreasing schedule tending to the crossing, choose any positive ceiling for each reading's deviation from a reference. A single constructed family realizes the entire product of some positive intervals inside those ceilings. Every record in that product has continuum many conformally inequivalent maximal realizations. The widths are chosen by the construction. There is no quantitative lower bound on them.

**Theorem 3 and Corollary 4.** Choose a particular embedded cube of candidates as in the paper. Let $\Delta_n$ be the absolute difference of two reference records, $u_n$ the encoding scale, and $v_n$ the known variance of independent Gaussian noise. Coordinate $h$ enters the answer precisely when

$$\sum_n \Delta_n^2 u_n^{2h}/v_n = \infty.$$

This is an exact test for the constructed subfamily. It holds simultaneously as a theorem about all choices of variances after the subfamily has been fixed. With $u_n=1/(2(n+1))$ and $\Delta_n^2/v_n=(n+1)^q$ it becomes $2h \le q+1$. These indices count coordinates of a branch label. Every finite derivative order at the crossing itself is still shared. A single instrument can give every finite information depth or the full label on different known subfamilies.

**Theorem 5.** For an arbitrary continuous family on a compact parameter space, simultaneous recovery has an exact finite-dimensional test. At every requested resolution, there must be a finite prefix and a high-probability set of error vectors whose differences avoid the differences between well-separated answers. Finite unions of rational cubes suffice. This applies beyond Gaussian errors.

**Theorem 6 and Corollary 7.** The question in [Lev, Peled and Peres, Section 9.2](https://arxiv.org/pdf/1312.6843#page=41) has a negative answer. In a compact example, at every positive gain one Borel rule works almost surely for each fixed signal. Success on one common event of probability one, for all signals simultaneously, is possible exactly above gain one. With countably many copies, the set of simultaneous success for any Borel sign decoder has outer probability zero at and below one. These probability statements are independent of gravity.

## Geometric inputs

The [previous paper](https://devsingh05.github.io/math/results/tidal-information/) treats accumulation strictly after crossing. The new interpolation uses the directed support, scalar rank and simultaneous comparison construction of [Vacuum gravitational collapse I, Section 7](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf#page=42). The marking identifies the observer and the past. The maximal selection is a separate counting argument and has no asserted regularity. No prior on futures is assumed. The statement concerns sampled records and does not infer outcomes of an experiment with a finite instrument.

## Formal scope

The geometric correspondence is written in Section 2. The Lean development begins at explicit control and observation hypotheses. No rebuild of the full vacuum spacetime construction is included.

* [Interpolation](lean/Interpolation.lean) proves Crossing.realize. It needs a completely metrizable control space, scalar response continuous in the controls and labels, a local pulse with strict derivative one, stability in the label, compact positive depth parameters and the ability to meet each ready comparison by small permitted perturbations. Crossing.stable_of_line_derivative derives the stability bound from continuous normalized directional derivatives. The nesting, inversion and spare-coordinate proof give exact equality. Crossing.Box.distinct_classes uses countability of each class. Crossing.Box.compact_signal gives the recoding, and the Transfer namespace proves equivalence of the observed experiments.
* [Information](lean/Information.lean) proves the selected-coordinate criterion, common and ordinary recovery equivalence, gap limits, and the single-instrument theorem. See Crossing.Encodes.exact, Crossing.Encodes.common_iff, Crossing.SectionOf.anchor_exact, Crossing.SectionOf.first_gap and Crossing.Box.all_depths. The general bound in Encodes.gap allows a small remainder and uses constant four. For the exact polynomial the geometric sum in the paper improves this to two.
* [FiniteTests](lean/FiniteTests.lean) proves the compact-prefix characterization, its positive-margin form and Menu.exact_iff_boxes.
* [Uniform](lean/Uniform.lean) proves Split.compact_separation with the actual countable product Gaussian law. [Repeated](lean/Repeated.lean) checks the outer-probability conclusion for countably many copies. [Reindex](lean/Reindex.lean) translates the array into a single stream. [Scalar](lean/Scalar.lean) proves scalar_separation and Crossing.Box.gain_threshold for a fixed embedded subfamily.
* [Inference](lean/Inference.lean) and [Schedules](lean/Schedules.lean) are reused from the [earlier source edition](https://github.com/DevSingh05/math/tree/1e63ab5d20e6a04aab13cd7979044e40fe2cf97c/tidal-information/lean). They include Gaussian comparison and the measurable coefficient estimator.

The 327 reports cover 319 theorems, four definitions and four named instances across nine modules. They include the 97 reports from the two reused files. Only propext, Classical.choice and Quot.sound are permitted. The package is a preprint.
## Reproduction

In a fresh extraction, use Python 3.10 or newer, latexmk and Lean 4.34.1 with the included manifest pinning Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Horizon.tex)
    cd lean
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    sh check.sh > local-report.txt
    python3 -B audit.py local-report.txt

The proof script treats warnings as errors and writes to a new directory called proof-build. Pass a new relative directory name for a further run. The standard-library finite checks use exact arithmetic, including 701,232 gap and energy bounds, 30,348 perturbed prefix bounds, 80 regression and variance identities, 84 nonlinear pulse fits and 202 finite error subsets. They are auxiliary examples. They do not certify the infinite probability laws or the Einstein equations.
