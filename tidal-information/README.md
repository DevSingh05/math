# Which vacuum futures can tidal readings distinguish?

Dev Pratap Singh · 1 January 2027

[Paper](Tides.pdf) · [TeX](Tides.tex) · [Proofs](lean) · [Axiom reports](lean/axioms.txt)

Two observers take readings with the same fixed noise variance. Both sample ever closer to the same positive proper time after a horizon crossing. Approaching it at a reciprocal rate can reveal just the value there. Approaching at an inverse logarithmic rate can identify the entire branch. Both schedules would identify the branch with perfect measurements.

## Results

**Theorems 1 and 2** classify what can be learned exactly from an infinite record. The schedule is deterministic, in a compact window strictly after crossing. Gaussian errors are independent, with known positive variances. The observer uses one parallel rest axis, known or unknown. For a time $a$ and nonnegative integer $h$, the derivative of order $h$ at $a$ enters the index if

$$\sum_{i: |t_i-a|<r} \frac{|t_i-a|^{2h}}{v_i}=\infty \qquad\text{for every }r>0.$$

A Borel question about the branch can be answered almost surely at every parameter precisely when the answer is constant across all explanations agreeing on these coordinates. In the full family of the paper, infinitely many such coordinates give full recovery. With finitely many, a continuum of branches can have equivalent observation laws. Equivalent means the same null events. Probabilities of other events can differ.

**Theorem 7** concerns a countable list of candidates and exact readings. The unknown axis can differ between two competing explanations but is fixed by parallel transport within a record.

* Five fixed times suffice. With $e$ arbitrary substitutions and $r$ known erasures the branch is still identifiable with $5+2e+r$ suitably chosen slots.
* Three readings at strictly increasing times suffice when the times can depend on the previous answers. The strategy is set-theoretic. No numerical implementation or measurable choice of times is asserted.
* Both counts are sharp for the abstract class of smooth symmetric trace-free quadratic signals. No realization of the counterexamples by vacuum metrics is claimed.

## Physical assumptions

The vacuum application uses [Vacuum gravitational collapse I, Section 7](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf#page=42) at revision a2bbc6fd79ca59f967fa6599169d1e688ca75185. The observer belongs to the common set of regular crossing launches. The window can depend on the observer. The two-axis comparison for the noisy result uses the stronger [argument around equation (7.4)](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/build/main.tex#L4018-L4125). The input that a finite list of derivative questions leaves a continuum of inequivalent choices comes from the [sampling corollary](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/build/main.tex#L4265-L4318).

No branch prior is assumed. The result does not describe which continuation nature chooses. A design accumulating only at the crossing is outside the main theorem. A finite local moment there gives the obstruction in Section 3.2.

## Formal statements

The development starts from explicit signal hypotheses. It has no dependency on the full gravitational development. The use of the upstream spacetime results, including the extraction of those hypotheses, is a written argument.

* [Inference](lean/Inference.lean) builds the signal-dependent infinite products of Gaussian measures. Tidal.Experiment.energy_iff, pair_ac and pair_singular give the comparison. The estimator, countable selection and Borel factorization are combined in Tidal.Experiment.sufficient and exact_iff. Theorem question handles a nuisance parameter and branch_iff gives the full criterion with an arbitrary distinguished subset of parameters. The predicate rich is the finite-query ambiguity input. The centered-error event in sufficient works simultaneously for all parameters.
* [Schedules](lean/Schedules.lean) proves the power, geometric and logarithmic examples. BranchJet.power_crit includes the harmonic endpoint.
* [FiveReadings](lean/FiveReadings.lean) includes the four-index contraction, polynomial chart, prime-height argument, finite-catalogue noise margin and correction decoder. Start with AxisSamples.Apparatus.samples, robust and correction_decoder.
* [Sharpness](lean/Sharpness.lean) constructs the quadratic obstruction. AxisSharp.converse gives indistinguishable corrupted records below the stated budget.
* [AdaptiveSampling](lean/AdaptiveSampling.lean) formalizes sequential decisions with increasing times. Adaptive.queries proves the general dimension bound for polynomial answer fibres. AxisSamples.three gives the countable catalogue result. AdaptiveSharp.sharp checks failure of two queries in an abstract example. The lower-bound examples allow any common positive multiplier, so the written argument can impose flatness at the crossing.

The inventory covers 191 theorems. Only propext, Classical.choice and Quot.sound are allowed. An independent rebuild checked the reports. The article is a preprint.
## Reproduction

In a fresh extraction, use Python 3.10 or newer, latexmk and Lean 4.34.1 with the included manifest pinning Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Tides.tex)
    cd lean
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    sh check.sh > local-report.txt
    python3 -B audit.py local-report.txt

The proof script treats warnings as errors and writes to a new directory called proof-build. Pass a new relative directory name for a further run. The finite tests use exact arithmetic for 6,318 polynomial projections, 448 sign vectors, 5,400 power-law blocks, 119 geometric moments, 40 flat prefixes, 5,625 quadratic identities and 495 quartic parameter cases. They exercise formulas and boundary cases. They do not simulate spacetime or certify the infinite statistical conclusions.
