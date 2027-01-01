# Prescribing infinite curvature records at a smooth Cauchy horizon

Dev Pratap Singh · 1 January 2027

[Paper](Trace.pdf) · [TeX](Trace.tex) · [Proofs](lean) · [Axiom inventory](lean/axioms.txt) · [Finite checks](check.py)

Can a single smooth change of the initial data prescribe the electric and magnetic curvature at infinitely many times approaching a horizon? Yes, for one marked observer, with a cost determined by the sampling schedule and the smoothness of the requested record.

## The square-sum criterion

Work in the smooth one-way local experiment of [Vacuum gravitational collapse I, Section 7](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf#page=42). Fix a smooth base, earlier slice, support and chart margins, and one regular crossing launch. Compare the same parallel frames, with the base generator rotation fixed separately at each measurement. Use the raw slice norm $H^a\times H^{a-1}$ before directed correction. For derivative orders $0\le k\le m$ assume $a\ge m+40$ integral. The constants depend on the fixed experiment and the indicated orders.

Let $t_n$ be strictly decreasing positive proper times tending to zero. Divide each prescribed change in component $j$ and derivative row $k$ by $t_n^{a-3+j/2-k}$, for $0\le j\le4$. Call the resulting array $y_n$ and take its maximum complex modulus.

**Theorem 1** assumes $t_{n+1}\le\rho t_n$ for some fixed $\rho<1$. For sufficiently early times the cost of a small smooth record is comparable to

$$\left(\sum_n |y_n|^2\right)^{1/2}.$$

Smoothness requires that $|y_n|$ decay faster than every power of $t_n$. With this condition and sufficiently small square-sum norm, one smooth input realizes the whole record. The same choice of inverse is Lipschitz at every higher order with the corresponding sequence weights. Without the rapid-decay condition the square-sum statement applies to the norm completion. It does not give smooth data for every square-summable target.

For example take $t_n=2^{-n}$ on a late tail, $a=40$ and $m=0$. Change just the last pair by $\varepsilon 2^{-39n-n^2}$. For small enough $\varepsilon$ one smooth perturbation realizes these changes and holds the other pairs fixed at every sample. Replacing the normalized factor $2^{-n^2}$ by $1/(n+1)$ gives a finite square sum but violates smoothness.

## Which schedules work?

* The **uniform upper bound** holds precisely when the number of samples in each interval $[s,2s]$ is bounded independently of $s$.
* The **uniform inner ball** of independent rapid records requires and is guaranteed by a ratio uniformly below one. Theorem 6 gives the replacement for clusters of bounded size using normalized divided differences, with the higher regularity specified there.
* **Every rapidly decreasing raw record on a sufficiently late tail**, at any positive budget, is attainable exactly when the gaps eventually exceed a fixed positive multiple of some power of time. This is Theorem 2. The schedule $1/(n+1)$ passes even though its octave counts are unbounded. If this condition fails, one rapid pattern defeats every nonzero rescaling on every tail.
* **An arbitrary decreasing schedule** still admits a sufficient test using positive nonincreasing widths smaller than a fixed fraction of the successive gaps. Normalize by these widths and require rapid decay in the widths. Theorem 3 does not assert necessity for that stronger test.

Theorem 7 gives the worst finite-record energy in units of independent Gaussian noise using the total weighted sensitivity in one octave. Existence of one smooth alternative singular to the base is a separate condition on the sums of all even precision moments. No probability distribution on solutions is assumed.

## Where the proof comes from

The [single-event theorem](https://devsingh05.github.io/math/results/weyl-hierarchy/) supplies the five powers and the local packet columns. The present work estimates how one packet influences a later reading. Integrating through the cone in observer time controls the moving observer. Averaging the disjoint local constraint residuals before solving for the repair supplies a summable bound. A causal barrier using only the retained tail gives an exact triangular identity for the nonlinear experiment. A contraction on the coefficient sequences then preserves rapid decay. The [earlier interpolation construction](https://devsingh05.github.io/math/results/crossing-information/) allowed a product of small intervals of scalar readings in a chosen family. Here the input budget and measurement scales are specified before the construction.

## What was verified

The formalization works with actual square-summable sequences. Its starting hypotheses isolate the geometric work. The short chart, narrow packets, distributional wave estimates between observation times, and their identification with these bounds are written proofs. The full vacuum evolution has not been verified in Lean here. No specialist peer review.

* [Hardy](lean/Hardy.lean) proves the weighted one-dimensional estimates and their use on the vertical lines of the slice. [Spacing](lean/Spacing.lean) checks the upper and lower obstructions, occupancy and block decomposition.
* [Packing](lean/Packing.lean) gives the disjoint residual gain. [Barrier](lean/Barrier.lean) proves the causal comparison and tail identity under its metric, support and uniqueness hypotheses.
* [OffDiagonal](lean/OffDiagonal.lean), [MatrixBound](lean/MatrixBound.lean) and [Operator](lean/Operator.lean) bound the interaction matrix and nonlinear remainder on finite sequences. [Traces](lean/Traces.lean) and [Complete](lean/Complete.lean) extend the contraction on the coefficient space.
* [Tail](lean/Tail.lean), [Weighted](lean/Weighted.lean), [Tame](lean/Tame.lean) and [Scale](lean/Scale.lean) show how tail control survives increasing weights. The fixed-point proof in [Sharp](lean/Sharp.lean) is reused from the earlier Weyl work. The main assembly in [Construction](lean/Construction.lean) proves HorizonTrace.Local.section_all_orders under finite interaction estimates and a synthesis hypothesis for rapid coefficients.
* [PowerGap](lean/PowerGap.lean) constructs spikes excluded even by differentiable histories with continuous first derivative. [Widths](lean/Widths.lean) and [Sampling](lean/Sampling.lean) give the positive power-gap direction and HorizonTrace.universal_iff under the packet and common-frame hypotheses.
* [Newton](lean/Newton.lean) checks continuity estimates on simplex averages including collisions. [Cluster](lean/Cluster.lean) proves stability under changes of the node list and uniformity by finite covering. The general simplex identity and the Hermite coordinate argument are written mathematics.
* [Energy](lean/Energy.lean) and [Budget](lean/Budget.lean) give the finite weighted test. [Singular](lean/Singular.lean) gives the Baire and moment implications from local response bounds. The application of the Gaussian product criterion is written mathematics.

The local package contains 196 reported theorems in 23 modules. Only propext, Classical.choice and Quot.sound occur in the reports. The package is a conditional preprint without specialist peer review.

## Reproduction

In a fresh extraction use Python 3.10 or newer, latexmk, Lean 4.34.1 and the included Mathlib manifest at d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Trace.tex)
    cd lean
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    sh check.sh > local-report.txt
    python3 -B audit.py local-report.txt

The Lean script treats warnings as errors. It creates a fresh proof-build directory. Supply a new relative path for another run. The Python checks use exact rational arithmetic for 330 one-dimensional tests, 840 finite response and weighted tail tests, 468 confluent interpolation tests and 700 scale comparisons. The triangular matrices are small illustrative examples. These checks do not simulate vacuum evolution.
