# How fast can vacuum futures separate at a smooth Cauchy horizon?

Dev Pratap Singh · 1 January 2027

[Paper](Rate.pdf) · [TeX](Rate.tex) · [Lean proofs](lean) · [Axiom inventory](lean/axioms.txt) · [Finite checks](check.py)

A freely falling observer crosses a smooth Cauchy horizon. Several possible vacuum futures give exactly the same history up to that point, down to every derivative of the tidal reading. How large a change can reach the observer just after the crossing?

## What has a sharp rate?

**Theorem 1 and Corollary 2** fix the event time and vary the allowed data. Let $t$ be proper time from crossing, $r$ the radius in the raw $H^a\times H^{a-1}$ slice norm and $\theta$ the angle of the rest axis against the optical generator in the base observer's frame. For each integer $a\ge40$, the largest possible absolute change in the scalar reading has order

$$r t^{a-3}(\sin^2\theta+t).$$

For example, at order 40 it scales as $rt^{37}$ across the generator and $rt^{38}$ along it. The constants depend on the fixed experiment. We prove two inclusions for the full electric Weyl matrix. The cost of a linear right inverse for the unscaled matrix is comparable to $t^{2-a}$. Keeping the earlier slice a fixed positive distance in time from the crossing is essential to the argument.

**Theorem 5** concerns fixed smooth futures. Their matched-axis difference is smaller than every power of time. Even for the maximum difference over all labels, matched axes, launches in a compact box and an entire early window, no positive universal lower envelope follows. The simultaneous distinction tests in the vacuum construction can coexist with arbitrarily small prescribed ceilings.

## What can an observer recover?

**Theorems 6 and 8** use the entire cube of labels in the original affine coefficient space. Observe at times $2^{-n}$ with a known launch and an unknown fixed axis. For independent Gaussian errors of positive nonincreasing standard deviations $\sigma_n$, consider the condition that for every integer $d\ge1$, arbitrarily large $n$ satisfy $\sigma_n<2^{-nd}$.

* If it holds, on a residual set of families a Borel rule recovers the label and the projective axis. One set of noise sequences of probability one works for every covered launch and every input. The proof obtains arbitrarily late blocks where each separated pair has at most 63 exceptional readings. Each pair may have different exceptions.
* If it fails, all matched-axis label laws are equivalent for every family. Exact nonconstant label recovery is impossible.

For example $\sigma_n=2^{-n^p}$ passes exactly for $p>1$. Genericity means a countable intersection of open dense conditions in the stated topology. There is no probability distribution on vacuum solutions. Proposition 9 shows why the order of quantifiers matters. Choose the sensitivity before taking the residual set. Every fixed family has some faster-than-all-powers noise scale that defeats recovery.

## Dependencies and limits

The local setting is [Vacuum gravitational collapse I, Section 7](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf#page=42). We assume smooth one-way passage, the fixed short chart and support margins, directed constraint correction, and local wave estimates. The quiet families also use the source's rank and comparison arguments. The cap estimate uses the [local wave kernel of Bär, Ginoux and Pfäffle](https://arxiv.org/pdf/0806.1036#page=63).

The [earlier observation paper](https://devsingh05.github.io/math/results/tidal-information/) treats later accumulation. The [interpolation paper](https://devsingh05.github.io/math/results/crossing-information/) constructs special experiments at the crossing. Here the rate estimate works around any admissible smooth base, and the generic result uses the original coefficient space. The conclusions concern marked local readings and a completed infinite record.

## What Lean checks

The [cap trace bound](lean/Cap.lean) starts with one-sided smooth data, depth and area bounds, measurability and an integrated vertical energy bound. [Ricci](lean/Ricci.lean) checks the symbol identities, angular contractions and compact correction algebra. [Polarization](lean/Polarization.lean) checks the five columns, stability, orthogonal averaging and scalar coefficients. [Sharp](lean/Sharp.lean) proves the ball inclusions from scaled column, linear and Lipschitz remainder estimates by a contraction. See VacuumRate.Attainment.balls and VacuumRate.Attainment.scalar.

[Grid](lean/Grid.lean), [Category](lean/Category.lean) and [Windows](lean/Windows.lean) prove the finite avoidance, stability, category and exceptional index conclusions from the finite design hypotheses in Section 7. [Ceilings](lean/Ceilings.lean) checks the restricted closure argument given perturbation access, and the diagonal noise construction. [Decoding](lean/Decoding.lean) proves recovery for a compact launch box under the displayed local power hypothesis. [NoiseCost](lean/NoiseCost.lean) proves the finite energy obstruction. [Inference](lean/Inference.lean) supplies the Gaussian comparison results and is unchanged from the [earlier release](https://github.com/DevSingh05/math/tree/1e63ab5d20e6a04aab13cd7979044e40fe2cf97c/tidal-information/lean).

The derivation of the geometric and analytic inputs, including propagation, the gauge commutator, the leading packet integral and the realization of the grid designs, is written mathematics. So are the density corollary and the assembly across charts. This is a conditional preprint. The full spacetime construction has not been formalized here. No specialist peer review.

The 200 axiom reports cover 184 theorems, 11 definitions and five abbreviations. They include 80 theorems from Inference. Only propext, Classical.choice and Quot.sound occur.

## Reproduction

In a fresh extraction use Python 3.10 or newer, latexmk and Lean 4.34.1 with the included manifest pinning Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Rate.tex)
    cd lean
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    sh check.sh > local-report.txt
    python3 -B audit.py local-report.txt

The proof script treats warnings as errors and writes to a new proof-build directory. Pass a fresh relative directory name to repeat it. The Python regression checks cover 500 curvature cases, 1,200 axis and scale cases, and 72 triangular grids using exact arithmetic. They do not simulate collapse.
