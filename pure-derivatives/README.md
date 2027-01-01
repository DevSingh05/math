# When can a derivative measure be a point mass?

Dev Pratap Singh · 1 January 2027

[Paper](Pure.pdf) · [TeX](Pure.tex) · [Lean proofs](lean) · [Axiom reports](lean/axioms.txt)

Take an effectively enumerated open set in binary space. Its total fair-coin mass is a random left-c.e. real. Normalize the remaining mass after each finite stage and pass to the limit on cylinders. Can the resulting probability concentrate entirely on a sequence beyond the halting problem?

## Main results

Fix any base oracle $B$. Randomness and enumeration below are relative to $B$, and $B'$ denotes its Turing jump.

* **Theorem 1.** A point carries all the mass for some such enumeration exactly when it is random and computable in the jump. A [previous paper](https://devsingh05.github.io/math/results/atom-characterization/) characterizes points that can receive positive mass. Positive mass permits strictly more points.
* **Theorem 2.** Given any desired share strictly below one, a single derivative probability can give more than that share to one atom and put all its mass on countably many atoms outside jump computability. Their closure is a perfect set of random points inside a binary cylinder of our choice. Their degrees coincide after joining with the jump. The construction can use the specified benchmark as the total open mass.
* **Theorems 3 and 4.** One sufficiently large tail fraction at each precision produces a bounded list of candidates enumerable using the jump. Finite positive certificates recover every bit. Even a finite list of oracle algorithms cannot guarantee that one of them recovers a fixed point outside the jump almost surely under a law of the stated form. Corollary 5 exhibits success probabilities with supremum one and no maximum.
* **Theorem 8.** Allow one uniformly enumerated open set for each prefix. Require its derivative to be concentrated at one extension of that prefix. The possible targets are exactly the $B''$-computable points. Requiring some $B$-computable positive lower bound on the total derivative mass at each precision gives exactly the $B'$-computable points. Requiring a common positive constant further restricts the targets to the random ones among those points.

The statements about derivative measures are unconditional. The [connection to late Newtonian explosions](https://devsingh05.github.io/math/results/late-newtonian-explosions/) in Section 7 assumes programmable delays. That comparison transfers positivity, with no assertion that the physical law puts the same fraction of its mass on the constructed set.

## What Lean checks

[Pure.pure_point](lean/Point.lean) takes a Dirac limit on clopens, a rational sequence increasing to an irrational real, positive summable tolerances and avoidance of the constructed open sequence when its measures have finite sum. The proof checks the finite sum bound. It returns one set of finite parameters and a certificate for each bit using only positive hits. There is no computability hypothesis on the target.

* [MovingHit](lean/MovingHit.lean) and [HeavyList](lean/HeavyList.lean) check the moving intervals, coverage outside rational endpoints, costs and excess multiplicity for lists. [Scan](lean/Scan.lean) connects the exact weighted tails to those events. [Recover](lean/Recover.lean) proves that the final certificate check uses only finite strings.
* [Pure.single_clock and Pure.machines](lean/Main.lean) combine the estimates, including the [transfer from a finite list of machines](lean/ForecastList.lean) with persistent answers and finite oracle use. In the application to lists computed in the jump, incorporate the selector into each slot before simulating its program.
* [Realization](lean/Realization.lean) and [Exclusion](lean/Exclusion.lean) supply the earlier allocation and randomness implications with explicit hypotheses on cylinder ratios, test avoidance and measure comparison as applicable.
* [Diagonal](lean/Diagonal.lean) checks the bound for a terminal segment of a trial interval, including a countable disjoint family. Its additional trial tree lemmas concern an alternative organization of the trials. [Discrepancy](lean/Discrepancy.lean) checks concentration on finite modifications and the large atom given finite error estimates.
* [Atomic.preserve](lean/Preserve.lean) proves equality with a scaled image law from the expected error bound, measurable coding, common avoidance level, input and output cylinder limits, and total mass. Use the derivative relative to the intermediate benchmark before changing the denominator or adjoining the clopen filler. For a root of length $m$, take $k=m+2$ and insert $m$ initial zero requests so every positive request can use that prefix.

The package reuses the [allocation and interval modules](https://github.com/DevSingh05/math/tree/66261496bf0662a85457a41e0acc6f735eae0f6d/late-law-spectrum/lean) and the [earlier finite-list and machine arguments](https://github.com/DevSingh05/math/tree/2687fc5f3fc9b9270486bd6af2817def30470546/atom-characterization/lean). The audit covers 138 theorems in 23 source files and permits only propext, Classical.choice and Quot.sound.

The oracle algorithms, effective enumeration and test avoidance, external error-ratio and randomness theorems, simple-set construction, stabilization of the splitting tree, varying families and physical interpretation are written arguments. The result is a preprint.
## Reproduction

In a fresh extraction, use Python 3.10 or newer, latexmk and Lean 4.34.1 with the included manifest pinning Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Pure.tex)
    cd lean
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    sh check.sh > local-report.txt
    python3 -B audit.py local-report.txt

The proof script treats warnings as errors and writes to a new directory called proof-build. Pass a new relative directory name for a further run. The exact finite tests cover 5,184 scans, 1,327,104 list histories and 93,664 terminal segments. They include overlapping scans, overshoots, zero increments and exact ties. They do not certify infinite limits or randomness.
