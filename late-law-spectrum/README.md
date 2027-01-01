# Atoms and local dimensions in the limiting law of late Newtonian explosions

Dev Pratap Singh · 1 January 2027

[Paper](Atoms.pdf) · [TeX](Atoms.tex) · [Lean theorem reports](lean/axioms.txt)

A probability law has an atom at a point if that single point has positive probability. In the [companion paper](https://devsingh05.github.io/math/results/late-newtonian-explosions/), a normalized conserved quantity develops dense atoms when we condition on increasingly late finite explosions. This paper asks which individual points occur and how much mass lies in small neighborhoods of the others.

## The atom criterion

An oracle is a source of yes-or-no answers available to an algorithm. Its jump answers the halting problem for algorithms with that oracle. Write B for the base oracle and B′ for its jump.

Theorem 2 characterizes the atoms among points computable in B′. A point in that range is an atom exactly when it is Martin-Löf random relative to B. The earlier one-sided examples are a proper subset. Taking the even digits of a random left-c.e. benchmark gives an example outside both one-sided classes.

The obstruction in the other direction is a bound on description length. Every atom has initial segments whose prefix-free complexity relative to B′ exceeds the complexity of their length by at most a fixed constant. This is K-triviality relative to B′. Whether all atoms are computable in B′ remains open.

## Local dimensions

The exponent of the probability in a shrinking interval need not converge. If the lower and upper exponents are prescribed as a and b with $0\le a\le b\le1$, the corresponding level set in every open subinterval of $(0,1)$ has Hausdorff dimension a and packing dimension b. These sharp values persist when we require the point to be random relative to B and to have those same lower and upper rates of description length relative to B′.

There is also a statement about probability. Even the pair $(0,1)$ has positive mass under the singular continuous part. More generally the joint distribution there dominates a positive multiple of each probability law computable with the second jump of B. A single law can do this because the comparison factor is allowed to depend on the target.

[Julien Barral](https://doi.org/10.24033/asens.2274) previously obtained the unrestricted level-set formulas for a constructed measure. Here the measure class is prescribed. The randomness restriction and the distributional comparison are additional assertions.

## Assumptions and review

The results in binary space use the two comparison hypotheses of Section 1. Their abstract setting requires no conjecture about gravity. The proof uses the error ratios of [George Barmpalias and Andrew Lewis-Pye](https://doi.org/10.1016/j.jcss.2017.06.002) and [Joseph S. Miller](https://doi.org/10.1007/978-3-319-50062-1_39).

For Newtonian gravity take six or more bodies in the plane or in space, computable positive masses totaling one, gravitational constant one and independent standard Gaussian position and velocity coordinates. The base oracle B is the ordinary halting problem. The second jump of B is therefore the third ordinary jump. The comparison comes from Lemma 3 and Theorem 4 of the [late-lifetime preprint](https://github.com/DevSingh05/math/blob/7df760d82caa803cf6cbaf393366b594483caec6/late-newtonian-explosions/Late.pdf). It assumes the programmable delays of [Paper IV, Proposition 14.1 and Section 15.3](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf). This preprint does not independently establish those dynamics.

Separate reviews checked the interval coding, the arbitrary-pair argument on a control tape of probability zero, both oracle simulations, the dimension bounds and the lift back to phase space. A separate build reran the Lean sources. No specialist peer review.

## Formal verification

The ten files contain 83 checked declarations including auxiliary lemmas. Read [Realization](lean/Realization.lean) first. The main declarations there are stream_spec, test_spec, eventual_ratio and point_mass. They construct a deterministic sequence of disjoint sets that are both open and closed. Outside an explicit exceptional intersection, the normalized tails on every cylinder containing the target eventually have the exact specified value. The point-mass conclusion assumes the cylinder ratio limits and domination by the target.

* [Dyadic](lean/Dyadic.lean) constructs an exact dyadic portion of any clopen set with sufficient mass. [Prefix](lean/Prefix.lean) checks the recursive allocation and proves the measure bounds on the open tests. [Disjoint](lean/Disjoint.lean) identifies the pure point measure from tail concentration.
* [Exclusion](lean/Exclusion.lean) rules out positive atoms in a test intersection given the aggregate error-ratio estimate. The full-measure assertion in Lemma 1 has a written proof.
* [Crossing](lean/Crossing.lean) and [GeneralCover](lean/GeneralCover.lean) prove the endpoint crossing, weighted integral bound, open superlevel estimates and coding budget including the common overhead, assuming the pointwise Kraft inequality on the records.
* [Consistency](lean/Consistency.lean) proves convergence of the selector from eventually correct rows. [Frequencies](lean/Frequencies.lean) proves the density limits from the block discrepancy and parity limits. [Transfer](lean/Transfer.lean) checks the dyadic cell and ball estimates with separate measures, including the threefold overlap and Borel–Cantelli argument.

The formalization does not encode Turing machines, prove the external randomness theorems or formalize all of the paper. The effective presentation, probability routing and sampling, complexity conclusions, final Hausdorff and packing arguments and gravitational application are on paper. The formal proofs use only propext, Classical.choice and Quot.sound.

## Reproduction

Use a fresh extraction, Python 3.10 or newer, latexmk and Lean 4.34.1. Mathlib is pinned at d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Atoms.tex)
    cd lean
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    sh check.sh > local-report.txt
    python3 -B audit.py local-report.txt

The proof script writes compiled modules to a new directory named proof-build by default. Pass another unused relative directory name to check.sh for a second run.

The [exact arithmetic checks](check.py) cover 280 disjoint allocations, 2,592 moving-interval instances, all 8,191 prefixes through depth 12 in a finite routing model, and 33,825 block discrepancy cases. These test examples and boundary conventions. They do not infer an infinite limiting law from simulations.
