# Small-time bounds and algorithmic randomness for Newtonian lifetimes

Dev Pratap Singh · 1 January 2027

If we know the chance of surviving until noon and the chance of surviving until two, subtraction tells us the chance of an explosion in between. But does subtraction erase the information that makes the two survival probabilities impossible to compute?

Consider ordinary Newtonian gravity with total mass and gravitational constant one. In the plane or in space, sample every initial position and velocity coordinate independently from a standard normal distribution. Stop at the first singularity and denote this time by $T$, using infinity for a global forward motion.

## What can happen very early

Theorem 1 gives an explicit upper bound of order $t^{4d/3}$ for the probability of termination by time $t$ in dimension $d$. This is a fourth-power bound in space. It holds for every choice of positive masses summing to one, without a randomness assumption. A very tight binary can momentarily reach a huge speed. Lemma 3 shows that even several disjoint binaries cannot produce the necessary displacement in time unless the launch is already fast or at least one body has two close neighbors. The exponent is an upper estimate on probability. Sharpness remains open.

## When subtraction preserves randomness

For the following implications, assume the positive masses are computable and that survival to time one has Martin-Löf random probability. This is the input from [Paper IV, Corollary 1.2](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf), asserted for six or more bodies. It remains an external preprint claim.

* For any fixed positive computable $a<b$, the probability of $at<T\le bt$ is random at every positive computable scale outside a locally finite exceptional set. Each compact interval of positive scales contains only finitely many exceptions. The set depends on the observation. The paper does not decide if a specified window such as $(1,2]$ is exceptional.
* Every computable positive inverse moment order strictly inside the range of finiteness gives a random value approximable from above. In three dimensions this includes orders one, two and three. Corollary 8 also proves the converse without assuming the time-one claim.
* The initial states of survivors that miss an expanding position detector at time one have a limiting conditional distribution. Almost every launch under this limiting distribution explodes by time one.

The proof fixes the survival domain by changing units and lets one analytic function measure the relative error of all the Gaussian integrals. Its transform gives the derivatives of inverse moments in [Joseph S. Miller's calculus](https://doi.org/10.1007/978-3-319-50062-1_39), building on [George Barmpalias and Andrew Lewis-Pye](https://doi.org/10.1016/j.jcss.2017.06.002). Section 4 gives a homogeneous example where cancellation is exact. Toru Tanaka's [five-body preprint](https://hexagonmath.org/pdf/2612.03496v1) uses related short-time tracking under stopping conditions. Section 2 explains the difference.

## A joint semiclassical limit

Theorem 12 also assumes the successive-observation limit of [Paper V, Theorem 8.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/paper.pdf). For a uniformly computable sequence of states with the required Gaussian Husimi limit, one can choose dyadic Planck constants computably as both detectors grow. The search compares two finite experiments. It does not ask for the exact survival probability. Under the randomness hypothesis the resulting approximation attains the least normalized limiting upper error among all computable sequences. The normalization is the remaining mass in a computable exhaustion of the time-one survival domain. It is not an effective error tolerance.

## Verification and reproduction

Read [the paper](Lifetimes.pdf) or [the TeX](Lifetimes.tex). The paper is a preprint. A separate review checked the deterministic estimates, the error-ratio argument, the two tails of the integral, the quantum form bound and the quantifiers in the approximation theorem. No specialist review. The two upstream preprint inputs were not independently proved or rebuilt here.

Run the following in a fresh copy of this directory with Python 3.10 or later, a TeX distribution with latexmk, and Lean 4.34.1. The manifest pins Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Lifetimes.tex)
    cd lean
    lake exe cache get $(awk '/^import / {print $2}' *.lean | sort -u)
    sh check.sh

The Python check uses exact rationals for the displacement, energy and cancellation calculations and computes the two integer covariance determinants from incidence matrices. It makes no inference from sampled trajectories.

The four Lean files check selected implications with warnings as errors. The [axiom report](lean/axioms.txt) lists only propext, Classical.choice and Quot.sound.

* [Windows](lean/Windows.lean) proves finite coincidence sets on compact intervals for distinct translates of an analytic function with a nonzero exponentially weighted integral.
* [Moments](lean/Moments.lean) proves that clipping preserves the local limit and that two bounding exponents give convergence and strict positivity at an intermediate exponent, under the stated analytic hypotheses.
* [Optimal](lean/Optimal.lean) proves the running maximum bounds and the eventual lower bound on signed error given convergence of the two normalized errors. The choice of mixing weight and the application of Miller's theorem are on paper.
* [Matching](lean/Matching.lean) proves the scalar inverse-square comparison and the energy, speed, work and displacement estimates used in Lemma 3.

The Newtonian evolution, Gaussian estimates, computability theory, construction of the analytic limit, general signed observations and quantum dynamics are proved on paper subject to the stated inputs. No computation of a random real or simulation of a quantum trajectory is claimed.
