# Checking the prediction proofs

[Main article](README.md) · [Complete source and checks](https://devsingh05.github.io/math/progression-structures/rigidity/Rigidity.zip) · [Checksums](SHA256SUMS)

The nine papers are research drafts for review. Lean checks 59 selected statements in 13 modules. There is no complete formalization or external peer review.

## Arithmetic and prediction

- [Shear](lean/Shear.lean) and [Times](lean/Times.lean) check matrix calculations, a time change, spacing and a counting estimate in the shearing proof.
- [Spikes](lean/Spikes.lean) checks a variance estimate for real numbers and the finite inverse-square estimate for cyclic gaps, including the cutoff, multiplicities and the sum with triangular weights.
- [Communication](lean/Communication.lean) checks a decomposition of a bounded-depth binary protocol and the spare message for the coding argument.
- [PrimeRows](lean/PrimeRows.lean) checks matrix insertion and parts of the weighted rank comparison. [Records](lean/Records.lean) checks the projection and error estimates at multiple speeds.
- [Local](lean/Local.lean) checks the interval covering geometry, harmonic weight estimates and cancellation of the linear weights.

The comparison on finite covers, leaf measures, dynamics on the modular surface, spectral separation, limiting distributions, the application to probability of a correct guess and the ergodic joining argument need mathematical review. The frequent-pattern argument at prime speeds is also a written proof.

## Sliding windows

- [Filter](lean/Filter.lean) checks the polynomial divisibility, the energy inequality, the deduction for an individual step and the support radius.
- [Cost](lean/Cost.lean) and [Runs](lean/Runs.lean) check the cost of extending the common relation, the dimension argument, selected determinant estimates, the overlap count and the cubic bound.

The resultant, the application of the Mahler measure bound, the localization of the Fourier polynomials and the adaptive estimates for a random rank are written arguments.

## Entropy

- [Bias](lean/Bias.lean) checks the bias compensation and count. [RankWeights](lean/RankWeights.lean) checks parts of the information, geometry and filter estimates. [Octaves](lean/Octaves.lean) checks translation, the comparison of maxima and the weighted inequalities in the obstruction.
- [Sorting](checks/Sorting.py) tests finite examples of the sorting and rounding estimates. It uses exact rational masses and floating point logarithms. The [output](logs/Sorting.log) is a finite check.

The probabilistic construction, analytic estimates on densities, passage to an infinite process and general logarithmic obstruction are written proofs.

## Reproduction

Use a built Mathlib project with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Use Python 3.10 or later with assertions enabled.

~~~sh
lake env sh /absolute/path/to/rigidity/checks/recheck.sh
python3 /absolute/path/to/rigidity/checks/Sorting.py
~~~

The [recheck script](checks/recheck.sh) runs with warnings treated as errors in a fresh directory. The [audit](checks/audit.py) compares each requested declaration with its reported axiom dependencies. The recorded [logs](logs/) use only the standard dependencies allowed in that script.

Run pdfLaTeX three times per file under [source](source/). Keep the nine PDFs together for the cross-references. From the directory containing the papers, use PyMuPDF and a fresh output path to assemble a copy with internal links.

~~~sh
python3 checks/collect.py /new/path/Reading.pdf
~~~
