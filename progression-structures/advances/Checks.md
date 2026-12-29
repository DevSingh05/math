# Checking the five papers on advances and irrational growth

[Overview](README.md) · [Combined paper](https://devsingh05.github.io/math/progression-structures/advances/Advances.pdf) · [Source archive](https://devsingh05.github.io/math/progression-structures/advances/Advances.zip) · [Checksums](SHA256SUMS)

Nine Lean files check 101 selected statements. The full theorems are mathematical arguments for review.

## Intact progressions

[Wings](lean/Wings.lean) checks ten estimates for the two endpoint heights, the probability table and the variation bound. [Cluster](lean/Cluster.lean) checks ten steps for many lengths beginning at one site. These include the count of binary words whose cumulative gain stays above a line and the final double count of starts. The transfer from the pattern estimates and the passage to slowly growing windows remain written proofs.

## Three-letter substitutions

- [Cycles](lean/Cycles.lean) checks eight statements on the parity of a sample around a cycle, the passage through a surjective action, and estimates for primes and multiples.
- [Strip](lean/Strip.lean) checks fourteen statements including the selection of independent coordinates, the cost of the boundary, survival of a nonzero convolution relation and specialization of a polynomial system.
- [Delay](lean/Delay.lean) checks nine calculations with the recurrence, its two-step inverse, the orders of differences and the normalized residual.
- [Irreducible](lean/Irreducible.lean) checks ten statements including the determinant divisibility test, order comparison and the numerical contradiction with a proposed square-root bound.

The bridge from substitution words to polynomial relations uses the earlier papers cited in Section 1. The full lift, separation of growing exponents, the prime grid estimate and the asymptotic claims remain written proofs.

## Other comparisons

[Switch](lean/Switch.lean) has twenty checks for the two-step comparison. The nilsystem argument, recurrence and sampling reductions are in the paper. [Diffusion](lean/Diffusion.lean) checks twelve estimates for the Gaussian argument. [Triple](lean/Triple.lean) checks eight estimates for products of three independent inputs. The convolution inverse theorem, Gaussian expansion, analytic estimates and limiting arguments are separate from the formal checks.

## Reproduction

Use the following command inside the extracted folder.

~~~sh
shasum -a 256 -c SHA256SUMS
~~~

From a built Mathlib project with Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, run the script with its absolute path.

~~~sh
lake env sh /absolute/path/to/advances/checks/recheck.sh
~~~

The script works in a fresh directory with warnings treated as errors. The [audit](checks/audit.py) checks the axiom report for each named declaration. The original reports are included in the logs directory.

Compile each TeX source with pdfLaTeX three times. With PyMuPDF installed, the following command combines the five papers and adds bookmarks. Choose a fresh output path.

~~~sh
python3 checks/collect.py /path/to/new-copy.pdf
~~~
