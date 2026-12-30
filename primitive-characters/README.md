# Distinguishing primitive characters on components and at primes

Dev Pratap Singh · 30 December 2026

[Paper](Characters.pdf) · [LaTeX](Characters.tex)

How often must two inequivalent primitive irreducible characters of degree $n$ differ? Write $d_n$ for the least fraction of elements on which their traces disagree, allowing the finite group to vary. This is the primitive constant of [Kimball Martin and Nahid Walji](https://doi.org/10.4064/aa170120-1-5), whose notation distinguishes it from the unrestricted constant with a superscript.

## The prime degrees

After Corollary 1.5, Martin and Walji suggest that the primitive minimum might tend to zero. Theorem 4.1 determines the minimum exactly on an explicit set of primes of relative density one. On this set, writing $D_p$ for the number of derangements on $p$ letters,

$$
d_p=\frac12\left(1-\frac{D_p+p-1}{p!}\right).
$$

Corollary 4.3 gives the limit superior $(1-e^{-1})/2$ and limit inferior zero. The minimum still tends to zero in density over the positive integers. The prime-degree analysis uses the classification of [J. D. Dixon and A. E. Zalesskii](https://doi.org/10.1112/S0024610798005778) with their [correction](https://doi.org/10.1112/jlms/jdm103).

## Compact groups and primes of number fields

Theorem 1.1 proves that the minimum over compact groups with Haar probability is the same. If at least one projective image is infinite and $n>1$, the sharp minimum is the smallest $d_{n/p}$ over prime divisors $p$ of $n$.

Corollary 5.1 concerns Galois representations. Theorem 6.1 **assumes** the parameter, induction, component and distribution hypotheses stated in Section 6. Under those assumptions, the predicted trace disagreement bound of $2/7$ holds in rank three for distinct unitary cuspidal representations not induced from characters. The finite and compact theorems require no automorphic hypothesis.

## Verification

- Run `python3 -B Counts.py` for the exact finite rotation, permutation and projective group counts.
- Run `python3 -B Prime.py` with SymPy 1.14.0 for the prime filters and checks on sample degrees. Finite computations illustrate the formulas. The density and limit proofs are analytic.
- Run `lake env lean -DwarningAsError=true /absolute/path/to/Support.lean` from a Mathlib checkout at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` with Lean 4.37.0. Only the four numerical inequalities in this file are formalized.
- Verify the distributed files using `shasum -a 256 -c SHA256SUMS`. Compile in a fresh directory with three passes of `pdflatex -no-shell-escape -halt-on-error Characters.tex`.

The manuscript and exposition are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
