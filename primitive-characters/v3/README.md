# Distinguishing primitive characters on components and at primes

Dev Pratap Singh · Third edition · 30 December 2026

[Paper](Characters.pdf) · [LaTeX](Characters.tex)

How often must two inequivalent primitive irreducible characters of degree $n$ differ? Write $d_n$ for the least fraction of elements on which their traces disagree, allowing the finite group to vary. This is the primitive constant of [Kimball Martin and Nahid Walji](https://doi.org/10.4064/aa170120-1-5), whose notation distinguishes it from the unrestricted constant with a superscript.

## The sharp answer when twists are excluded

In Section 10 we consider the same prime degrees but exclude any pair where one representation is a character twist of the other. Theorem 10.1 gives exact minima for disagreement of traces and for disagreement of characteristic polynomials.

The trace minimum is strictly above one half and equals $1/2+1/p+O(p^{-2})$ at large qualifying prime degrees $p$. For whole characteristic polynomials the optimum switches between two constructions. A Galois conjugate pair wins in degree 47. In degree 67 two projective-line actions with matching determinant square classes win. The sharp polynomial disagreement probabilities are respectively $67758/103823$ and $1-6394670281/22604521104$.

Corollary 10.2 treats compact groups and Galois representations, with the application to cusp forms conditional on the hypotheses stated in the paper. The earlier minimum for pairs allowing twists is unchanged.

[Second edition](https://github.com/DevSingh05/math/tree/ea4c384c7013a6c334b09b78b6b1fc3c5297903e/primitive-characters/v2)

## Agreement on half the group

For every prime in Theorem 4.1, **Theorem 7.1** shows that agreement of at least half the traces forces a finite-order twist. Two inequivalent primitive representations have different characteristic polynomials on at least half the group. Equality holds exactly for nontrivial quadratic twists.

**Theorem 8.1** lists every trace disagreement below one half. For example, precisely three values are smaller than one third. These distinctions matter because a twist can preserve a zero trace while changing the determinant.

**Corollary 9.1** gives the compact and Galois consequences and a conditional transfer to primitive cusp forms. The latter assumes the hypotheses of Section 6 and, for whole local polynomials, recovery of the full normalized local spectra. The Euler-polynomial conclusion in rank three in Section 6 has been made explicit as a lower-density statement.

[First edition](https://github.com/DevSingh05/math/tree/24cfc2a745bb9298de8fb6c6fe41b49a75f672f6/primitive-characters) · [Edition history](https://devsingh05.github.io/math/results/primitive-characters/#history)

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
- Run `python3 -B Spectrum.py` for finite checks of the listed possible values and the exceptional subgroup constructions through degree 1,000. The uniform classification is proved on paper.
- Run `python3 -B Collision.py` with Python 3.10 or later. It counts cycles of fractional linear permutations in degrees 47 and 67, checks the two collision calculations and compares the two formulas on the indicated primes through 1,000.
- Verify the distributed files using `shasum -a 256 -c SHA256SUMS`. Compile in a fresh directory with three passes of `pdflatex -no-shell-escape -halt-on-error Characters.tex`.

The manuscript and exposition are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
